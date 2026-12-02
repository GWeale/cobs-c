import argparse
import hashlib
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from llvm import LLVMPromoter


HERE = Path(__file__).resolve().parent
RELEASES = {
    "lean-4.8.0-linux.tar.zst": (
        "https://github.com/leanprover/lean4/releases/download/v4.8.0/lean-4.8.0-linux.tar.zst",
        "c1c6b8c431e0358de4ee75be3a1ced682fb6cedcef63c153adf268d267711a20",
    ),
    "verifast-26.10-linux.tar.gz": (
        "https://github.com/verifast/verifast/releases/download/26.10/verifast-26.10-linux.tar.gz",
        "5ad2a65997457fd5996a27f93107ef7e52c90c0d12b63b6e67f7acbc73e90efd",
    ),
}
VARIANTS = {
    "encode": ("separate", "success", "null", "shared", "shared-success"),
    "decode": ("separate", "null", "shared"),
}


def extract_tools(work, archives):
    for filename, (url, expected) in RELEASES.items():
        archive = (archives or work) / filename
        if archives is None:
            subprocess.run(["curl", "--fail", "--location", "--silent", "--show-error", "--retry", "2",
                            "--output", archive, url], check=True)
        with archive.open("rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != expected:
            raise ValueError(f"unexpected SHA-256 for {filename}: {actual}")
        subprocess.run(["tar", "-xf", archive, "-C", work], check=True)


def compiled_ir(clang, promoter, work, source):
    raw = work / "raw.ll"
    subprocess.run([*clang, "-O0", "-Xclang", "-disable-O0-optnone", "-S", "-emit-llvm",
                    "-x", "c", "-", "-o", raw], input=source, text=True, check=True)
    return promoter.promote(raw, work / "promoted.ll")


def function_ir(module, name):
    match = re.search(r"^define [^\n]*@" + name + r"\([^\n]*\n.*?^\}", module, re.MULTILINE | re.DOTALL)
    if not match:
        raise ValueError(f"missing function definition in LLVM IR: {name}")
    return match.group()


def check_contract(codec, op, variant, source, original_ir, clang, promoter, verifier, work):
    name = f"{codec}_{op}"
    contract = HERE / "contracts" / f"{name}.{variant}.c"
    annotated = contract.read_text()
    signature = f"{name}_result {name}("
    start = source.index(signature)
    end = source.index("\n}", start) + 2
    body = annotated[annotated.index(signature):].rstrip()
    full = source[:start] + body + source[end:]
    if compiled_ir(clang, promoter, work, full) != original_ir:
        raise ValueError(f"{contract.name} gives a different translation unit")
    isolated = compiled_ir(clang, promoter, work, annotated)
    if function_ir(isolated, name) != function_ir(original_ir, name):
        raise ValueError(f"{contract.name} gives a different isolated function")

    proof = work / "proof.c"
    proof.write_text(annotated)
    result = subprocess.run([verifier, "-target", "Linux64", "-prover", "Z3v4.5", "-shared",
                             "-allow_dead_code", proof.name], cwd=work, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode or not all(s in result.stdout for s in ("0 errors found", "Program linked successfully.")):
        raise RuntimeError(f"{contract.name}\n{result.stdout}")
    print(f"PASS {contract.name}", flush=True)


def replay(source_tree, archives):
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise SystemExit("This proof uses the x86-64 Linux ABI.")
    with tempfile.TemporaryDirectory(prefix="cobs-verify-") as temp:
        work = Path(temp)
        extract_tools(work, archives)
        llvm = work / "lean-4.8.0-linux"
        clang = [llvm / "bin/clang", "-std=c11", "-isystem", llvm / "include/clang", "-I", source_tree]
        verifier = work / "verifast-26.10/bin/verifast"
        promoter = LLVMPromoter(llvm / "lib/libLLVM-15.so")
        for probe in sorted((HERE / "abi").glob("*.c")):
            subprocess.run([*clang, "-fsyntax-only", probe], check=True)
        for codec in ("cobs", "cobsr"):
            source = (source_tree / f"{codec}.c").read_text()
            original_ir = compiled_ir(clang, promoter, work, source)
            for op, variants in VARIANTS.items():
                for variant in variants:
                    check_contract(codec, op, variant, source, original_ir, clang, promoter, verifier, work)
        print("Verified 16 C contracts covering all four public functions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check the C contracts against a checkout of cobs-c.")
    parser.add_argument("--source", type=Path, default=HERE.parent, help="directory containing cobs.c and cobsr.c")
    parser.add_argument("--archives", type=Path, help="directory containing both release archives, for offline use")
    args = parser.parse_args()
    replay(args.source.resolve(), args.archives.resolve() if args.archives else None)
