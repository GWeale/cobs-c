# Verify the COBS short-buffer fix

Run these checks from a checkout of the proposed C change. The upstream build and tests use the project's normal Autotools workflow.

```sh
sh autogen.sh
./configure
make check
```

## Replay the C proofs

On x86-64 Linux with Python 3.11 or later, curl, and GNU tar with zstd and gzip support, run the following from that same checkout. The script reads the C files and public headers from the directory passed to `--source`.

```sh
git clone --single-branch --branch verify/short-encoder-buffers https://github.com/GWeale/cobs-c.git ../cobs-short-buffer-proof
python3 ../cobs-short-buffer-proof/verification/replay.py --source "$PWD"
```

Expect 16 lines beginning with `PASS` followed by `Verified 16 C contracts covering all four public functions.` The script exits nonzero if a proof fails or its compiled code differs from the target. It downloads about 275 MiB into a temporary directory, checks the SHA-256 of both archives, and removes its temporary files on exit. To use existing downloads, provide `--archives /path/to/archives`. Keep their original release filenames. [VeriFast 26.10](https://github.com/verifast/verifast/releases/tag/26.10) · [Lean 4.8.0 distribution with Clang 15 and LLVM](https://github.com/leanprover/lean4/releases/tag/v4.8.0)

## What to inspect

The primary contracts are [cobs_encode.separate.c](contracts/cobs_encode.separate.c) and [cobsr_encode.separate.c](contracts/cobsr_encode.separate.c). At the function declaration, `requires` gives the caller's obligations and `ensures` gives the observable result. The physical destination can have exactly the declared capacity. Both encoders terminate and produce the specified status, output length and written bytes. Every byte beyond the written portion retains its original state.

| Contracts per codec | Property |
| --- | --- |
| Encoder, separate buffers and shared buffer | Exact output and overflow behavior at every capacity. The shared case uses the source offset specified in the public header and preserves unread input. |
| Encoder, success with separate or shared buffers | Canonical output with sufficient workspace, including the shortened COBS/R final block. |
| Decoder, separate buffers and shared buffer | Exact decoded bytes, output length and flags, including malformed input. The shared case permits the destination to start at or before the source. |
| Encoder and decoder, null arguments | Null-pointer status and zero returned length. |

The proofs use VeriFast's Linux64 C memory model, eight-bit bytes, valid live objects, initialized input and representable pointer differences where required. VeriFast checks the loops using invariants and decreasing measures over the number of bytes. The all-length claims are conditional on each function's stated buffer contract.

Some pointer expressions have an equivalent spelling in the annotated C to accommodate the verifier frontend. For each contract the script compiles the source from the supplied checkout and the annotated function with the pinned Clang, checks the complete LLVM module after substituting the annotated function, and checks the isolated function definition used by VeriFast. These comparisons use LLVM's memory-to-register pass. The ABI probes use the checkout's public headers. The checks rely on the verifier, its solver and the pinned compiler and target.
