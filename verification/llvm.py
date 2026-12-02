import ctypes
import os


class LLVMPromoter:
    def __init__(self, library):
        self.lib = ctypes.CDLL(str(library))
        handle = ctypes.c_void_p
        message = ctypes.c_char_p
        status = ctypes.c_int
        out_handle = ctypes.POINTER(handle)
        out_message = ctypes.POINTER(message)
        declarations = {
            "LLVMContextCreate": (handle, []),
            "LLVMCreateMemoryBufferWithContentsOfFile": (status, [message, out_handle, out_message]),
            "LLVMParseIRInContext": (status, [handle, handle, out_handle, out_message]),
            "LLVMCreatePassManager": (handle, []),
            "LLVMAddPromoteMemoryToRegisterPass": (None, [handle]),
            "LLVMRunPassManager": (status, [handle, handle]),
            "LLVMPrintModuleToFile": (status, [handle, message, out_message]),
            "LLVMDisposePassManager": (None, [handle]),
            "LLVMDisposeModule": (None, [handle]),
            "LLVMContextDispose": (None, [handle]),
        }
        for name, (result, args) in declarations.items():
            function = getattr(self.lib, name)
            function.restype = result
            function.argtypes = args

    def promote(self, source, output):
        lib = self.lib
        context = lib.LLVMContextCreate()
        buffer = ctypes.c_void_p()
        module = ctypes.c_void_p()
        error = ctypes.c_char_p()
        byref = ctypes.byref
        if lib.LLVMCreateMemoryBufferWithContentsOfFile(os.fsencode(source), byref(buffer), byref(error)):
            raise RuntimeError(error.value)
        if lib.LLVMParseIRInContext(context, buffer, byref(module), byref(error)):
            raise RuntimeError(error.value)
        passes = lib.LLVMCreatePassManager()
        try:
            lib.LLVMAddPromoteMemoryToRegisterPass(passes)
            lib.LLVMRunPassManager(passes, module)
            if lib.LLVMPrintModuleToFile(module, os.fsencode(output), byref(error)):
                raise RuntimeError(error.value)
            return output.read_text()
        finally:
            lib.LLVMDisposePassManager(passes)
            lib.LLVMDisposeModule(module)
            lib.LLVMContextDispose(context)
