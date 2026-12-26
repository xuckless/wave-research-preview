#ifdef __APPLE__
.linker_option "-lz"
#else
.section .deplibs,"MS",@llvm_dependent_libraries,1
.asciz "z"
#endif
