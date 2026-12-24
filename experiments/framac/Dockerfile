# Frama-C 34 plus Z3. The sed line is needed only under x86 emulation (Apple Silicon): Rosetta gives a
# process no vdso page and E-ACSL aborts without one, so any mapped page of the program stands in for it.
FROM --platform=linux/amd64 framac/frama-c:34.0
USER root
RUN apt-get update -qq && apt-get install -y -qq z3 python3 libgmp-dev >/dev/null
USER opam
RUN why3 config detect >/dev/null 2>&1 || true
RUN sed -i 's/uintptr_t vdso = getauxval(AT_SYSINFO_EHDR);/uintptr_t vdso = getauxval(AT_SYSINFO_EHDR); if (!vdso) vdso = (uintptr_t)\&init_shadow_layout_tls;/' ~/.opam/5.5/share/frama-c/share/e-acsl/observation_model/segment_model/e_acsl_shadow_layout.c
