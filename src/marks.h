// The marks around each call of C, by which crash.h knows it. Each file of C that `wave` makes has those of its own calls.

/// A call of C: where it is, the function that it is in, and what it calls.
typedef struct { wave_at at; const char *by, *name; const void *function; } wave_site;

/// A row of the table that the marks make: how far from there the mark is, and how far the `wave_site`,
/// or 1 more behind the call. The linker puts the rows of all files together, and none has to know how many calls the others
/// have.
typedef struct { int32_t away, site; } wave_mark;
#ifdef __APPLE__
#define WAVE_MARKS "__DATA_CONST,w_marks" WAVE_WHOSE ",regular,live_support"
// A row with a name of its own stays only where its function does, for a linker that takes out what nobody needs.
#define WAVE_ROW "l_wave_mark%=:\n"
#define WAVE_SITES const
#else
#define WAVE_MARKS "w_marks" WAVE_WHOSE ",\"aR\",@progbits"
#define WAVE_ROW ""
// In a program at a fixed address, what may only be read has the address of a stub in the program for a function of a library.
#define WAVE_SITES __attribute__((section(".data.wave_sites")))
#endif
/// Stands right before and right behind a call of C, so that Clang neither makes one call of two nor gives up the frame for it.
#define WAVE_MARK(site, behind) __asm__ volatile(".pushsection " WAVE_MARKS "\n.p2align 2\n" WAVE_ROW ".long 1f - .\n.long %c0 - . + " #behind "\n.popsection\n1:" :: "i"(&site))

/// The same around a function that Clang knows. It turns those into instructions and vectors and moves them out of loops, but not
/// past a mark. Under Apple's names it does not know them, so there nothing is lost.
#ifdef __APPLE__
#define WAVE_MARK_KNOWN WAVE_MARK
#else
#define WAVE_MARK_KNOWN(site, behind) ((void)0)
#endif
