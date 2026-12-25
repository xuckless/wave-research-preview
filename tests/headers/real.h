// What the programs beside this file say about C, right and wrong. None of it is ever called.
#pragma once
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define LIMIT 100
#define only_a_macro(x) ((x) + 1)
#define also_a_macro(x) also_a_macro(x)
enum colour { RED, GREEN, LAST = -7 };
enum shade { DARK, LIGHT };

struct point { double x, y; };
typedef struct { int32_t a; int64_t b; } pair;
struct row { uint8_t name[8]; pair at[2]; const char *text; struct point *next; int type; };
union either { int i; float f; };
struct bits { int a : 3; int b; };
struct __attribute__((packed)) tight { uint8_t a; int32_t b; };
struct __attribute__((aligned(16))) wide { int64_t a, b; };
struct tail { int n; int rest[]; };
struct __attribute__((packed)) tight_end { int32_t a; uint8_t b; };
struct filled { double x; int32_t a, b; };
struct longer { int32_t a; int : 32; };
struct sized { uint8_t a[4]; int32_t b; };
struct holder { int32_t *a; };
struct linked { struct point *next; };
struct pair_of_f64 { double a, b; };
struct holds_point { struct point p; };
typedef struct handle_of_c handle_of_c;
struct other;

int also_a_macro(int x);
int whole(int n);
void whole_out(int *n);
long long_one(long n);
unsigned unsigned_one(unsigned n);
char letter(char c);
signed char small(signed char c);
void bytes(const unsigned char *text);
unsigned char byte(unsigned char c);
bool truth(bool b);
float single(float f);
double twice(double f);
enum colour mixed_up(enum colour c, enum shade s);
size_t counted(size_t n, ptrdiff_t m);
void nothing(void);

void reads(const struct point *p);
void alters(struct point *p);
void alters_two(struct point *p);
void watched(volatile struct point *p);
void by_value(struct point p);
void reads_pairs(const pair *p, size_t n);
void reads_numbers(const int *p, size_t n);
void fills(int *p, size_t n);
void reads_bytes(const uint8_t *p, size_t n);
void reads_letters(const char *p, size_t n);
void reads_any(const void *p, size_t n);
void fills_any(void *p, size_t n);
void says(const char *text);
void keeps(char *text);
void row_of(const struct row *r);

handle_of_c *start(void);
void stop(handle_of_c *h);
void look(const handle_of_c *h);
struct other *other(void);
void other_done(struct other *o);
const unsigned char *bytes_of(handle_of_c *h);
char *letters_of(handle_of_c *h);
void give_back(void *p);
int *number_of(handle_of_c *h);

void puts_letters(char **out);
void sets(handle_of_c **out);
void only_looks(handle_of_c *const *all);
int any_number(const char *format, ...);
int old_style();
__attribute__((preserve_most)) int called_oddly(int n);
static inline int in_the_header(int n) { return n; }
extern int a_number;
int type(int n);
extern int renamed(int n) __asm__("renamed_for_the_linker");
