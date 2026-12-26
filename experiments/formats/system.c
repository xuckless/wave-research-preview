// yyjson, libdeflate and zlib as the system has them. The first two need no headers installed: what is used of them is declared here.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>
typedef struct { void *(*malloc)(void *, size_t); void *(*realloc)(void *, void *, size_t, size_t); void (*free)(void *, void *); void *ctx; } alc;
typedef struct { void *root; alc a; size_t dat_read, val_read; char *str_pool; } doc;
doc *yyjson_read_opts(char *, size_t, uint32_t, const alc *, void *);
char *yyjson_write_opts(const doc *, uint32_t, const alc *, size_t *, void *);
void *libdeflate_alloc_compressor(int); size_t libdeflate_gzip_compress_bound(void *, size_t); size_t libdeflate_gzip_compress(void *, const void *, size_t, void *, size_t);
void *libdeflate_alloc_decompressor(void); int libdeflate_gzip_decompress(void *, const void *, size_t, void *, size_t, size_t *);
static void *m(void *c, size_t n) { return malloc(n); }
static void *r(void *c, void *p, size_t o, size_t n) { return realloc(p, n); }
static void f(void *c, void *p) { free(p); }
static const alc A = {m, r, f, 0};
static void drop(doc *d) { if (d->str_pool) free(d->str_pool); free(d); }
int main(int argc, char **argv) {
  const char *what = argv[1]; long rounds = atol(argv[3]), sum = 0; int level = argc > 4 ? atoi(argv[4]) : 6; char err[64];
  FILE *in = fopen(argv[2], "rb"); fseek(in, 0, SEEK_END); size_t n = ftell(in); rewind(in); char *data = malloc(n + 8); fread(data, 1, n, in);
  size_t size = n >= 4 ? *(uint32_t *)(data + n - 4) : 0;
  uint32_t raw = strstr(what, "raw") ? 1 << 5 : 0;
  if (!strncmp(what, "values", 6)) for (long i = 0; i < rounds; i++) { doc *d = yyjson_read_opts(data, n, raw, &A, err); if (!d || d->a.malloc != m) return puts("refused"), 1; sum += d->val_read; drop(d); }
  else if (!strncmp(what, "write", 5)) { doc *d = yyjson_read_opts(data, n, raw, &A, err); for (long i = 0; i < rounds; i++) { size_t l; char *s = yyjson_write_opts(d, 0, &A, &l, err); sum += l; free(s); } }
  else if (!strcmp(what, "unpack")) { for (long i = 0; i < rounds; i++) { void *d = libdeflate_alloc_decompressor(); char *o = malloc(size + 1); size_t l; if (libdeflate_gzip_decompress(d, data, n, o, size + 1, &l)) return 1; sum += l; free(o); extern void libdeflate_free_decompressor(void *); libdeflate_free_decompressor(d); } }
  else if (!strcmp(what, "pack")) { for (long i = 0; i < rounds; i++) { void *c = libdeflate_alloc_compressor(level); size_t b = libdeflate_gzip_compress_bound(c, n); char *o = malloc(b); sum += libdeflate_gzip_compress(c, data, n, o, b); free(o); extern void libdeflate_free_compressor(void *); libdeflate_free_compressor(c); } }
  else if (!strcmp(what, "z_unpack")) { for (long i = 0; i < rounds; i++) { z_stream z = {0}; inflateInit2(&z, 31); char *o = malloc(size + 1); z.next_in = (void *)data; z.avail_in = n; z.next_out = (void *)o; z.avail_out = size + 1; if (inflate(&z, Z_FINISH) != Z_STREAM_END) return 1; sum += z.total_out; inflateEnd(&z); free(o); } }
  else if (!strcmp(what, "z_pack")) { for (long i = 0; i < rounds; i++) { z_stream z = {0}; deflateInit2(&z, level, 8, 31, 8, 0); size_t b = deflateBound(&z, n); char *o = malloc(b); z.next_in = (void *)data; z.avail_in = n; z.next_out = (void *)o; z.avail_out = b; deflate(&z, Z_FINISH); sum += z.total_out; deflateEnd(&z); free(o); } }
  printf("%ld\n", sum);
}
