#pragma once
// A library that makes things and ends them, as many do. It counts what is still there.
typedef struct shelf shelf;
typedef struct book book;

shelf *shelf_new(void);
void shelf_free(shelf *s);
book *book_new(shelf *on, const char *name);
int book_free(book *b);
int book_length(const book *b);
const char *shelf_says(const shelf *s, int what);
char *shelf_writes(const shelf *s);
void text_free(char *text);
shelf *book_shelf(book *b);
int shelf_open(int fails, shelf **out);
int still_there(void);
