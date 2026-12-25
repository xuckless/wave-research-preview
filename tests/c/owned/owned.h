#pragma once
// A library that makes things and ends them, as many do. It counts what is still there.
typedef struct shelf shelf;
typedef struct book book;

shelf *shelf_new(void);
void shelf_free(shelf *s);
book *book_new(shelf *on, const char *name);
int book_free(book *b);
int book_length(const book *b);
shelf *book_shelf(book *b);
int shelf_open(int fails, shelf **out);
int still_there(void);
