#include "owned.h"
#include <stdlib.h>
#include <string.h>

struct shelf { int books; };
struct book { shelf *on; int length; };

static int there;

shelf *shelf_new(void) {
    there++;
    return calloc(1, sizeof(shelf));
}

void shelf_free(shelf *s) {
    there -= s != 0;
    free(s);
}

book *book_new(shelf *on, const char *name) {
    if (!*name) return 0;
    book *b = malloc(sizeof *b);
    *b = (book){on, (int)strlen(name)};
    on->books++;
    there++;
    return b;
}

int book_free(book *b) {
    int left = --b->on->books;
    there--;
    free(b);
    return left;
}

int book_length(const book *b) { return b->length; }

const char *shelf_says(const shelf *s, int what) {
    static const char *const all[] = {"", "caf\303\251", "\377", 0};
    return s ? all[what] : 0;
}

char *shelf_writes(const shelf *s) {
    there++;
    return strdup(s->books ? "books" : "empty");
}

void text_free(char *text) {
    there--;
    free(text);
}

shelf *book_shelf(book *b) { return b->on; }

// As `sqlite3_open` does, it may give something back although it failed.
int shelf_open(int fails, shelf **out) {
    if (fails == 2) *out = 0;
    else *out = shelf_new();
    return fails;
}

int still_there(void) { return there; }
