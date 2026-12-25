// What Wave has no words for in `sqlite3.h`: a pointer that C puts somewhere, and a function that C is given.
#include <sqlite3.h>
#include <string.h> // words.wave reads with `memcpy`

// Null if it cannot be opened.
sqlite3 *glue_open(const char *path);
// Null if SQLite does not take the text.
sqlite3_stmt *glue_prepare(sqlite3 *db, const char *sql);
// SQLite copies the text before this returns.
int glue_bind_text(sqlite3_stmt *stmt, int at, const char *text, int bytes);
