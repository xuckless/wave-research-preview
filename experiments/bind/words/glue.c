#include "glue.h"

sqlite3 *glue_open(const char *path) {
    sqlite3 *db = 0;
    if (sqlite3_open(path, &db) == SQLITE_OK) return db;
    sqlite3_close(db);
    return 0;
}

sqlite3_stmt *glue_prepare(sqlite3 *db, const char *sql) {
    sqlite3_stmt *stmt = 0;
    return sqlite3_prepare_v2(db, sql, -1, &stmt, 0) == SQLITE_OK ? stmt : 0;
}

int glue_bind_text(sqlite3_stmt *stmt, int at, const char *text, int bytes) {
    return sqlite3_bind_text(stmt, at, text, bytes, SQLITE_TRANSIENT);
}
