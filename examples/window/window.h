#pragma once
// A window of macOS, for callers that have no Objective-C. All of it belongs to the first thread, which also calls back.
#include <stdint.h>

typedef struct window window;
typedef struct canvas canvas;
typedef struct color { double red, green, blue; } color;

/// `draw` paints the window. `press` hears of a click and says whether the window has to be painted again. A quiet window
/// does not come to the front or take the keyboard.
window *window_open(const char *title, double width, double height, int quiet, void (*draw)(void *with, canvas *on), int (*press)(void *with, double x, double y), void *with);
/// Waits for the next event for at most so long, and says whether the window is still open.
int window_wait(window *w, int64_t millis);
/// As if somebody had clicked there.
void window_press(window *w, double x, double y);
void window_close(window *w);
/// Only while `draw` runs.
void canvas_fill(canvas *on, double x, double y, double width, double height, const color *with);
