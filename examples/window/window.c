// AppKit, called from C through the runtime of Objective-C.
#include "window.h"
#include <CoreGraphics/CoreGraphics.h>
#include <objc/message.h>
#include <objc/runtime.h>
#include <stdlib.h>

__asm__(".linker_option \"-framework\", \"Cocoa\"");
/// The one function of AppKit that is there for C.
extern BOOL NSApplicationLoad(void);
#define SEND(gives, ...) ((gives (*)(id, SEL, ##__VA_ARGS__))objc_msgSend)
#define CLASS(name) ((id)objc_getClass(name))
#define S sel_registerName

struct window { id of; void (*draw)(void *, canvas *); int (*press)(void *, double, double); void *with; };
// There is one, since a view has no room for a pointer of ours.
static window the;

static void draw(id view, SEL _, CGRect all) {
  id context = SEND(id)(CLASS("NSGraphicsContext"), S("currentContext"));
  the.draw(the.with, (canvas *)SEND(CGContextRef)(context, S("CGContext")));
}
static void pressed(id view, SEL _, id event) {
  CGPoint at = SEND(CGPoint)(event, S("locationInWindow"));
  if (the.press(the.with, at.x, SEND(CGRect)(view, S("bounds")).size.height - at.y)) SEND(void, BOOL)(view, S("setNeedsDisplay:"), YES);
}
static BOOL yes(id view, SEL _) { return YES; }

window *window_open(const char *title, double width, double height, int quiet, void (*on_draw)(void *, canvas *), int (*on_press)(void *, double, double), void *with) {
  if (!NSApplicationLoad()) abort();
  id app = SEND(id)(CLASS("NSApplication"), S("sharedApplication"));
  SEND(BOOL, long)(app, S("setActivationPolicy:"), quiet ? 1 : 0);
  Class of = objc_allocateClassPair(objc_getClass("NSView"), "WaveView", 0);
  class_addMethod(of, S("drawRect:"), (IMP)draw, "v@:{CGRect={CGPoint=dd}{CGSize=dd}}");
  class_addMethod(of, S("mouseDown:"), (IMP)pressed, "v@:@");
  class_addMethod(of, S("isFlipped"), (IMP)yes, "c@:");
  objc_registerClassPair(of);
  // It has a title, and can be closed.
  id w = SEND(id, CGRect, unsigned long, unsigned long, BOOL)(SEND(id)(CLASS("NSWindow"), S("alloc")), S("initWithContentRect:styleMask:backing:defer:"), CGRectMake(200, 200, width, height), 3, 2, NO);
  the = (window){w, on_draw, on_press, with};
  SEND(void, BOOL)(w, S("setReleasedWhenClosed:"), NO);
  SEND(void, id)(w, S("setTitle:"), SEND(id, const char *)(CLASS("NSString"), S("stringWithUTF8String:"), title));
  SEND(void, id)(w, S("setContentView:"), SEND(id)(SEND(id)((id)of, S("alloc")), S("init")));
  SEND(void)(app, S("finishLaunching"));
  if (quiet) SEND(void)(w, S("orderFrontRegardless"));
  else SEND(void, id)(w, S("makeKeyAndOrderFront:"), NULL), SEND(void, BOOL)(app, S("activateIgnoringOtherApps:"), YES);
  return &the;
}
int window_wait(window *w, int64_t millis) {
  id pool = SEND(id)(SEND(id)(CLASS("NSAutoreleasePool"), S("alloc")), S("init")), app = SEND(id)(CLASS("NSApplication"), S("sharedApplication"));
  id until = SEND(id, double)(CLASS("NSDate"), S("dateWithTimeIntervalSinceNow:"), (double)millis / 1000);
  id event = SEND(id, unsigned long, id, CFStringRef, BOOL)(app, S("nextEventMatchingMask:untilDate:inMode:dequeue:"), ~0ul, until, CFSTR("kCFRunLoopDefaultMode"), YES);
  if (event) SEND(void, id)(app, S("sendEvent:"), event);
  SEND(void)(w->of, S("displayIfNeeded"));
  int open = SEND(BOOL)(w->of, S("isVisible"));
  return SEND(void)(pool, S("drain")), open;
}
void window_press(window *w, double x, double y) {
  id view = SEND(id)(w->of, S("contentView"));
  CGPoint at = {x, SEND(CGRect)(view, S("bounds")).size.height - y};
  long number = SEND(long)(w->of, S("windowNumber"));
  id event = SEND(id, unsigned long, CGPoint, unsigned long, double, long, id, long, long, float)(CLASS("NSEvent"), S("mouseEventWithType:location:modifierFlags:timestamp:windowNumber:context:eventNumber:clickCount:pressure:"), 1, at, 0, 0, number, NULL, 0, 1, 1);
  SEND(void, id)(view, S("mouseDown:"), event);
}
// The view stays, and calls no more once this is gone from the screen.
void window_close(window *w) { SEND(void)(w->of, S("close")); }

void canvas_fill(canvas *on, double x, double y, double width, double height, const color *with) {
  CGContextSetRGBFillColor((CGContextRef)on, with->red, with->green, with->blue, 1);
  CGContextFillRect((CGContextRef)on, CGRectMake(x, y, width, height));
}
