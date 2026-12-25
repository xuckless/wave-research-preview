// bun use.ts LIBRARY. `i64_fast` gives a number while it fits, and a BigInt beyond.
import { dlopen, FFIType as T, ptr } from "bun:ffi";

const { symbols: stats } = dlopen(process.argv[2], {
  stats_mean: { args: [T.ptr, T.i64_fast, T.ptr], returns: T.i32 },
  stats_counter_new: { args: [], returns: T.ptr },
  stats_counter_add: { args: [T.ptr, T.i64_fast], returns: T.i64_fast },
  stats_counter_free: { args: [T.ptr], returns: T.void },
});
const out = new Float64Array(1);
let ok = stats.stats_mean(ptr(new Float64Array([1, 2, 6])), 3, ptr(out)) === 0 && out[0] === 3;
ok &&= stats.stats_mean(null, 0, ptr(out)) === 1;
const counter = stats.stats_counter_new();
stats.stats_counter_add(counter, 5);
ok &&= stats.stats_counter_add(counter, 7) === 12;
stats.stats_counter_free(counter);
console.log(ok ? "ok" : "WRONG");
process.exit(ok ? 0 : 1);
