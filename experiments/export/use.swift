var m = 0.0
var ok = stats_mean([1, 2, 6], 3, &m) == 0 && m == 3 && stats_mean([], 0, &m) == 1
let c = stats_counter_new()
_ = stats_counter_add(c, 5); ok = ok && stats_counter_add(c, 7) == 12; stats_counter_free(c)
var p = stats_point(x: 1, y: 1), q = stats_point(x: 2, y: 3); stats_shift(&p, &q); ok = ok && p.x == 3 && p.y == 4
print(ok ? "ok" : "WRONG")
