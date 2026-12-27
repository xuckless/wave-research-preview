//! What `std.wave` declares, as C. One row per function, or two where fractions are done differently.

use super::*;

enum On {
    Any,
    Whole,
    Fraction,
    /// A `fs.appended`. The other rows of such a function are for the other files.
    Appended,
}
use On::*;

/// How a library function that may pause takes its part in the turns, where there are tasks.
pub enum Turns {
    None,
    /// The row pauses by itself, and may be cut off there.
    Pauses,
    /// It is done at once, unless the task is cancelled already. Then others may get a turn.
    AtOnce,
    /// The same for what uses something up: it is always done.
    Finishes,
    /// It hands its elements to a function that may pause, and finishes what it began.
    Shielded,
}

/// `io` says that the program's tasks wait for what is outside of it.
pub fn turns(module: &str, name: &str, on: Option<&Ty>, io: bool) -> Turns {
    match (module, name) {
        ("fs", "persist") if io => Turns::Shielded,
        ("isolate", "run") if io => Turns::Pauses,
        ("isolate", _) => Turns::AtOnce,
        ("net", "close") => Turns::Finishes,
        ("fs", "close" | "discard" | "persist") => Turns::Finishes,
        ("fs", "name_bytes") => Turns::None,
        ("term", "read") if !io => Turns::AtOnce,
        // A `fs.temp_file` is in memory.
        ("fs", "create_temp") => Turns::AtOnce,
        ("fs", "write") if !on.is_some_and(is_appended) => Turns::AtOnce,
        ("fs", _) if !io => Turns::AtOnce,
        ("proc", "stop") => Turns::Shielded,
        (_, "drain") => Turns::Shielded,
        _ => Turns::Pauses,
    }
}

/// Module, name, which numbers it is for, and the C. A row that mentions `$r` fills it in, starting from zeros; any other
/// is an expression. In a row:
/// `$wait{…}` runs an operation that may pause, `$w` is what it waits with, and `t->gone` says whether it was cut off
/// `$each{…|…}` gives an element to the function or block `$1`, in the loop that is in front
/// `$keep{…|…}` declares a variable by its type and name, which the row still needs after a block that may pause
/// `$0` `$1` `$2` the arguments, `$p0` `$p1` a pointer to one, `$r` the result, `$t` a fresh name, `$at` where, `$depth`, `$calls` how many are around it
/// `$T` `$U` the first type arguments, `$V` the first parameter's type, `$R` the result's, `$Y` that of what a block is given, `$O` with a failure, `$E` the failure
/// `$N` the name of a number type, `$n` an array's length
/// `$drop` `$dropU` `$copy` `$eq` `$show` functions on pointers to a `$T` or `$U`
/// `$dropper` `$holder` the first of these, and the one that gives its senders to a task, as pointers to functions
/// `$sends` whether it has an end of a channel, `$kind` a number for the type
/// `$tag0` the variant that the first argument is, `$mark(…)` says whether the `option` in the result is `some`
/// `$key` a pointer to a map's key, `$own` a copy of the key to keep
/// `$sure` whether the list of this `push` has room for all that its loop pushes, where the loop asked
/// `$sort` a function that sorts, by order or by the function given
/// `$made` makes the element `$t` of an array with the function `$0`, and leaves the loop once that fails
/// `$isolated` a function that runs the one given in an isolate, `$away` one that gives what `$w` needs to that
type Row = (&'static str, &'static str, On, &'static str);

const FIND: &str = "uint32_t $t_h = $V_hash($key); int64_t $t_i = $V_find($0, $key, $t_h);";

/// The elements go one by one, and then the room they were in.
const DRAIN: &str = "$each{for (int64_t $t = 0; $t < $0.len; $t++) |$0.data[$t]} if ($0.cap) wave_free(ROOM($0));";

/// What may take long with little to work on. It waits for others, or for as many comparisons as there are.
const LONG: &[&str] = &["$sort(", "term_"];

const ROWS: &[Row] = &[
    ("core", "min", Any, "min_$N($0, $1)"),
    ("core", "max", Any, "max_$N($0, $1)"),
    ("core", "abs", Any, "abs_$N($0, $at)"),
    ("core", "checked_add", Any, "$r.tag = try_add_$N($0, $1, &$r.as.v1._0);"),
    ("core", "checked_sub", Any, "$r.tag = try_sub_$N($0, $1, &$r.as.v1._0);"),
    ("core", "checked_mul", Any, "$r.tag = try_mul_$N($0, $1, &$r.as.v1._0);"),
    ("core", "ms", Any, "if (UNLIKELY(__builtin_mul_overflow($0, INT64_C(1000000), &$r))) wave_trap($at, \"ms(%lld) in nanoseconds does not fit in `i64`\", (long long)$0);"),
    ("core", "sec", Any, "if (UNLIKELY(__builtin_mul_overflow($0, INT64_C(1000000000), &$r))) wave_trap($at, \"sec(%lld) in nanoseconds does not fit in `i64`\", (long long)$0);"),
    ("core", "dbg", Any, "string $t = string_empty; $show(&$t, $p0); wave_dbg($t, $at); string_drop(&$t); (void)$r;"),
    ("core", "mb", Any, "if (UNLIKELY(__builtin_mul_overflow($0, INT64_C(1048576), &$r))) wave_trap($at, \"mb(%lld) in bytes does not fit in `i64`\", (long long)$0);"),
    ("core", "replace", Any, "$r = *$0; *$0 = $1;"),
    ("core", "swap_places", Any, "$T $t = *$0; *$0 = *$1; *$1 = $t; (void)$r;"),
    ("option", "is_some", Any, "$tag0 == 1"),
    ("option", "unwrap_or", Any, "if ($tag0) { $r = $0.as.v1._0; $drop($p1); } else $r = $1;"),
    ("vec", "new", Any, "{(void *)wave_nowhere, 0, 0}"),
    ("vec", "with_room", Any, "if (UNLIKELY($0 < 0)) wave_trap($at, \"`vec.with_room` of %lld values\", (long long)$0); \
        $r.data = (void *)wave_nowhere; $r.cap = $0; if ($0) $r.data = wave_alloc($0, sizeof($T));"),
    ("vec", "push", Any, "$V_put($0, $1, $sure)"),
    // What the new ones own is copied where they lie by then.
    ("vec", "append", Any, "int64_t $t = $0->len; wave_append((wave_list *)$0, $1.data, $1.len, sizeof($T)); for (; $t < $0->len; $t++) $0->data[$t] = $copy(&$0->data[$t]); (void)$r;"),
    // A list that never had room takes that of the other.
    ("vec", "append_moved", Any, "if ($0->cap) { wave_append((wave_list *)$0, $1.data, $1.len, sizeof($T)); if ($1.cap) wave_free(ROOM($1)); } else *$0 = $1; (void)$r;"),
    ("vec", "pop", Any, "$V_pop($0, $at)"),
    ("parallel", "joined", Any, "wave_list $t = wave_joined((wave_list *)$0.data, $0.len, sizeof($T)); if ($0.cap) wave_free(ROOM($0)); $r = ($R){$t.data, $t.len, $t.cap};"),
    ("parallel", "sorters", Any, "$sorters"),
    ("vec", "insert_at", Any, "$V_insert_at($0, $1, $2, $at)"),
    ("vec", "remove_at", Any, "$V_remove_at($0, $1, $at)"),
    ("vec", "clear", Any, "for (int64_t $t = 0; $t < $0->len; $t++) $drop(&$0->data[$t]); $0->len = 0; (void)$r;"),
    ("slice", "len", Any, "wave_len($0.len, sizeof *$0.data)"),
    ("vec", "turn", Any, "for (int64_t $t = 0, $t_to = $0->len - 1; $t < $t_to; $t++, $t_to--) { $T $t_x = $0->data[$t]; $0->data[$t] = $0->data[$t_to]; $0->data[$t_to] = $t_x; } (void)$r;"),
    ("slice", "swap", Any, "WAVE_SWAP($T, $0, $1, $2, $at)"),
    ("slice", "lift", Any, "index_in($1, $0.len, $at); $keep{int64_t|$t} = $1; $keep{$T|$t_lifted} = $0.data[$t]; $each{|($Y){$0.data, $0.len, &$t, &$t_lifted}} $0.data[$t] = $t_lifted;"),
    ("slice", "lifted", Any, "$0.lifted"),
    ("slice", "pull", Any, "index_in($1, $0.len, $at); $0.data[*$0.at] = $0.data[$1]; *$0.at = $1"),
    ("slice", "sort", Any, "$sort($0.data, $0.len, 0, $depth)"),
    ("slice", "sort_by", Any, "$sort($0.data, $0.len, $1, $depth)"),
    ("slice", "count", Any, "WAVE_COUNT($T, $r, $0, $eq(&$0.data[$t], $p1), $t)"),
    ("slice", "sum", Whole, "total_$N(0, $0.data, $0.len, $at)"),
    ("slice", "sum", Fraction, "sum_$N($0.data, $0.len)"),
    ("slice", "dot", Whole, "same_len($0.len, $1.len, $at); for (int64_t $t = 0; $t < $0.len; $t++) $r = add_$N($r, mul_$N($0.data[$t], $1.data[$t], $at), $at);"),
    ("slice", "dot", Fraction, "same_len($0.len, $1.len, $at); $r = dot_$N($0.data, $1.data, $0.len);"),
    ("slice", "pair", Any, "index_in($1, $0.len, $at); index_in($2, $0.len, $at); if ($1 != $2) $r = ($R){&$0.data[$1], &$0.data[$2]};"),
    ("slice", "split", Any, "if (UNLIKELY($1 < 0 || $1 > $0.len)) wave_trap($at, \"%lld does not split a length of %lld\", (long long)$1, (long long)$0.len); \
        $r = ($R){{$0.data, $1}, {$0.data + $1, $0.len - $1}};"),
    ("slice", "chunks", Any, "if (UNLIKELY($1 <= 0)) wave_trap($at, \"chunks of %lld\", (long long)$1); $r = ($R){$0, $1};"),
    ("slice", "same_bytes", Any, "wave_same_bytes($0.data, $0.len, $1.data, $1.len)"),
    ("slice", "find_bytes", Any, "$r.as.v1._0 = str_find((str){$0.data, $0.len}, (str){$1.data, $1.len}); $r.tag = $r.as.v1._0 >= 0;"),
    ("slice", "join", Any, "str_join($0.data, $0.len, $1)"),
    ("items", "collect", Any, "$r.data = (void *)wave_nowhere; $V $t = $0; for (str $t_piece; next_piece(&$t, &$t_piece);) $R_push(&$r, string_copy($t_piece));"),
    ("buf", "new", Any, "if (UNLIKELY($0 < 0)) wave_trap($at, \"a `buf` cannot hold %lld values\", (long long)$0); \
        $r.data = (void *)wave_nowhere; $r.cap = $0; if ($0) $r.data = wave_alloc($0, sizeof($T));"),
    ("buf", "from_vec", Any, "wave_list $t = {(void *)$0.data, $0.len, $0.cap}; wave_fill(&$t, sizeof($T)); $r = ($R){.data = (void *)$t.data, .len = $t.len, .cap = $t.cap};"),
    ("vec", "from_buf", Any, "{.data = $0.data, .len = $0.len, .cap = $0.cap}"),
    ("buf", "push", Any, "if (UNLIKELY($0->len == $0->cap)) wave_trap($at, \"`push` on a `buf` of %lld with no place left\", (long long)$0->cap); $0->data[$0->len++] = $1"),
    ("buf", "pop", Any, "if (UNLIKELY(!$0->len)) wave_trap($at, \"`pop` on an empty buf\"); $r = $0->data[--$0->len];"),
    ("buf", "swap", Any, "WAVE_SWAP($T, *$0, $1, $2, $at)"),
    ("buf", "pair", Any, "index_in($1, $0->len, $at); index_in($2, $0->len, $at); if ($1 != $2) $r = ($R){&$0->data[$1], &$0->data[$2]};"),
    ("buf", "len", Any, "wave_len($0->len, sizeof *$0->data)"),
    ("buf", "cap", Any, "$0->cap"),
    ("vec", "drain", Any, DRAIN),
    ("buf", "drain", Any, DRAIN),
    ("ringbuf", "new", Any, "if (UNLIKELY($0 < 0)) wave_trap($at, \"a `ringbuf` cannot hold %lld values\", (long long)$0); \
        $r.data = (void *)wave_nowhere; $r.cap = $0; if ($0) $r.data = wave_alloc($0, sizeof($T));"),
    ("ringbuf", "push_back", Any, "if (UNLIKELY($0->len == $0->cap)) wave_trap($at, \"`push_back` on a `ringbuf` of %lld with no place left\", (long long)$0->cap); $0->data[RING(*$0, $0->len)] = $1; $0->len++"),
    ("ringbuf", "push_front", Any, "if (UNLIKELY($0->len == $0->cap)) wave_trap($at, \"`push_front` on a `ringbuf` of %lld with no place left\", (long long)$0->cap); \
        $0->first = ($0->first ? $0->first : $0->cap) - 1; $0->len++; $0->data[$0->first] = $1"),
    ("ringbuf", "pop_back", Any, "if (UNLIKELY(!$0->len)) wave_trap($at, \"`pop_back` on an empty ringbuf\"); $0->len--; $r = $0->data[RING(*$0, $0->len)];"),
    ("ringbuf", "pop_front", Any, "if (UNLIKELY(!$0->len)) wave_trap($at, \"`pop_front` on an empty ringbuf\"); $r = $0->data[$0->first]; int64_t $t = $0->first + 1; $0->first = $t == $0->cap ? 0 : $t; $0->len--;"),
    ("ringbuf", "len", Any, "wave_len($0->len, sizeof *$0->data)"),
    ("ringbuf", "cap", Any, "wave_len($0->cap, sizeof *$0->data)"),
    ("ringbuf", "drain", Any, "$each{for (int64_t $t = 0; $t < $0.len; $t++) |$0.data[RING($0, $t)]} if ($0.cap) wave_free(ROOM($0));"),
    ("store", "drain", Any, DRAIN),
    ("pool", "drain", Any, "$each{for (int64_t $t = 0; $t < $0.len; $t++) if ($0.data[$t].live) |$0.data[$t].value} \
        if ($0.cap) wave_free(ROOM($0)); if ($0.free.cap) wave_free($0.free.data, $0.free.cap, sizeof *$0.free.data);"),
    ("array", "from_fn", Any, "for (int64_t $t = 0; $t < $n; $t++) { $made } (void)$r;"),
    ("array", "drain", Any, "$each{for (int64_t $t = 0; $t < $n; $t++) |$0.at[$t]}"),
    ("map", "new", Any, "$R_new()"),
    ("map", "len", Any, "$0->live"),
    ("map", "insert", Any, "$find if ($t_i < 0) $V_append($0, $1, $2, $t_h); \
        else { $drop(&$0->data[$t_i].key); $dropU(&$0->data[$t_i].value); $0->data[$t_i].key = $1; $0->data[$t_i].value = $2; } (void)$r;"),
    ("map", "lookup", Any, "$find if ($t_i >= 0) $r = &$0->data[$t_i].value;"),
    ("map", "entry", Any, "$find if ($t_i < 0) $r = &$V_append($0, $own, $2, $t_h)->value; else { $dropU($p2); $r = &$0->data[$t_i].value; }"),
    ("map", "remove", Any, "$find if ($t_i >= 0) { $mark(1); $r.as.v1._0 = $0->data[$t_i].value; $drop(&$0->data[$t_i].key); $V_forget($0, $t_h, $t_i); }"),
    ("map", "contains", Any, "$V_find($0, $key, $V_hash($key)) >= 0"),
    ("store", "new", Any, "{(void *)wave_nowhere, 0, 0}"),
    ("store", "add", Any, "$V_add($0, $1, $at)"),
    ("store", "len", Any, "$0->len"),
    ("pool", "new", Any, "$R_new()"),
    ("pool", "add", Any, "$V_add($0, $1, $at)"),
    ("pool", "remove", Any, "$V_remove($0, $1, $at)"),
    ("pool", "is_live", Any, "$V_is_live($0, $1)"),
    ("pool", "len", Any, "$0->live"),
    ("pool", "pair", Any, "if (UNLIKELY(!$V_is_live($0, $1) || !$V_is_live($0, $2))) wave_trap($at, \"`pair` was given a stale handle\"); \
        if ($1.index != $2.index) $r = ($R){&$0->data[$1.index].value, &$0->data[$2.index].value};"),
    ("str", "len", Any, "wave_text_len($0.len)"),
    ("str", "bytes", Any, "{(uint8_t *)$0.data, $0.len}"),
    ("str", "words", Any, "{.left = $0, .cut = WORDS}"),
    ("str", "lines", Any, "{.left = $0, .cut = LINES}"),
    ("str", "split", Any, "if (UNLIKELY(!$1.len)) wave_trap($at, \"`split` by an empty text\"); $r = ($R){.left = $0, .by = $1, .cut = SPLIT};"),
    ("str", "trim", Any, "str_trim($0)"),
    ("str", "find", Any, "$r.as.v1._0 = str_find($0, $1); $r.tag = $r.as.v1._0 >= 0;"),
    ("str", "contains", Any, "str_find($0, $1) >= 0"),
    ("str", "starts_with", Any, "str_starts_with($0, $1)"),
    ("str", "ends_with", Any, "str_ends_with($0, $1)"),
    ("str", "replace_all", Any, "if (UNLIKELY(!$1.len)) wave_trap($at, \"`replace_all` of an empty text\"); $r = str_replace_all($0, $1, $2);"),
    ("str", "repeat", Any, "str_repeat($0, $1)"),
    ("str", "ascii_upper", Any, "str_flip_case($0, 'a')"),
    ("str", "ascii_lower", Any, "str_flip_case($0, 'A')"),
    ("str", "parse_f64", Any, "$r.tag = parse_f64($0, &$r.as.v1._0);"),
    ("str", "parse_i64", Any, "$r.tag = parse_i64($0, &$r.as.v1._0);"),
    ("blob", "new", Any, "$r.data = (void *)wave_nowhere; $r.len = $0.len; \
        if ($0.len) { $r.copies = wave_alloc(8 + $0.len, 1); *$r.copies = 1; $r.data = memcpy($r.copies + 1, $0.data, (size_t)$0.len); }"),
    ("blob", "len", Any, "wave_text_len($0->len)"),
    ("blob", "bytes", Any, "{$0->data, $0->len}"),
    ("string", "append", Any, "string_push($0, $1)"),
    ("string", "from_code", Any, "$r.tag = string_from_code($0, &$r.as.v1._0);"),
    ("string", "view", Any, "$r.tag = wave_is_utf8($0.data, $0.len); $r.as.v1._0 = (str){$0.data, $0.len};"),
    ("string", "from_bytes", Any, "$r.tag = wave_is_utf8($0.data, $0.len); if ($r.tag) $r.as.v1._0 = string_copy((str){$0.data, $0.len});"),
    ("string", "from_c", Any, "if (UNLIKELY($1 < 0)) wave_trap($at, \"`string.from_c` with a limit of %lld\", (long long)$1); $r.tag = string_from_c((const char *)*$p0, $1, &$r.as.v1._0);"),
    ("array", "filled", Any, "for (int64_t $t = 0; $t < $n; $t++) $r.at[$t] = $copy($p0);"),
    ("array", "len", Any, "$n"),
    ("math", "sqrt", Any, "sqrt($0)"),
    ("math", "sin", Any, "sin($0)"),
    ("math", "cos", Any, "cos($0)"),
    ("math", "pow", Any, "pow($0, $1)"),
    ("math", "floor", Any, "floor($0)"),
    ("math", "round", Any, "round($0)"),
    // The interpreter, Clang and the chips leave other bits in what is not a number.
    ("math", "bits", Any, "double $t = $0; if ($t != $t) $r = 0x7ff8000000000000u; else memcpy(&$r, &$t, 8);"),
    ("math", "from_bits", Any, "uint64_t $t = $0; memcpy(&$r, &$t, 8);"),
    ("math", "bits32", Any, "float $t = $0; if ($t != $t) $r = 0x7fc00000u; else memcpy(&$r, &$t, 4);"),
    ("math", "from_bits32", Any, "uint32_t $t = $0; memcpy(&$r, &$t, 4);"),
    ("term", "print", Any, "term_print($0)"),
    ("term", "print_error", Any, "term_print_error($0)"),
    ("term", "write", Any, "term_write($0.data, $0.len)"),
    ("term", "read_line", Any, "$r.tag = term_read_line(&$r.as.v1._0);"),
    ("term", "read", Any, "if (UNLIKELY($0 < 1)) wave_trap($at, \"`term.read` asks for at least one byte, not for %lld\", (long long)$0); \
        string $t; WAVE_OUTSIDE(t); term_read($0, &$t, MAY_WAIT); WAVE_INSIDE(t); $t = wave_taken_in(t, $t); $r = ($R){$t.data, $t.len, $t.cap};"),
    ("isolate", "run", Any, "if (UNLIKELY($0 < 1)) wave_trap($at, \"`isolate.run` allows at least one byte, not %lld\", (long long)$0); $r = $isolated($2, $0, $1, $depth);"),
    // See `Emit::asks`.
    ("isolate", "outside", Any, "0"),
    ("clock", "sleep", Any, "$wait{wave_sleep(t, &$w, $0, $at)} (void)$r;"),
    ("clock", "now", Any, "(int64_t)wave_now(t ? t->x : NULL)"),
    ("clock", "left", Any, "{ __int128 $t = (__int128)$0 - ((__int128)(int64_t)wave_now(t ? t->x : NULL) - $1); $r = $t > $0 ? $0 : $t < 0 ? 0 : (int64_t)$t; }"),
    ("clock", "wall", Any, "wave_date $t = wave_wall(); $r = ($R){$t.seconds, $t.nanos};"),
    ("clock", "pretend", Any, "wave_wall_pretend((wave_date){$0.f_seconds, $0.f_nanos}, $at); (void)$r;"),
    // One step each, as C has it. The one order of all of them is `__ATOMIC_SEQ_CST`.
    ("atomic", "new", Any, "{$0}"),
    ("atomic", "load", Any, "__atomic_load_n(&$0->f_value, __ATOMIC_SEQ_CST)"),
    ("atomic", "store", Any, "__atomic_store_n(&$0->f_value, $1, __ATOMIC_SEQ_CST)"),
    ("atomic", "swap", Any, "__atomic_exchange_n(&$0->f_value, $1, __ATOMIC_SEQ_CST)"),
    ("atomic", "add", Any, "$r = __atomic_fetch_add(&$0->f_value, $1, __ATOMIC_SEQ_CST); (void)add_$N($r, $1, $at);"),
    ("atomic", "max", Any, "__atomic_fetch_max(&$0->f_value, $1, __ATOMIC_SEQ_CST)"),
    ("atomic", "bit_or", Any, "__atomic_fetch_or(WAVE_BITS(&$0->f_value), $1, __ATOMIC_SEQ_CST)"),
    ("atomic", "bit_and", Any, "__atomic_fetch_and(WAVE_BITS(&$0->f_value), $1, __ATOMIC_SEQ_CST)"),
    ("atomic", "cas", Any, "$r = $1; __atomic_compare_exchange_n(&$0->f_value, &$r, $2, false, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);"),
    ("simd", "load", Any, "if (UNLIKELY($1 < 0 || $1 > $0.len - 16)) wave_trap($at, \"16 bytes from %lld are not all in a length of %lld\", (long long)$1, (long long)$0.len); memcpy(&$r, $0.data + $1, 16);"),
    ("simd", "splat", Any, "$0 + (wave_u8x16){0}"),
    ("simd", "equal", Any, "(wave_u8x16)($0 == $1)"),
    ("simd", "either", Any, "$0 | $1"),
    // Half of the lanes at a time, whose first one is in the lowest bits.
    ("simd", "first", Any, "uint64_t $t[2]; memcpy($t, $p0, 16); $r = $t[0] ? __builtin_ctzll($t[0]) / 8 : $t[1] ? 8 + __builtin_ctzll($t[1]) / 8 : 16;"),
    ("rand", "repeatable", Any, "wave_repeatable_of((uint64_t)$0)"),
    ("rand", "range", Any, "$r = (int64_t)((uint64_t)$1 + wave_below($0, wave_count_in($1, $2, $at), $at));"),
    ("rand", "fraction", Any, "(double)(wave_number($0) >> 11) * 0x1p-53"),
    ("rand", "shuffle", Any, "for (int64_t $t = $1.len; $t > 1; $t--) { int64_t $t_j = (int64_t)wave_below($0, (uint64_t)$t, 0); \
        $T $t_x = $1.data[$t - 1]; $1.data[$t - 1] = $1.data[$t_j]; $1.data[$t_j] = $t_x; } (void)$r;"),
    ("rand", "secret_range", Any, "$r = (int64_t)((uint64_t)$0 + wave_below(NULL, wave_count_in($0, $1, $at), $at));"),
    ("rand", "secret_bytes", Any, "if (UNLIKELY($0 < 0)) wave_trap($at, \"there are no %lld bytes\", (long long)$0); \
        $r.data = (void *)wave_nowhere; $r.len = $r.cap = $0; if ($0) wave_secret($r.data = wave_alloc($0, 1), $0, $at);"),
    ("env", "get", Any, "str $t; if (wave_env($0, &$t)) { if (wave_is_utf8($t.data, $t.len)) $r.ok.tag = 1, $r.ok.as.v1._0 = string_copy($t); \
        else $r = ($O){.err = {.tag = 0}, .failed = true}; }"),
    ("env", "pretend", Any, "wave_env_pretend($0, $1, $at)"),
    ("signal", "new", Any, "{0}"),
    ("signal", "notify", Any, "wave_notify($0)"),
    ("signal", "wait", Any, "$wait{wave_wait_for(t, &$w, $0, $at)} (void)$r;"),
    ("channel", "new", Any, "$r.f_rx = wave_channel_new(t, $0, sizeof($T), $dropper, $holder, &$r.f_tx, $at);"),
    // The handler is for the checker: C is given it, and the hook knows its state alone.
    ("mutex", "new", Any, "{0, $0}"),
    ("hook", "new", Any, "wave_hook_new($p0, $dropper, sizeof($T), $kind, $sends)"),
    ("hook", "id", Any, "(void *)*$p0"),
    // `$1` is the block, as for an `access fn`. What is found before it may wait is not there afterwards, but the number is.
    ("hook", "state", Any, "wave_hook *$t = wave_hook_enter(*$p0, ALONE); if ($t) { $each{|($T *)$t->state} wave_hook_give_back(*$p0); }"),
    ("hook", "close", Any, "wave_hook_shut($0)"),
    ("channel", "reserve", Any, "$wait{wave_reserve(t, &$w, *$0, $at)} if (!t->gone) { \
        if ($w.state == REFUSED) $r.failed = true; else $each{|(wave_slot){(*$0)->to}} }"),
    ("channel", "put", Any, "wave_slot $t = $0; wave_put(&$t, $p1);"),
    ("channel", "send", Any, "$wait{wave_reserve(t, &$w, *$0, $at)} if (!t->gone && $w.state == HAPPENED) wave_put((wave_slot[1]){{(*$0)->to}}, $p1); \
        else { $drop($p1); $r.failed = !t->gone; }"),
    ("channel", "offer", Any, "wave_offer(*$0, $p1)"),
    ("channel", "recv", Any, "$wait{wave_recv(t, &$w, *$0, &$r.as.v1._0, $at)} if (!t->gone) $mark($w.state == HAPPENED);"),
    ("channel", "poll", Any, "$r.tag = wave_poll(*$0, &$r.as.v0._0);"),
    ("channel", "drain", Any, "$wait{wave_drain(t, &$w, $0, $at)} \
        $each{for ($T $t_x; wave_channel_take($0, &$t_x);) |$t_x} wave_receiver_drop($0);"),
    ("net", "listen", Any, "$net{wave_net_start(t, &$w, IN_LISTEN, 0, NULL, $0, 1, $at)} if (!t->gone) { \
        if ($w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true}; else { $r.ok = $w.fd; WAVE_HAS(t, A_SOCKET, .socket = $w.fd); } }"),
    ("net", "connect", Any, "$net{wave_net_start(t, &$w, IN_CONNECT, 0, NULL, $0, 1, $at)} if (!t->gone) { \
        if ($w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true}; else { $r.ok = ($R){$w.fd, $w.fd}; WAVE_HAS(t, A_SOCKET, .socket = $w.fd); } }"),
    ("net", "accept", Any, "$net{wave_net_start(t, &$w, IN_ACCEPT, *$0, NULL, (str){0}, 1, $at)} if (!t->gone) { \
        if ($w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true}; else { $r.ok = ($R){$w.fd, $w.fd}; WAVE_HAS(t, A_SOCKET, .socket = $w.fd); } }"),
    ("net", "read", Any, "if (UNLIKELY($1 < 1)) wave_trap($at, \"`net.read` asks for at least one byte, not for %lld\", (long long)$1); \
        $net{wave_net_start(t, &$w, IN_READ, *WAVE_INCOMING($0), NULL, (str){0}, wave_most_of(t, $1), $at)} if (!t->gone) { \
        if ($w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true}; else { string $t = wave_taken_in(t, $w.read); $r.ok = ($R){$t.data, $t.len, $t.cap}; } }"),
    ("net", "read_all", Any, "if (UNLIKELY($1 < 0)) wave_trap($at, \"the limit of `net.read_all` is %lld bytes\", (long long)$1); \
        $net{wave_net_start(t, &$w, IN_READ_ALL, *WAVE_INCOMING($0), NULL, (str){0}, wave_most_of(t, $1), $at)} if (!t->gone) { \
        if ($w.error == WAVE_NET(NET_TOO_MUCH)) wave_most_was($w.most, $1); \
        $w.read = wave_taken_in(t, $w.read); \
        if (!$w.error && !wave_is_utf8($w.read.data, $w.read.len)) string_drop(&$w.read), $w.error = WAVE_NET(NET_NOT_TEXT); \
        if ($w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true}; else $r.ok = $w.read; }"),
    ("net", "write", Any, "$net{wave_net_start(t, &$w, IN_WRITE, *WAVE_OUTGOING($0), WAVE_OUTGOING($0), (str){$1.data, $1.len}, 1, $at)} if (!t->gone && $w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true};"),
    ("net", "finish", Any, "$net{wave_net_start(t, &$w, IN_FINISH, *WAVE_OUTGOING($0), WAVE_OUTGOING($0), (str){0}, 1, $at)} if (!t->gone && $w.error) $r = ($O){.err = NET_ERR($E, $w.error), .failed = true};"),
    ("net", "port", Any, "wave_net_port(t, *$p0)"),
    ("net", "close", Any, "wave_net_close(t, *(int32_t *)$p0)"),
    ("fs", "open", Any, "WAVE_OUTSIDE(t); int $t = file_open($0, &$r.ok, MAY_WAIT); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true}; else WAVE_HAS(t, A_FILE, .file = $r.ok);"),
    ("fs", "open_under", Any, "WAVE_OUTSIDE(t); int $t = file_open_under($0, $1, &$r.ok, MAY_WAIT); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true}; else WAVE_HAS(t, A_FILE, .file = $r.ok);"),
    ("fs", "read", Any, "if (UNLIKELY($1 < 1)) wave_trap($at, \"`fs.read` asks for at least one byte, not for %lld\", (long long)$1); \
        string $t; wave_source $t_was = *$0; (void)$t_was; WAVE_OUTSIDE(t); int $t_code = file_next($0, $1, &$t, MAY_WAIT); WAVE_INSIDE(t); wave_file_read(t, $t_was, $0); \
        if ($t_code) $r = ($O){.err = FS_ERR($E, $t_code), .failed = true}; else $t = wave_taken_in(t, $t), $r.ok = ($R){$t.data, $t.len, $t.cap};"),
    ("fs", "read_all", Any, "wave_source $t_was = *$0; (void)$t_was; WAVE_OUTSIDE(t); int $t = file_next($0, INT64_MAX, &$r.ok, MAY_WAIT); WAVE_INSIDE(t); wave_file_read(t, $t_was, $0); if (!$t) $r.ok = wave_taken_in(t, $r.ok); if (!$t && !wave_is_utf8($r.ok.data, $r.ok.len)) string_drop(&$r.ok), $t = NO_TEXT; \
        if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "make_directory", Any, "WAVE_OUTSIDE(t); int $t = directory_make($0); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "remove", Any, "WAVE_OUTSIDE(t); int $t = file_remove($0); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "remove_directory", Any, "WAVE_OUTSIDE(t); int $t = directory_remove($0); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "rename", Any, "WAVE_OUTSIDE(t); int $t = file_rename($0, $1); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "open_append", Any, "WAVE_OUTSIDE(t); int $t = append_open($0, &$r.ok); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true}; else WAVE_HAS(t, AN_APPENDED, .appended = $r.ok);"),
    ("fs", "write", Appended, "WAVE_OUTSIDE(t); int $t = append_write(*$0, (str){$1.data, $1.len}); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "close", Appended, "WAVE_HAD(t, AN_APPENDED, .appended = $0); append_close($0)"),
    ("fs", "facts", Any, "wave_facts $t_own; WAVE_OUTSIDE(t); int $t = file_facts($0, false, &$t_own, MAY_WAIT); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true}; else $r.ok = ($R){{$t_own.kind}, $t_own.size, {$t_own.changed.seconds, $t_own.changed.nanos}};"),
    ("fs", "facts_behind", Any, "wave_facts $t_own; WAVE_OUTSIDE(t); int $t = file_facts($0, true, &$t_own, MAY_WAIT); WAVE_INSIDE(t); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true}; else $r.ok = ($R){{$t_own.kind}, $t_own.size, {$t_own.changed.seconds, $t_own.changed.nanos}};"),
    ("fs", "read_at", Any, "if (UNLIKELY($2 < 1)) wave_trap($at, \"`fs.read_at` asks for at least one byte, not for %lld\", (long long)$2); \
        if (UNLIKELY($1 < 0)) wave_trap($at, \"`fs.read_at` from %lld, which is before the first byte\", (long long)$1); \
        string $t; WAVE_OUTSIDE(t); int $t_code = file_read_at($p0, $1, $2, &$t, MAY_WAIT); WAVE_INSIDE(t); \
        if ($t_code) $r = ($O){.err = FS_ERR($E, $t_code), .failed = true}; else $t = wave_taken_in(t, $t), $r.ok = ($R){$t.data, $t.len, $t.cap};"),
    ("fs", "close", Any, "WAVE_HAD(t, A_FILE, .file = *$p0); WAVE_OUTSIDE(t); file_close($p0); WAVE_INSIDE(t)"),
    ("proc", "command", Any, "$r.f_program = string_copy($0); $r.f_args.data = (void *)wave_nowhere; $r.f_env.data = (void *)wave_nowhere; $r.f_stdin.data = (void *)wave_nowhere; \
        wave_append((wave_list *)&$r.f_args, $1.data, $1.len, sizeof(string)); for (int64_t $t = 0; $t < $1.len; $t++) $r.f_args.data[$t] = string_copy(str_of($1.data[$t])); \
        $r.f_stdout.tag = $r.f_stderr.tag = STREAM_PIPE; $r.f_most = 64 << 20;"),
    ("proc", "run", Any, "WAVE_COMMAND($t, $0, $at) $net{wave_child_start(t, &$w, IN_RUN, wave_child_new(&$t), $at)} if (!t->gone) { WAVE_HAS(t, A_CHILD, .child = $w.child); \
        if ($w.error) $r = ($O){.err = PROC_ERR($E, $w.error), .failed = true}; else { WAVE_FINISHED($r.ok, $w.child) } wave_child_done(t, $w.child); }"),
    ("proc", "start", Any, "WAVE_COMMAND($t, $0, $at) $net{wave_child_start(t, &$w, IN_START, wave_child_new(&$t), $at)} if (!t->gone) { \
        if ($w.error) $r = ($O){.err = PROC_ERR($E, $w.error), .failed = true}, wave_child_done(t, $w.child); else { $r.ok = $w.child; WAVE_HAS(t, A_CHILD, .child = $w.child); } }"),
    ("proc", "read", Any, "$net{wave_child_start(t, &$w, IN_PIECE, *$0, $at)} if (!t->gone && $w.fd >= 0) { $w.read = wave_taken_in(t, $w.read); $mark(1); $r.as.v1._0.tag = (uint8_t)$w.fd; \
        $r.as.v1._0.as.v0._0.data = $w.read.data, $r.as.v1._0.as.v0._0.len = $w.read.len, $r.as.v1._0.as.v0._0.cap = $w.read.cap; }"),
    ("proc", "wait", Any, "WAVE_HAD(t, A_CHILD, .child = $0); $net{wave_child_start(t, &$w, IN_END, $0, $at)} if (!t->gone) { \
        $r.tag = $w.child->ending.how, $r.as.v0._0 = $w.child->ending.with; wave_child_done(t, $w.child); }"),
    ("proc", "stop", Any, "WAVE_HAD(t, A_CHILD, .child = $0); $net{wave_child_start(t, &$w, IN_STOP, $0, $at)} wave_child_done(t, $w.child);"),
    ("proc", "pretend", Any, "WAVE_COMMAND($t, $0, $at) WAVE_OUTSIDE(t); wave_pretend(&$t, $1, (wave_ending){$2->f_ending.tag, $2->f_ending.as.v0._0}, \
        (str){$2->f_out.data, $2->f_out.len}, (str){$2->f_error.data, $2->f_error.len}); WAVE_INSIDE(t);"),
    ("proc", "asked", Any, "$net{wave_wish_wait(t, &$w, $at)} if (!t->gone) $r.tag = (uint8_t)$w.fd;"),
    ("proc", "pretend_asked", Any, "WAVE_OUTSIDE(t); wave_pretend_asked(t, $0, $1.tag, $at); WAVE_INSIDE(t);"),
    ("fs", "create_temp", Any, "(void)$0; $r.ok = string_empty;"),
    ("fs", "write", Any, "string_add($0, $1.data, $1.len); (void)$r;"),
    ("fs", "persist", Any, "WAVE_OUTSIDE(t); int $t = file_write($1, str_of($0)); WAVE_INSIDE(t); string_drop($p0); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "discard", Any, "string_drop($p0)"),
    ("fs", "name_bytes", Any, "string $t; $r.tag = path_bytes($0, &$t); if ($r.tag) $r.as.v1._0 = (__typeof__($r.as.v1._0)){$t.data, $t.len, $t.cap};"),
    ("fs", "size", Any, "int $t = file_size($0, &$r.ok, MAY_WAIT); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "real_path", Any, "WAVE_OUTSIDE(t); int $t = file_real_path($0, &$r.ok, MAY_WAIT); WAVE_INSIDE(t); if (!$t) $r.ok = wave_taken_in(t, $r.ok); if ($t) $r = ($O){.err = FS_ERR($E, $t), .failed = true};"),
    ("fs", "list", Any, "wave_names $t = {(void *)wave_nowhere, 0, 0}; WAVE_OUTSIDE(t); int $t_code = dir_read($0, &$t, MAY_WAIT); WAVE_INSIDE(t); $t = wave_names_taken_in(t, $t); $r.ok = ($R){(void *)wave_nowhere, 0, 0}; \
        for (int64_t $t_i = 0; $t_i < $t.len; $t_i++) $R_push(&$r.ok, (__typeof__(*$r.ok.data)){$t.data[$t_i].name, {$t.data[$t_i].kind}}); \
        if ($t.cap) wave_free(ROOM($t)); if ($t_code) $r = ($O){.err = FS_ERR($E, $t_code), .failed = true};"),
];

/// The steps of a row that wait: how one begins, the C type that `$w` has in it, and which room for callees it takes in a
/// frame. A `wave_wait` comes first in each, and whoever ends the wait finds it by a pointer. Work of an isolate has a type
/// of its own each time, see `away`.
const WAITS: &[(&str, &str, &str)] = &[("$wait{", "wave_wait", "wait"), ("$net{", "wave_net", "net"), ("$file{", "wave_file_call", "file"), ("$work{", "", "work")];

/// These go before the others where tasks wait for what is outside of the program.
const IO_ROWS: &[Row] = &[
    ("isolate", "run", Any, "if (UNLIKELY($0 < 1)) wave_trap($at, \"`isolate.run` allows at least one byte, not %lld\", (long long)$0); \
        $work{($w.work = $2, wave_go_away(t, &$w.away, $away, $0, $1, $calls, $at))} if (!t->gone) $r = $w.out;"),
    ("term", "read", Any, "if (UNLIKELY($0 < 1)) wave_trap($at, \"`term.read` asks for at least one byte, not for %lld\", (long long)$0); \
        $file{($w = (wave_file_call){.size = $0}, wave_file_now(t, &$w, wave_term_read, $at))} if (!t->gone) $w.text = wave_taken_in(t, $w.text), $r = ($R){$w.text.data, $w.text.len, $w.text.cap};"),
    ("fs", "open", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_now(t, &$w, wave_file_open, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else { $r.ok = $w.file; WAVE_HAS(t, A_FILE, .file = $w.file); } }"),
    ("fs", "open_under", Any, "$file{($w = (wave_file_call){.path = $0, .more = $1}, wave_file_now(t, &$w, wave_file_open_under, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else { $r.ok = $w.file; WAVE_HAS(t, A_FILE, .file = $w.file); } }"),
    ("fs", "read", Any, "if (UNLIKELY($1 < 1)) wave_trap($at, \"`fs.read` asks for at least one byte, not for %lld\", (long long)$1); \
        $file{($w = (wave_file_call){.from = $0, .size = wave_most_of(t, $1)}, wave_file_now(t, &$w, wave_file_next, $at))} wave_file_read(t, $w.was, $0); if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $w.text = wave_taken_in(t, $w.text), $r.ok = ($R){$w.text.data, $w.text.len, $w.text.cap}; }"),
    ("fs", "read_all", Any, "$file{($w = (wave_file_call){.from = $0, .size = wave_most_of(t, INT64_MAX)}, wave_file_now(t, &$w, wave_file_next, $at))} wave_file_read(t, $w.was, $0); if (!t->gone) { \
        if (!$w.code) $w.text = wave_taken_in(t, $w.text); if (!$w.code && !wave_is_utf8($w.text.data, $w.text.len)) string_drop(&$w.text), $w.code = NO_TEXT; \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $r.ok = $w.text; }"),
    ("fs", "make_directory", Any, "$file{($w = (wave_file_call){.path = $0}, wave_on_helper(t, &$w.call, IN_FILE, wave_directory_make, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "remove", Any, "$file{($w = (wave_file_call){.path = $0}, wave_on_helper(t, &$w.call, IN_FILE, wave_file_remove, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "remove_directory", Any, "$file{($w = (wave_file_call){.path = $0}, wave_on_helper(t, &$w.call, IN_FILE, wave_directory_remove, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "rename", Any, "$file{($w = (wave_file_call){.path = $0, .more = $1}, wave_on_helper(t, &$w.call, IN_FILE, wave_file_rename, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "open_append", Any, "$file{($w = (wave_file_call){.path = $0}, wave_on_helper(t, &$w.call, IN_FILE, wave_append_open, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else if (!t->gone) { $r.ok = $w.fd; WAVE_HAS(t, AN_APPENDED, .appended = $w.fd); }"),
    ("fs", "write", Appended, "$file{($w = (wave_file_call){.fd = *$0, .more = {$1.data, $1.len}}, wave_on_helper(t, &$w.call, IN_FILE, wave_append_write, &$w, $at))} \
        if (!t->gone && $w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "facts", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_now(t, &$w, wave_file_facts, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $r.ok = ($R){{$w.facts.kind}, $w.facts.size, {$w.facts.changed.seconds, $w.facts.changed.nanos}}; }"),
    ("fs", "facts_behind", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_now(t, &$w, wave_file_facts_behind, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $r.ok = ($R){{$w.facts.kind}, $w.facts.size, {$w.facts.changed.seconds, $w.facts.changed.nanos}}; }"),
    ("fs", "read_at", Any, "if (UNLIKELY($2 < 1)) wave_trap($at, \"`fs.read_at` asks for at least one byte, not for %lld\", (long long)$2); \
        if (UNLIKELY($1 < 0)) wave_trap($at, \"`fs.read_at` from %lld, which is before the first byte\", (long long)$1); \
        $file{($w = (wave_file_call){.lent = $p0, .place = $1, .size = wave_most_of(t, $2)}, wave_file_now(t, &$w, wave_file_read_at, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $w.text = wave_taken_in(t, $w.text), $r.ok = ($R){$w.text.data, $w.text.len, $w.text.cap}; }"),
    ("fs", "persist", Any, "$file{($w = (wave_file_call){.path = $1, .more = str_of($0)}, wave_on_helper(t, &$w.call, IN_FILE, wave_file_persist, &$w, $at))} \
        string_drop($p0); if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true};"),
    ("fs", "real_path", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_now(t, &$w, wave_file_real_path, $at))} if (!t->gone) { \
        if (!$w.code) $w.text = wave_taken_in(t, $w.text); if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $r.ok = $w.text; }"),
    ("fs", "size", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_now(t, &$w, wave_file_size, $at))} if (!t->gone) { \
        if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; else $r.ok = $w.size; }"),
    ("fs", "list", Any, "$file{($w = (wave_file_call){.path = $0}, wave_file_list_near(t, &$w, wave_file_list, $at))} if (!t->gone) { $w.names = wave_names_taken_in(t, $w.names); $r.ok = ($R){(void *)wave_nowhere, 0, 0}; \
        for (int64_t $t_i = 0; $t_i < $w.names.len; $t_i++) $R_push(&$r.ok, (__typeof__(*$r.ok.data)){$w.names.data[$t_i].name, {$w.names.data[$t_i].kind}}); \
        if ($w.names.cap) wave_free(ROOM($w.names)); if ($w.code) $r = ($O){.err = FS_ERR($E, $w.code), .failed = true}; }"),
];

pub(super) fn row(module: &str, name: &str, on: Option<&Ty>, io: bool) -> Option<&'static str> {
    let fits = |r: &&Row| r.0 == module && r.1 == name && match r.2 {
        Any => true,
        Whole => on.is_some_and(|t| !is_float(t)),
        Fraction => on.is_some_and(is_float),
        Appended => on.is_some_and(is_appended),
    };
    IO_ROWS.iter().filter(|_| io).chain(ROWS).find(fits).map(|r| r.3)
}

fn is_appended(t: &Ty) -> bool {
    t.is("fs.appended")
}

/// Whether a library function may trap at the place it is called from. `dbg` only prints the place.
pub fn traps(module: &str, name: &str, on: Option<&Ty>) -> bool {
    name != "dbg" && row(module, name, on, false).is_some_and(|r| r.contains("$at"))
}

/// What the words of a row stand for in one call.
struct Filling<'f> {
    types: &'f [Ty],
    sig: &'f Signature,
    args: &'f [String],
    to: &'f Given,
    fresh: &'f str,
    result: &'f str,
    /// The C type of `$w`.
    waits: &'f str,
    wait: &'f str,
    span: Span,
}

impl Emit<'_> {
    /// Runs an operation of the library in the way that `turns` says.
    pub(super) fn in_turn<T>(&mut self, turns: Turns, span: Span, run: impl FnOnce(&mut Self) -> T) -> T {
        let turn = |cx: &mut Self| {
            let wait = cx.waiter("wave_wait", "wait", &[]);
            let turn = cx.pause("wave_wait", &wait, &format!("wave_turn(t, &{wait}, {})", cx.at(span)));
            cx.line(turn);
        };
        match turns {
            Turns::None => run(self),
            Turns::Pauses => {
                let out = run(self);
                self.cut("t->gone");
                out
            }
            Turns::AtOnce => {
                self.cut("t->scope->cancelled");
                let out = run(self);
                turn(self);
                out
            }
            Turns::Finishes => {
                let out = run(self);
                turn(self);
                out
            }
            Turns::Shielded => {
                let shield = self.shield();
                let out = run(self);
                self.line(format!("wave_leave(&{shield});"));
                out
            }
        }
    }

    /// Fills in a row and runs it. A row that lends an element gives a pointer to it, also to a number. A view that may be
    /// absent is an option, as from any function.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn library(&mut self, row: &str, declared: &Sig, types: &[Ty], sig: &Signature, args: &[String], to: &Given, span: Span) -> (String, Form) {
        if self.state.dead {
            return ("0".into(), Form::Value);
        }
        let (lent, maybe) = peel_maybe(&sig.ret).map_or((&sig.ret, false), |ty| (ty, true));
        let element = (maybe || sig.yields.is_none() && declared.lends.is_some()) && !self.is_view(lent);
        let (kind, form) = if element {
            (reference(lent), Form::Pointer)
        } else {
            (self.out_type(sig), if sig.how == How::Own { Form::Owned } else { Form::Value })
        };
        let unit = kind.is("unit");
        let (fresh, result) = (self.name("t"), if row.contains("$r") && !unit { self.name("r") } else { "0".into() });
        let (mut waits, mut wait) = (String::new(), String::new());
        if let Some((word, c, name)) = WAITS.iter().find(|w| row.contains(w.0)) {
            let own = (*word == "$work{").then(|| self.away(sig));
            waits = own.clone().unwrap_or((*c).into());
            wait = self.waiter(&waits, own.as_deref().unwrap_or(name), &own.iter().map(String::as_str).collect::<Vec<_>>());
        }
        let text = self.expanded(&row.replace("$find", FIND), &Filling { types, sig, args, to, fresh: &fresh, result: &result, waits: &waits, wait: &wait, span });
        let behind = if LONG.iter().any(|w| row.contains(w)) { self.look("WAVE_LOOK_BEHIND", span) } else { String::new() };
        if unit {
            self.line(format!("{text}{}{behind}", if text.ends_with([';', '}']) { "" } else { ";" }));
            return ("0".into(), form);
        }
        let c = if self.clause && int_range(&kind).is_some() { "big".into() } else { self.c(&kind) };
        if result != "0" {
            let declared = self.declare(&c, &result);
            self.line(format!("{declared} = {{0}};\n{text}{behind}"));
            return (result, form);
        }
        let name = self.name("v");
        let declared = self.declare(&c, &name);
        self.line(format!("{declared} = {text};{behind}"));
        (name, form)
    }

    /// Fills in a row together with the steps in it that are written differently for each way to pause.
    fn expanded(&mut self, row: &str, with: &Filling) -> String {
        let words = WAITS.iter().map(|w| w.0).chain(["$each{", "$keep{"]);
        let Some((at, word)) = words.filter_map(|word| Some((row.find(word)?, word))).min() else { return self.filled(row, with) };
        let inside = &row[at + word.len()..];
        let mut deep = 1;
        let close = inside.find(|c| {
            deep += match c { '{' => 1, '}' => -1, _ => 0 };
            deep == 0
        }).expect("a step ends with a brace");
        let before = self.filled(&row[..at], with);
        let step = match inside[..close].split_once('|') {
            Some((head, element)) => {
                let (head, element) = (self.filled(head, with), self.filled(element, with));
                if word == "$keep{" { self.declare(&head, &element) } else { self.each_given(with.to, &head, &element) }
            }
            None => {
                let operation = self.filled(&inside[..close], with);
                self.pause(with.waits, with.wait, &operation)
            }
        };
        before + &step + &self.expanded(&inside[close + 1..], with)
    }

    fn filled(&mut self, row: &str, with: &Filling) -> String {
        let Filling { types, sig, args, fresh, result, wait, span, .. } = *with;
        let mut out = String::new();
        let mut parts = row.split('$');
        out.push_str(parts.next().unwrap());
        for part in parts {
            let (word, rest) = part.split_at(part.find(|c: char| !c.is_ascii_alphanumeric()).unwrap_or(part.len()));
            let glue = |cx: &mut Self, g: Glue, i: usize| match g {
                Glue::Drop if !cx.needs_drop(&types[i]) => "NOTHING".to_string(),
                Glue::Copy if !cx.needs_drop(&types[i]) => "PLAIN".to_string(),
                g => cx.glue(g, &types[i]),
            };
            let new = match word {
                "0" | "1" | "2" => args[word.parse::<usize>().unwrap()].clone(),
                "p0" | "p1" | "p2" => {
                    let i: usize = word[1..].parse().unwrap();
                    let (mode, ty) = &sig.params[i];
                    if *mode != Mode::Move && self.by_pointer(ty, *mode == Mode::Mut) {
                        args[i].clone()
                    } else {
                        format!("(({}[1]){{{}}})", self.c(ty), args[i])
                    }
                }
                "r" => result.into(),
                "t" => fresh.into(),
                "w" => wait.into(),
                "at" => self.at(span),
                "depth" => self.deeper(),
                "calls" => self.bodies.last().unwrap().depth.into(),
                "T" => self.c(&types[0]),
                "U" => self.c(&types[1]),
                "V" => self.c(&sig.params[0].1),
                "R" => self.c(&sig.ret),
                "Y" => self.c(&sig.yields.as_ref().expect("this lends to a block").ty),
                "O" => {
                    let out = self.out_type(sig);
                    self.c(&out)
                }
                "E" => self.c(&sig.err),
                "N" => self.width(&types[0]).into(),
                "n" => types[1].to_string(),
                "drop" => glue(self, Glue::Drop, 0),
                "dropper" => if self.needs_drop(&types[0]) { self.glue(Glue::Drop, &types[0]) } else { "wave_nothing".into() },
                "holder" => if self.sends(&types[0]) { self.glue(Glue::Hold, &types[0]) } else { "0".into() },
                // Nobody else can wake a task then, or safely touch a channel.
                "sends" if self.sends(&types[0]) && !self.across && !matches!(self.root, Root::Tests) => self.refuse(span, "a `hook` with a `channel.sender` in its state, where one thread has all tasks".into()),
                "sends" => self.sends(&types[0]).to_string(),
                "kind" => self.kind(&types[0]).to_string(),
                "dropU" => glue(self, Glue::Drop, 1),
                "copy" => glue(self, Glue::Copy, 0),
                "eq" => glue(self, Glue::Eq, 0),
                "show" => glue(self, Glue::Show, 0),
                "tag0" => {
                    let place = if self.by_pointer(&sig.params[0].1, sig.params[0].0 == Mode::Mut) && sig.params[0].0 != Mode::Move { format!("(*{})", args[0]) } else { args[0].clone() };
                    self.tag(&sig.params[0].1, &place)
                }
                // Without a tag, what is there says it.
                "mark" => if self.w.null_box(&sig.ret).is_some() { "(void)".into() } else { format!("{result}.tag = ") },
                "key" => match &sig.params[1].1 {
                    ty if ty.is("str") => format!("(string[1]){{string_lent({})}}", args[1]),
                    ty if sig.params[1].0 != Mode::Move && self.by_pointer(ty, false) => args[1].clone(),
                    ty => format!("({}[1]){{{}}}", self.c(ty), args[1]),
                },
                "own" => match sig.params[1].1.clone() {
                    ty if ty.is("str") => format!("string_copy({})", args[1]),
                    ty if self.by_pointer(&ty, false) => self.copy_of(&ty, &args[1]),
                    _ => args[1].clone(),
                },
                "sure" => self.sure.get(&span.start).cloned().unwrap_or_else(|| "false".into()),
                "sort" => self.sorter(&types[0], sig.params.get(1).map(|p| &p.1)),
                "sorters" => if place_of(&types[0], "").is_some() { "1".into() } else { "wave_sorters()".into() },
                "made" => {
                    let call = format!("{f}.call({f}.env, {}, {fresh})", self.deeper(), f = args[0]);
                    if sig.err == Ty::Never {
                        format!("{result}.at[{fresh}] = {call};")
                    } else {
                        let drop = glue(self, Glue::Drop, 0);
                        // The error takes the place of the elements.
                        format!("__typeof__({call}) {fresh}_x = {call}; if ({fresh}_x.failed) {{ while ({fresh}--) {drop}(&{result}.ok.at[{fresh}]); {result}.err = {fresh}_x.err, {result}.failed = true; break; }} {result}.ok.at[{fresh}] = {fresh}_x.ok;")
                    }
                }
                "isolated" => {
                    self.works.push(args[2].clone());
                    self.isolated(sig, false)
                }
                "away" => {
                    self.works.push(args[2].clone());
                    format!("run_{}", self.away(sig))
                }
                _ => unreachable!("`${word}` means nothing in a row"),
            };
            out.push_str(&new);
            out.push_str(rest);
        }
        out
    }

    /// A function that runs the third parameter of `sig` in an isolate, and copies what comes out of it. `waits` is for
    /// work that does so where each task has a thread, since a type does not say it there.
    fn isolated(&mut self, sig: &Signature, waits: bool) -> String {
        let work = sig.params[2].1.clone();
        let key = format!("isolated {waits} {work:?}");
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let name = known("isolated", &key);
        self.instances.insert(key, name.clone());
        let Ty::Fn(f) = &work else { unreachable!("it was made from a call") };
        let from = Signature { waits, ..Signature::of_type(f) };
        let wanted = self.out_type(sig);
        let (wanted, takes) = (self.c(&wanted), self.c(&work));
        let call = format!("work.call(work.env, {})", self.passed("depth"));
        let code = self.comes_out(&from, sig, "out", if from.waits { "own.work" } else { "own" }, &call);
        let (own, begins, ends) = if from.waits { ("wave_stay", "wave_stay_in(t, &own, &back, most, within, takes, count)", "&own.work") } else { ("wave_work", "wave_isolate_in(&own, most, within);\nown.own.back = &back", "&own") };
        let more = if waits { "const wave_thing *takes, int count, " } else { "" };
        let text = format!("__attribute__((noinline)) static {wanted} {name}({takes} work, int64_t most, int64_t within, {more}{}) {{\n{wanted} out = {{0}};\n{own} own;\njmp_buf back;\n{begins};\nif (!_setjmp(back)) {{\n{code}wave_isolate_over({ends});\nreturn out;\n}}\n", self.context());
        self.item(Part::Methods, &name, text);
        name
    }

    /// What follows where work of an isolate may have ended well: `call` gives its result, which goes to `out` as `sig` wants
    /// it, and `work` is what it ran in. Then what follows where it has not.
    fn comes_out(&mut self, from: &Signature, sig: &Signature, out: &str, work: &str, call: &str) -> String {
        let given = self.out_type(from);
        let given = self.c(&given);
        // A task that is cancelled ends without a result.
        let (leaves, there) = if from.waits { (format!("wave_stay_out(&{});", work.strip_suffix(".work").unwrap()), "if (!t->gone) ") } else { (format!("wave_isolate_out(&{work});"), "") };
        self.nested(|cx| {
            let before = std::mem::take(&mut cx.state);
            cx.line(if gives_nothing(from) { format!("{call};") } else { format!("{given} r = {call};") });
            cx.line(format!("{leaves}\n{there}{{"));
            let place = if from.err == Ty::Never { "&r" } else { "&r.ok" };
            let copy = if gives_nothing(from) || from.ret == Ty::Never { String::new() } else { format!("{out}.ok = {};", cx.taken_out(&from.ret, place)) };
            if from.err == Ty::Never {
                cx.line(copy);
            } else {
                cx.line(format!("if (!r.failed) {{ {copy} }} else {{"));
                let c = cx.c(&from.err);
                let error = cx.copy_of(&from.err, "&r.err");
                cx.line(format!("{c} e = {error};"));
                let error = cx.widened("e", &from.err, &sig.err);
                cx.line(format!("{out}.err = {error}, {out}.failed = true;\n}}"));
            }
            cx.line(format!("}}\n}} else {{\n{leaves}"));
            let ended = Ty::named("isolate.ended");
            let c = cx.c(&ended);
            cx.line(format!("{c} e = {{.tag = {work}.own.why}};"));
            let error = cx.widened("e", &ended, &sig.err);
            cx.line(format!("{out}.err = {error}, {out}.failed = true;\n}}"));
            cx.state = before;
        }).1
    }

    /// An `await` of an isolate whose work waits. It goes on in the same task, in a frame outside of its isolate.
    pub(super) fn stays(&mut self, sig: &Signature, args: &[String], takes: &[(Ty, String)], span: Span) -> (String, Form) {
        if self.state.dead {
            return ("0".into(), Form::Value);
        }
        let [most, within, work] = args else { unreachable!("it has three") };
        self.works.push(work.clone());
        let Ty::Fn(f) = &sig.params[2].1 else { unreachable!("it was made from a call") };
        let at = self.at(span);
        self.line(format!("if (UNLIKELY({most} < 1)) wave_trap({at}, \"`isolate.run` allows at least one byte, not %lld\", (long long){most});"));
        let (from, wanted, name) = (Signature { waits: true, ..Signature::of_type(f) }, self.out_type(sig), self.name("out"));
        let c = self.c(&wanted);
        let declared = self.declare(&c, &name);
        let takes: Vec<String> = takes.iter().map(|(ty, place)| {
            let kind = if ty.is("net.conn") { format!("A_SOCKET, .socket = *(int32_t *)&{place}") } else if ty.is("fs.file") { format!("A_FILE, .file = {place}") } else if ty.is("fs.appended") { format!("AN_APPENDED, .appended = *(int32_t *)&{place}") } else { format!("A_CHILD, .child = {place}") };
            format!("{{{kind}}}")
        }).collect();
        let takes = if takes.is_empty() { "0, 0".into() } else { format!("(wave_thing[]){{{}}}, {}", takes.join(", "), takes.len()) };
        if !self.machine {
            let run = format!("{}({work}, {most}, {within}, {takes}, {})", self.isolated(sig, true), self.deeper());
            self.line(format!("{declared} = {run};"));
            return (name, Form::Owned);
        }
        let stay = self.callee("wave_stay".into(), "stay", &[]);
        let (called, frame, depth, k) = (self.name("called"), self.c(&sig.params[2].1), self.bodies.last().unwrap().depth, self.place());
        let opened = self.declare(&format!("{frame}_frame *"), &called);
        self.line(format!("{opened} = wave_box_open(t, {work}.code, {work}.room, true);\n{called}->at = 0; {called}->depth = {depth}; {called}->env = {work}.env;"));
        self.line(format!("frame->at = {k};\nwave_stay_in(t, &{stay}, t->x->landing, {most}, {within}, {takes});\nreturn CALLS;\nresume${k}: ;\n{declared} = {{0}};"));
        let code = self.comes_out(&from, sig, &name, &format!("{stay}.work"), &format!("{called}->ret"));
        self.line(format!("if (!{stay}.ended) {{\n{code}wave_isolate_over(&{stay}.work);\nwave_box_close({called});"));
        (name, Form::Owned)
    }

    /// The call of a function outside by work that waits. The answer is copied once the work goes on, and that may be more
    /// than it has room for. So until then the isolate knows where the caller has it.
    pub(super) fn asks(&mut self, sig: &Signature, args: &[String], told: String) -> (String, Form) {
        if self.state.dead {
            return ("0".into(), Form::Value);
        }
        let stay = self.name("stay");
        let declared = self.declare("wave_stay *", &stay);
        self.line(format!("{declared} = wave_asks(t);"));
        let ty = sig.params[0].1.clone();
        let Ty::Fn(f) = &ty else { unreachable!("the checker made it") };
        let inner = Signature { ret: sig.ret.clone(), err: sig.err.clone(), ..Signature::of_type(f) };
        let out = if inner.waits {
            let to = self.through(&args[0], &ty, told);
            self.awaited(to, &inner, &args[1..], Given::Plain(String::new()))
        } else {
            let list: String = args[1..].iter().map(|a| format!(", {a}")).collect();
            let call = format!("{0}.call({0}.env, {1}{list})", args[0], self.deeper());
            self.outcome(&inner, &call)
        };
        let parts: Vec<(&str, Ty)> = [("ok", sig.ret.clone()), ("err", sig.err.clone())].into_iter().filter(|(_, ty)| *ty != Ty::Never && self.needs_drop(ty)).collect();
        if parts.is_empty() || gives_nothing(sig) {
            self.line(format!("wave_answers({stay});"));
        } else {
            let whole = self.out_type(sig);
            let (c, can_fail) = (self.c(&whole), sig.err != Ty::Never);
            let place = |of: &str, part: &str| if can_fail { format!("{of}.{part}") } else { of.to_string() };
            let when = |of: &str, part: &str| if !can_fail { String::new() } else { format!("if ({}{of}.failed) ", if part == "ok" { "!" } else { "" }) };
            let key = format!("answered {whole:?}");
            let ends = known("answered", &key);
            if self.instances.insert(key, ends.clone()).is_none() {
                let drops: String = parts.iter().map(|(part, ty)| format!("{}{}\n", when("(*a)", part), self.drop_of(ty, &place("(*a)", part)))).collect();
                self.item(Part::Methods, &ends, format!("static void {ends}(void *answer) {{\n{c} *a = answer;\n{drops}wave_free(a, 1, sizeof *a);\n}}\n"));
            }
            let held = self.name("held");
            let copies: String = parts.iter().map(|(part, ty)| format!("{}{} = {};\n", when(&out, part), place(&out, part), self.copy_of(ty, &format!("&{}", place(&format!("(*{held})"), part))))).collect();
            self.line(format!("if (t->gone) wave_answers({stay}); else {{\n{c} *{held} = wave_alloc(1, sizeof *{held});\n*{held} = {out};\n{stay}->answer = {held}, {stay}->answered = {ends};\nwave_answers({stay});\n{copies}wave_answer_taken({stay});\n}}"));
        }
        self.cut("t->gone");
        (out, Form::Owned)
    }

    /// The C type of an `await` of an isolate, with what the work is and what it gives. `run_` in front names the function
    /// that does the work, on whichever thread.
    fn away(&mut self, sig: &Signature) -> String {
        let work = &sig.params[2].1;
        let key = format!("away {work:?}");
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let name = known("away", &key);
        self.instances.insert(key, name.clone());
        let (out, work, runs) = (self.out_type(sig), self.c(work), self.isolated(sig, false));
        let (out, ended) = (self.c(&out), Ty::named("isolate.ended"));
        let c = self.c(&ended);
        let (_, no_place) = self.nested(|cx| {
            let before = std::mem::take(&mut cx.state);
            let error = cx.widened("e", &ended, &sig.err);
            cx.line(format!("w->out = ({out}){{.err = {error}, .failed = true}};"));
            cx.state = before;
        });
        self.items.push(Item { part: Part::Frames, name: name.clone(), text: format!("typedef struct {{ wave_away away; {work} work; {out} out; }} {name};\n"), after: Some(vec![]) });
        let call = format!("{runs}(w->work, w->away.most, w->away.within, {})", self.passed("WAVE_ON_THIS(w->away.depth)"));
        let body = format!("{name} *w = (void *)away;\ntask *t = away->call.w.who;\nif (away->no_place) {{\n{c} e = {{.tag = NO_PLACE}};\n{no_place}}} else w->out = {call};\n");
        self.function(&format!("run_{name}"), &format!("static void run_{name}(wave_away *away)"), &body);
        name
    }

    /// A function that sorts a list of `ty`, by its own order or by a function of type `by`.
    fn sorter(&mut self, ty: &Ty, by: Option<&Ty>) -> String {
        let key = format!("sort {ty:?} {by:?}");
        if let Some(name) = self.instances.get(&key) {
            return name.clone();
        }
        let (name, c) = (known("sort", &key), self.c(ty));
        // The runtime passes on one thing, so where there are tasks the one that runs goes with the function.
        let tasks = self.p.tasks;
        let (f, less) = match by {
            None => ("char".to_string(), format!("{}(a, b) < 0", self.glue(Glue::Order, ty))),
            Some(by) => {
                let star = if self.by_pointer(ty, false) { format!("({c} *)") } else { "*".into() };
                let call = if tasks { "f.by.call(f.by.env, f.t, depth" } else { "f.call(f.env, depth" };
                (self.c(by), format!("{call}, {star}a, {star}b)"))
            }
        };
        let (inner, given) = if tasks { (format!("in_{name}"), format!("by_{name}")) } else { (name.clone(), f.clone()) };
        let mut methods = if tasks { format!("typedef struct {{ {f} by; task *t; }} {given};\n") } else { String::new() };
        methods.push_str(&format!("static inline bool less_{name}({given} f, int64_t depth, const {c} *a, const {c} *b) {{ return {less}; }}\nWAVE_SORT({inner}, {c}, {given}, less_{name})\n"));
        if tasks {
            methods.push_str(&format!("static void {name}({c} *v, int64_t n, {f} f, task *t, int64_t depth) {{ {inner}(v, n, ({given}){{f, t}}, depth); }}\n"));
        }
        self.item(Part::Methods, &name, methods);
        self.instances.insert(key.clone(), name.clone());
        let Some((unsigned, place)) = by.is_none().then(|| place_of(ty, "x")).flatten() else { return name };
        let numbers = known("numbers", &format!("numbers {key}"));
        let (takes, gives) = if tasks { ("task *t, ", "t, ") } else { ("", "") };
        let methods = format!(
            "static INLINE inline {unsigned} place_{numbers}({c} x) {{ return {place}; }}\nWAVE_SORT_NUMBERS(long_{numbers}, {c}, {unsigned}, place_{numbers})\n\
             static void {numbers}({c} *v, int64_t n, char f, {takes}int64_t depth) {{ if (!long_{numbers}(v, n)) {name}(v, n, f, {gives}depth); }}\n"
        );
        self.item(Part::Methods, &numbers, methods);
        self.instances.insert(key, numbers.clone());
        numbers
    }
}

/// For what has its place among whole numbers of at most eight bytes, their type without a sign and the place of `x`.
fn place_of(ty: &Ty, x: &str) -> Option<(&'static str, String)> {
    let part = format!("{x}.f_value");
    match ty {
        Ty::Named(n, _) if n == FLOAT => Some(("uint64_t", format!("(uint64_t)wave_total({part}) ^ (uint64_t)INT64_MIN"))),
        Ty::Named(n, of) if n == DOWN => place_of(&of[0], &part).map(|(unsigned, place)| (unsigned, format!("({unsigned})~({place})"))),
        _ => whole_number(ty).map(|(unsigned, flip)| (unsigned, format!("({unsigned}){x} ^ ({unsigned}){flip}"))),
    }
}

/// For a whole number of at most eight bytes, the type without a sign and what turns its order into that type's.
pub(super) fn whole_number(ty: &Ty) -> Option<(&'static str, &'static str)> {
    const ROWS: [(&str, &str, &str); 8] = [
        ("i8", "uint8_t", "INT8_MIN"), ("i16", "uint16_t", "INT16_MIN"), ("i32", "uint32_t", "INT32_MIN"), ("i64", "uint64_t", "INT64_MIN"),
        ("u8", "uint8_t", "0"), ("u16", "uint16_t", "0"), ("u32", "uint32_t", "0"), ("u64", "uint64_t", "0"),
    ];
    ROWS.iter().find(|r| ty.is(r.0)).map(|r| (r.1, r.2))
}
