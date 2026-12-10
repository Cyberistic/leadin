package main

// Stage 9 differential runner (native Odin side).
//
// Imports the REAL TinyQuery Odin packages via the `tq` collection:
//   ev  = tinyquery/runtime/eval   (tri_and/tri_or/tri_not/ascii_fold)
//   uop = tinyquery/uop            (sat_add/sat_mul)
//   tb  = tinyquery/tinybound      (hash_i64_key, shard_mask_*,
//                                   like_static_prefix, next_utf8_prefix)
//   pq  = tinyquery/runtime/parquet (uvarint, copy_literal, copy_run)
//   f64ord = examples/tinyquery/f64_order (copied into a temp collection
//                                   dir by run_diff_tests.sh, because that
//                                   directory holds three different packages)
//
// Two captured procs are @(private) in their source packages and therefore
// not callable here:
//   - splitmix64 (tinybound/profile.odin): reached through the public
//     hash_i64_key, since hash_i64_key(v) == splitmix64(u64(v)) and the
//     u64->i64 cast wraps, so hash_i64_key(i64(x)) == splitmix64(x).
//   - read_uvarint_at / read_zigzag_at (parquet/encodings.odin): the
//     wrappers below reproduce their bodies verbatim on top of the public
//     pq.uvarint.
//
// Generates exactly the same deterministic case stream as
// LeadinDiffMain.lean (same seeds, same LCG, same order) and prints
// canonical `CASE <name> <output>` lines to stdout.

import "core:fmt"
import ev "tq:runtime/eval"
import uop "tq:uop"
import tb "tq:tinybound"
import pq "tq:runtime/parquet"
import f64ord "f64tp:f64_order"

// --- shared helpers (mirrored in LeadinDiffMain.lean) -----------------------

bool01 :: proc(b: bool) -> int {
	return b ? 1 : 0
}

print_hex :: proc(bytes: []u8) {
	if len(bytes) == 0 {
		fmt.print("-")
		return
	}
	for b in bytes {
		fmt.printf("%02x", b)
	}
}

// LCG: state = state * 6364136223846793005 + 1442695040888963407 (mod 2^64).
// The new state is also the drawn value.
lcg_next :: proc(s: ^u64) -> u64 {
	s^ = s^ * 6364136223846793005 + 1442695040888963407
	return s^
}

// splitmix64 via its public wrapper (see header note).
diff_splitmix64 :: proc(x: u64) -> u64 {
	return tb.hash_i64_key(i64(x))
}

// read_uvarint_at / read_zigzag_at bodies, verbatim from
// tinyquery/runtime/parquet/encodings.odin (both @(private) there),
// retargeted at the public pq.uvarint.
diff_read_uvarint_at :: proc(data: []u8, pos: ^int) -> (u64, bool) {
	v, n := pq.uvarint(data[pos^:])
	if n == 0 { return 0, false }
	pos^ += n
	return v, true
}

diff_read_zigzag_at :: proc(data: []u8, pos: ^int) -> (i64, bool) {
	u, ok := diff_read_uvarint_at(data, pos)
	return ok ? (i64(u >> 1) ~ -i64(u & 1)) : 0, ok
}

// --- generators --------------------------------------------------------------

gen_u64s :: proc(seed: u64, count: int) -> []u64 {
	out := make([]u64, count)
	s := seed
	for i in 0 ..< count {
		out[i] = lcg_next(&s)
	}
	return out
}

gen_like_patterns :: proc(curated: [][]u8) -> [][]u8 {
	alpha := []u8{97, 98, 99, 37, 95, 92, 255, 195, 169, 0, 122, 65}
	out := make([dynamic][]u8, 0, 64)
	for p in curated {
		append(&out, p)
	}
	s := u64(0x589965CC75374CC3)
	for _ in 0 ..< 12 {
		ln := int(lcg_next(&s) % 12) + 1
		pat := make([]u8, ln)
		for i in 0 ..< ln {
			pat[i] = alpha[int(lcg_next(&s) % 12)]
		}
		append(&out, pat)
	}
	return out[:]
}

gen_varint_seqs :: proc(curated: [][]u8) -> [][]u8 {
	out := make([dynamic][]u8, 0, 64)
	for p in curated {
		append(&out, p)
	}
	s := u64(0x27D4EB2F165667C5)
	for _ in 0 ..< 26 {
		ln := int(lcg_next(&s) % 11)
		seq := make([]u8, ln)
		for i in 0 ..< ln {
			seq[i] = u8(lcg_next(&s) % 256)
		}
		append(&out, seq)
	}
	return out[:]
}

main :: proc() {
	// 1. tri_and / tri_or / tri_not (exhaustive) + ascii_fold (all 256).
	{
		tris := []ev.Tri{.FALSE, .UNKNOWN, .TRUE}
		for l in tris {
			for r in tris {
				fmt.printf("CASE tri_and %d%d=%d\n", int(l), int(r), int(ev.tri_and(l, r)))
			}
		}
		for l in tris {
			for r in tris {
				fmt.printf("CASE tri_or %d%d=%d\n", int(l), int(r), int(ev.tri_or(l, r)))
			}
		}
		for t in tris {
			fmt.printf("CASE tri_not %d=%d\n", int(t), int(ev.tri_not(t)))
		}
		for c in 0 ..< 256 {
			fmt.printf("CASE ascii_fold %d=%d\n", c, int(ev.ascii_fold(u8(c))))
		}
	}

	// 2. sat_add / sat_mul: curated edge pairs (15 x 5) + 50 LCG pairs.
	{
		edges := []i64{
			0, 1, -1, 2, -2,
			max(i64), min(i64), max(i64) - 1, min(i64) + 1,
			3037000499, -3037000499, 4294967296, -4294967296,
			4611686018427387904, -4611686018427387904,
		}
		edges2 := []i64{0, 1, -1, max(i64), min(i64)}
		for a in edges {
			for b in edges2 {
				fmt.printf("CASE sat_add %d,%d=%d\n", a, b, uop.sat_add(a, b))
				fmt.printf("CASE sat_mul %d,%d=%d\n", a, b, uop.sat_mul(a, b))
			}
		}
		s := u64(0x5A17B0B5C001D00D)
		for _ in 0 ..< 50 {
			a := i64(lcg_next(&s))
			b := i64(lcg_next(&s))
			fmt.printf("CASE sat_add %d,%d=%d\n", a, b, uop.sat_add(a, b))
			fmt.printf("CASE sat_mul %d,%d=%d\n", a, b, uop.sat_mul(a, b))
		}
	}

	// 3. splitmix64 / hash_i64_key: 10 edge inputs + 50 LCG inputs each.
	{
		edges := []u64{
			0, 1, 2, 0xFFFFFFFFFFFFFFFF, 0x8000000000000000,
			0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9, 12345,
			0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF,
		}
		inputs := make([dynamic]u64, 0, 64)
		for x in edges {
			append(&inputs, x)
		}
		s := u64(0xA0761D6478BD642F)
		for _ in 0 ..< 50 {
			append(&inputs, lcg_next(&s))
		}
		for x in inputs {
			fmt.printf("CASE splitmix64 %d=%d\n", x, diff_splitmix64(x))
		}

		hedges := []i64{
			0, 1, -1, max(i64), min(i64), 2, -2,
			3037000499, -3037000499, 4611686018427387904,
		}
		hinputs := make([dynamic]i64, 0, 64)
		for v in hedges {
			append(&hinputs, v)
		}
		s2 := u64(0xE7037ED1A0B428DB)
		for _ in 0 ..< 50 {
			append(&hinputs, i64(lcg_next(&s2)))
		}
		for v in hinputs {
			fmt.printf("CASE hash_i64_key %d=%d\n", v, tb.hash_i64_key(v))
		}
	}

	// 4. shard_mask_set / shard_mask_rank: 30 multi-bit sequences.
	{
		s := u64(0x8EB44A958F4C6D4B)
		for seq in 0 ..< 30 {
			bits: [8]int
			for j in 0 ..< 8 {
				bits[j] = int(lcg_next(&s) % 256)
			}
			if seq == 0 {
				bits = {0, 63, 64, 127, 128, 191, 255, 255}
			}
			mask: [4]u64
			for b in bits {
				tb.shard_mask_set(&mask, b)
			}
			fmt.printf("CASE shard_mask_set ")
			for b, j in bits {
				if j > 0 { fmt.print(".") }
				fmt.printf("%d", b)
			}
			fmt.printf("=%d.%d.%d.%d\n", mask[0], mask[1], mask[2], mask[3])
			probe := int(lcg_next(&s) % 256)
			if seq == 0 { probe = 200 }
			fmt.printf(
				"CASE shard_mask_rank %d.%d.%d.%d-%d=%d\n",
				mask[0], mask[1], mask[2], mask[3], probe,
				tb.shard_mask_rank(mask, probe),
			)
		}
	}

	// 5. like_static_prefix / next_utf8_prefix: 18 curated + 12 LCG patterns.
	{
		curated := [][]u8{
			{},
			{37},
			{95},
			{92},
			{97, 98, 99},
			{97, 98, 99, 37, 100, 101, 102},
			{97, 98, 99, 95, 100, 101, 102},
			{97, 98, 92, 37, 99},
			{92, 37},
			{37, 97, 98, 99},
			{97, 37, 98, 95, 99, 92, 100},
			{97, 255, 98},
			{195, 169, 37},
			{97, 0, 98},
			{255, 255, 255, 255},
			{97, 98, 255},
			{97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 37, 120, 121, 122},
			{65, 98, 67},
		}
		patterns := gen_like_patterns(curated)
		for pat in patterns {
			pfx, exact := tb.like_static_prefix(string(pat))
			fmt.printf("CASE like_static_prefix ")
			print_hex(pat)
			fmt.printf("=")
			print_hex(transmute([]u8)pfx)
			fmt.printf(",%d\n", bool01(exact))
		}
		for pat, idx in patterns {
			ln := len(pat)
			bl := idx % 3 == 0 ? ln + 1 : idx % 3 == 1 ? ln : ln - 1
			if bl < 0 { bl = 0 }
			buf := make([]u8, bl)
			nxt, ok := tb.next_utf8_prefix(string(pat), buf)
			fmt.printf("CASE next_utf8_prefix ")
			print_hex(pat)
			fmt.printf(",%d=", bl)
			print_hex(transmute([]u8)nxt)
			fmt.printf(",%d\n", bool01(ok))
			delete(buf)
		}
	}

	// 6. uvarint: 14 curated + 26 LCG sequences; plus the read_* wrappers.
	{
		curated := [][]u8{
			{},
			{0},
			{1},
			{127},
			{128, 1},
			{255, 1},
			{255, 255, 3},
			{255, 255, 255, 255, 255, 255, 255, 255, 255, 1},
			{255, 255, 255, 255, 255, 255, 255, 255, 255, 127},
			{255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255},
			{128},
			{128, 128, 128},
			{160, 141, 157, 200, 6},
			{0, 65, 66},
		}
		seqs := gen_varint_seqs(curated)
		for seq in seqs {
			v, n := pq.uvarint(seq)
			fmt.printf("CASE uvarint ")
			print_hex(seq)
			fmt.printf("=%d,%d\n", v, n)
		}
		for seq, idx in seqs {
			pos0 := len(seq) == 0 ? 0 : idx % (len(seq) + 1)
			pos := pos0
			v, ok := diff_read_uvarint_at(seq, &pos)
			fmt.printf("CASE read_uvarint_at ")
			print_hex(seq)
			fmt.printf("@%d=%d,%d,%d\n", pos0, v, bool01(ok), pos)
			pos2 := pos0
			zv, zok := diff_read_zigzag_at(seq, &pos2)
			fmt.printf("CASE read_zigzag_at ")
			print_hex(seq)
			fmt.printf("@%d=%d,%d,%d\n", pos0, zv, bool01(zok), pos2)
		}
	}

	// 7a. snappy.copy_run: self-aliasing LZ77 runs over a 256-byte buffer.
	{
		offs := []int{1, 2, 3, 4, 8, 16, 17, 32}
		ns := []int{0, 1, 3, 7, 8, 9, 16, 17, 32, 40}
		for idx in 0 ..< 30 {
			off := offs[idx % 8]
			n := ns[idx % 10]
			buf: [256]u8
			for i in 0 ..< 256 {
				buf[i] = u8((i * 37 + 11) % 256)
			}
			pq.copy_run(rawptr(&buf[0]), 128, off, n, 256)
			fmt.printf("CASE copy_run %d,%d=", off, n)
			print_hex(buf[:])
			fmt.print("\n")
		}
	}

	// 7b. snappy.copy_literal: disjoint src/dst buffers.
	{
		ns := []int{0, 1, 3, 7, 8, 9, 16, 17, 32, 40}
		for idx in 0 ..< 30 {
			n := ns[idx % 10]
			si := (idx * 7) % 64
			di := 64 + (idx * 11) % 64
			wide := idx % 2 == 0
			dst: [256]u8
			srcb: [256]u8
			for i in 0 ..< 256 {
				dst[i] = u8((i * 29 + 3) % 256)
				srcb[i] = u8((i * 53 + 7) % 256)
			}
			pq.copy_literal(rawptr(&dst[0]), rawptr(&srcb[0]), di, si, n, wide)
			fmt.printf("CASE copy_literal %d,%d,%d,%d=", di, si, n, bool01(wide))
			print_hex(dst[:])
			fmt.print("\n")
		}
	}

	// 8. IEEE-754 bit-pattern procs: 20 curated patterns + 20 LCG draws.
	{
		pats := []u64{
			0x0000000000000000, 0x8000000000000000,
			0x7FF0000000000000, 0xFFF0000000000000,
			0x7FF8000000000000, 0x7FF4000000000000,
			0x7FF0000000000001, 0xFFF8000000000001,
			0x0000000000000001, 0x000FFFFFFFFFFFFF,
			0x0010000000000000, 0x8010000000000000,
			0x3FF0000000000000, 0xBFF0000000000000,
			0x4000000000000000, 0x7FEFFFFFFFFFFFFF,
			0xFFEFFFFFFFFFFFFF, 0x3FF0000000000001,
			0x4059000000000000, 0xC059000000000000,
		}
		inputs := make([dynamic]u64, 0, 40)
		for p in pats {
			append(&inputs, p)
		}
		s := u64(0x9FB21C651E98DF25)
		for _ in 0 ..< 20 {
			append(&inputs, lcg_next(&s))
		}
		for x in inputs {
			fmt.printf("CASE f64_is_nan %d=%d\n", x, bool01(f64ord.f64_is_nan(x)))
		}
		for x in inputs {
			fmt.printf("CASE f64_is_zero %d=%d\n", x, bool01(f64ord.f64_is_zero(x)))
		}
		for x in inputs {
			fmt.printf("CASE f64_neg %d=%d\n", x, f64ord.f64_neg(x))
		}
		for i in 0 ..< 20 {
			a := pats[i]
			b := (i == 4 || i == 7) ? a : pats[(3 * i + 1) % 20]
			fmt.printf("CASE f64_ieee_eq %d,%d=%d\n", a, b, bool01(f64ord.f64_ieee_eq(a, b)))
		}
		s2 := u64(0xD1B54A32D192ED03)
		for _ in 0 ..< 20 {
			a := lcg_next(&s2)
			b := lcg_next(&s2)
			fmt.printf("CASE f64_ieee_eq %d,%d=%d\n", a, b, bool01(f64ord.f64_ieee_eq(a, b)))
		}
	}
}
