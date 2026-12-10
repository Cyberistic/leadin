package shor_odin_bench

// Stage 12 Shor speed bench: native Odin period-finding + factor extraction
// pipeline, importing the REAL procs from examples/quantum/shor.odin.
//
// Each case runs q.cf_find_period(y, Q, a, N) then q.shor_extract_factor(a, r, N)
// on the exact QFT peaks (a=7, y=4, Q=16, N=15 -> r=4, f=3),
// (a=2, y=11, Q=64, N=21 -> r=6, f=7), and (a=2, y=171, Q=2048, N=35 -> r=12, f=7)
// and asserts the extracted factor is the exact expected f with f | N.
//
// After the 3 case checks, 100,000 fresh iterations rotate the cases through
// cf_find_period / shor_extract_factor / mod_pow / shor_oracle_basis and the
// exact quantum gates (hadamard_pair, phase_s_gate, pauli_z_gate, cnot_quad),
// asserting per-iteration invariants and a fixed checksum (recomputed
// independently in Python). Exit 1 if anything fails.

import "core:fmt"
import "core:os"

import q "../../examples/quantum"

ShorCase :: struct {
	a:      u64,
	y:      u64,
	q_pow:  u64,
	n:      u64,
	r:      u64,
	factor: u64,
}

EXPECTED_CHECKSUM :: u64(8271856)
ITERATIONS :: 100000

main :: proc() {
	cases := [3]ShorCase{
		{a = 7, y = 4, q_pow = 16, n = 15, r = 4, factor = 3},
		{a = 2, y = 11, q_pow = 64, n = 21, r = 6, factor = 7},
		{a = 2, y = 171, q_pow = 2048, n = 35, r = 12, factor = 7},
	}

	failures: int = 0
	factors_found: [3]u64

	for c, idx in cases {
		r, ok_cf := q.cf_find_period(c.y, c.q_pow, c.a, c.n)
		if !ok_cf || r != c.r {
			fmt.eprintf("SHOR_ODIN_BENCH FAIL cf a=%d y=%d Q=%d N=%d got r=%d ok=%v want r=%d\n", c.a, c.y, c.q_pow, c.n, r, ok_cf, c.r)
			failures += 1
			continue
		}
		f, ok_ex := q.shor_extract_factor(c.a, r, c.n)
		if !ok_ex || f != c.factor || f <= 1 || f >= c.n || c.n % f != 0 {
			fmt.eprintf("SHOR_ODIN_BENCH FAIL extract a=%d r=%d N=%d got f=%d ok=%v want f=%d dividing N\n", c.a, r, c.n, f, ok_ex, c.factor)
			failures += 1
			continue
		}
		factors_found[idx] = f
	}

	if failures != 0 {
		fmt.eprintf("SHOR_ODIN_BENCH FAIL initial failures=%d\n", failures)
		os.exit(1)
	}

	checksum: u64 = 0
	for i in 0 ..< ITERATIONS {
		iu := u64(i)
		c := cases[i % 3]

		r, ok_cf := q.cf_find_period(c.y, c.q_pow, c.a, c.n)
		if !ok_cf || r != c.r {
			failures += 1
		}
		f, ok_ex := q.shor_extract_factor(c.a, r, c.n)
		if !ok_ex || f != c.factor || f <= 1 || f >= c.n || c.n % f != 0 {
			failures += 1
		}
		checksum += r
		checksum += f
		checksum += q.mod_pow(c.a, iu, c.n)

		x := iu % c.q_pow
		ox, oy := q.shor_oracle_basis(x, 0, c.a, c.n)
		_, oy2 := q.shor_oracle_basis(ox, oy, c.a, c.n)
		if ox != x || oy != q.mod_pow(c.a, x, c.n) || oy2 != 0 {
			failures += 1
		}
		checksum += oy

		re := i64(i % 5) - 2
		im := i64(i % 7) - 3
		bre := i64(i % 3) - 1
		bim := i64(i % 11) - 5
		pair := q.QubitPair{
			a = q.ZComplex{re = re, im = im},
			b = q.ZComplex{re = bre, im = bim},
		}

		h := q.hadamard_pair(pair)
		hh := q.hadamard_pair(h)
		if hh.a.re != 2 * re || hh.a.im != 2 * im || hh.b.re != 2 * bre || hh.b.im != 2 * bim {
			failures += 1
		}
		checksum += u64(h.a.re + 10)
		checksum += u64(h.a.im + 10)

		s := pair
		for _ in 0 ..< 4 {
			s = q.phase_s_gate(s)
		}
		if s != pair {
			failures += 1
		}
		checksum += u64(s.b.im + 10)

		z1 := q.pauli_z_gate(pair)
		z2 := q.pauli_z_gate(z1)
		if z2 != pair {
			failures += 1
		}
		checksum += u64(z1.b.re + 10)

		quad := q.QubitQuad{
			c00 = q.ZComplex{re = re, im = im},
			c01 = q.ZComplex{re = bre, im = bim},
			c10 = q.ZComplex{re = im, im = bre},
			c11 = q.ZComplex{re = bim, im = re},
		}
		cq := q.cnot_quad(quad)
		cc := q.cnot_quad(cq)
		if cc != quad || cq.c10 != quad.c11 || cq.c11 != quad.c10 {
			failures += 1
		}
		checksum += u64(cq.c10.re + 10)
	}

	if failures != 0 {
		fmt.eprintf("SHOR_ODIN_BENCH FAIL loop failures=%d checksum=%d\n", failures, checksum)
		os.exit(1)
	}
	if checksum != EXPECTED_CHECKSUM {
		fmt.eprintf("SHOR_ODIN_BENCH FAIL checksum=%d want=%d\n", checksum, EXPECTED_CHECKSUM)
		os.exit(1)
	}

	fmt.printf(
		"SHOR_ODIN_BENCH OK factors=%d|%d,%d|%d,%d|%d iterations=%d checksum=%d\n",
		factors_found[0], cases[0].n,
		factors_found[1], cases[1].n,
		factors_found[2], cases[2].n,
		ITERATIONS, checksum,
	)
}
