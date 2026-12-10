package quantum

// Shor's Algorithm (1994) — Classical Reduction + Exact Quantum Gate Primitives in Odin.
// Zero floating-point approximation: quantum amplitudes use exact Gaussian integers
// (re + im * i, scaled by powers of 1/sqrt(2)), and modular exponentiation uses a
// fixed 64-round square-and-multiply fold (zero fuel).

ZComplex :: struct {
	re: i64,
	im: i64,
}

QubitPair :: struct {
	a: ZComplex,
	b: ZComplex,
}

QubitQuad :: struct {
	c00: ZComplex,
	c01: ZComplex,
	c10: ZComplex,
	c11: ZComplex,
}

// Euclidean GCD (bounded by `for b != 0`).
gcd_u64 :: proc(a_in, b_in: u64) -> u64 {
	a := a_in
	b := b_in
	for b != 0 {
		t := a % b
		a = b
		b = t
	}
	return a
}

// Total 64-step binary modular exponentiation: base^exp mod m (zero fuel!).
// Caller guarantees 0 < m < 2^32 so intermediate products never overflow u64.
mod_pow :: proc(base_in, exp_in, m: u64) -> u64 {
	if m <= 1 { return 0 }
	res := u64(1)
	b := base_in % m
	e := exp_in
	for _ in 0 ..< 64 {
		if (e & 1) == 1 {
			res = (res * b) % m
		}
		b = (b * b) % m
		e = e >> 1
	}
	return res
}

// Shor's factor extraction from an even period r with a^r == 1 (mod n).
// Returns (factor, true) iff 1 < factor < n and factor | n.
shor_extract_factor :: proc(a, r, n: u64) -> (u64, bool) {
	if n <= 1 || r == 0 || (r & 1) == 1 { return 0, false }
	x := mod_pow(a, r >> 1, n)
	if x == 1 || x == n - 1 { return 0, false }
	f1 := gcd_u64(x - 1, n)
	if f1 > 1 && f1 < n { return f1, true }
	f2 := gcd_u64(x + 1, n)
	if f2 > 1 && f2 < n { return f2, true }
	return 0, false
}

// Shor's continued-fraction convergent period recovery from QFT measurement y / q_pow.
// Walks convergents p_k / q_k of y / q_pow while q_k < n, returning the first valid
// period candidate r = q_k with 0 < r < n and a^r == 1 (mod n).
cf_find_period :: proc(y, q_pow, a, n: u64) -> (u64, bool) {
	if n <= 1 || q_pow == 0 || y == 0 { return 0, false }
	num := y
	den := q_pow
	q_prev := u64(1)
	q_cur := u64(0)
	for den != 0 {
		quot := num / den
		rem := num % den
		q_next := quot * q_cur + q_prev
		if q_next >= n { break }
		if q_next > 0 && mod_pow(a, q_next, n) == 1 {
			return q_next, true
		}
		q_prev = q_cur
		q_cur = q_next
		num = den
		den = rem
	}
	return 0, false
}

// Scaled Hadamard gate: H_scaled |a, b> = |a + b, a - b>  (exact H = (1/sqrt(2)) * H_scaled).
hadamard_pair :: proc(p: QubitPair) -> QubitPair {
	return QubitPair{
		a = ZComplex{re = p.a.re + p.b.re, im = p.a.im + p.b.im},
		b = ZComplex{re = p.a.re - p.b.re, im = p.a.im - p.b.im},
	}
}

// Exact Phase S gate on |1> amplitude: S(re + im*i) = -im + re*i = i * (re + im*i).
phase_s_gate :: proc(p: QubitPair) -> QubitPair {
	return QubitPair{
		a = p.a,
		b = ZComplex{re = -p.b.im, im = p.b.re},
	}
}

// Exact Pauli-Z gate: Z|0> = |0>, Z|1> = -|1>.
pauli_z_gate :: proc(p: QubitPair) -> QubitPair {
	return QubitPair{
		a = p.a,
		b = ZComplex{re = -p.b.re, im = -p.b.im},
	}
}

// Exact 2-qubit CNOT gate: swaps |10> and |11> amplitudes.
cnot_quad :: proc(q: QubitQuad) -> QubitQuad {
	return QubitQuad{
		c00 = q.c00,
		c01 = q.c01,
		c10 = q.c11,
		c11 = q.c10,
	}
}

// Reversible modular-exponentiation oracle basis action:
//   U_f |x, y> = |x, y ~ (a^x mod n)>
shor_oracle_basis :: proc(x, y, a, n: u64) -> (u64, u64) {
	return x, y ~ mod_pow(a, x, n)
}
