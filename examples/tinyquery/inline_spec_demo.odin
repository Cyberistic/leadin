package inline_spec_demo

// @leadin:ensures ∃ r, clamp_nonneg x = .ok r ∧ 0 ≤ r.toInt
clamp_nonneg :: proc(x: i64) -> i64 {
	if x < 0 { return 0 }
	return x
}

// @leadin:ensures ∃ r, sat_inc_u8 x = .ok r ∧ x.toNat ≤ r.toNat
sat_inc_u8 :: proc(x: u8) -> u8 {
	if x == 255 { return 255 }
	return x + 1
}

// @leadin:ensures (do let z ← xor_mask x k; xor_mask z k) = .ok x
xor_mask :: proc(x, k: u64) -> u64 {
	return x ~ k
}
