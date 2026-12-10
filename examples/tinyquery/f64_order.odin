package f64_order

f64_is_nan :: proc(bits: u64) -> bool {
	return ((bits >> 52) & 0x7FF) == 0x7FF && (bits & 0x000FFFFFFFFFFFFF) != 0
}

f64_is_zero :: proc(bits: u64) -> bool {
	return (bits & 0x7FFFFFFFFFFFFFFF) == 0
}

f64_neg :: proc(bits: u64) -> u64 {
	return bits ~ 0x8000000000000000
}

f64_ieee_eq :: proc(a, b: u64) -> bool {
	if ((a >> 52) & 0x7FF) == 0x7FF && (a & 0x000FFFFFFFFFFFFF) != 0 { return false }
	if ((b >> 52) & 0x7FF) == 0x7FF && (b & 0x000FFFFFFFFFFFFF) != 0 { return false }
	if (a & 0x7FFFFFFFFFFFFFFF) == 0 && (b & 0x7FFFFFFFFFFFFFFF) == 0 { return true }
	return a == b
}
