package es

// Spec-faithful ECMAScript (ECMA-262) numeric conversion, equality, bitwise,
// shift, and UTF-16 surrogate decoding kernel.
//
// ECMAScript Number values are represented directly as their IEEE-754 binary64
// bit patterns (u64) so every abstract operation is bit-exact and formally
// verifiable against LeadinTrusted.IEEE754 with zero opaque float assumptions.

// IEEE-754 binary64 NaN classification.
es_is_nan :: proc(bits: u64) -> bool {
	return ((bits >> 52) & 0x7FF) == 0x7FF && (bits & 0x000FFFFFFFFFFFFF) != 0
}

// IEEE-754 binary64 signed-zero classification (+0.0 or -0.0).
es_is_zero :: proc(bits: u64) -> bool {
	return (bits & 0x7FFFFFFFFFFFFFFF) == 0
}

// ECMA-262 §6.1.6.1.13 Number::equal (used by === on Numbers).
// NaN != anything; +0 === -0; otherwise bit-exact equality.
es_number_equal :: proc(a, b: u64) -> bool {
	if es_is_nan(a) || es_is_nan(b) {
		return false
	}
	if es_is_zero(a) && es_is_zero(b) {
		return true
	}
	return a == b
}

// ECMA-262 §7.2.10 SameValue on Numbers (used by Object.is).
// All NaNs are equal to each other; +0 is distinct from -0.
es_same_value :: proc(a, b: u64) -> bool {
	a_nan := es_is_nan(a)
	b_nan := es_is_nan(b)
	if a_nan && b_nan {
		return true
	}
	if a_nan || b_nan {
		return false
	}
	return a == b
}

// ECMA-262 §7.2.11 SameValueZero on Numbers (used by Array.prototype.includes, Map, Set).
// All NaNs are equal to each other; +0 and -0 are equal.
es_same_value_zero :: proc(a, b: u64) -> bool {
	a_nan := es_is_nan(a)
	b_nan := es_is_nan(b)
	if a_nan && b_nan {
		return true
	}
	if a_nan || b_nan {
		return false
	}
	if es_is_zero(a) && es_is_zero(b) {
		return true
	}
	return a == b
}

// ECMA-262 §7.1.7 ToUint32 on IEEE-754 binary64 bit patterns.
// Truncates toward zero and reduces modulo 2^32 into [0, 2^32 - 1].
// NaN, +0, -0, +Infinity, -Infinity, and finite multiples of 2^32 (exp >= 1107) map to 0.
es_to_uint32 :: proc(bits: u64) -> u32 {
	exp := (bits >> 52) & 0x7FF
	if exp < 1023 || exp >= 1107 {
		return 0
	}
	mant := 0x0010000000000000 | (bits & 0x000FFFFFFFFFFFFF)
	mag: u32 = 0
	if exp <= 1075 {
		shift := 1075 - exp
		mag = u32(mant >> shift)
	} else {
		shift := exp - 1075
		mag = u32(mant) << u32(shift)
	}
	if ((bits >> 63) & 1) != 0 {
		return 0 - mag
	}
	return mag
}

// ECMA-262 §7.1.6 ToInt32 on IEEE-754 binary64 bit patterns.
es_to_int32 :: proc(bits: u64) -> i32 {
	return i32(i64(es_to_uint32(bits)))
}

// ECMA-262 §7.1.9 ToUint16 on IEEE-754 binary64 bit patterns.
es_to_uint16 :: proc(bits: u64) -> u16 {
	return u16(es_to_uint32(bits))
}

// ECMA-262 §7.1.8 ToInt16 on IEEE-754 binary64 bit patterns.
// Returns the signed integer in [-32768, 32767] widened to i32.
es_to_int16 :: proc(bits: u64) -> i32 {
	v := i32(i64(es_to_uint16(bits)))
	if v >= 32768 {
		return v - 65536
	}
	return v
}

// ECMA-262 §7.1.11 ToUint8 on IEEE-754 binary64 bit patterns.
es_to_uint8 :: proc(bits: u64) -> u8 {
	return u8(es_to_uint32(bits))
}

// ECMA-262 §7.1.10 ToInt8 on IEEE-754 binary64 bit patterns.
es_to_int8 :: proc(bits: u64) -> i8 {
	return i8(es_to_uint8(bits))
}

// ECMA-262 §7.1.12 ToUint8Clamp on IEEE-754 binary64 bit patterns.
// Clamps to [0, 255] (NaN -> 0, +Inf -> 255, <= 0 -> 0) with IEEE-754 round-half-to-even.
es_to_uint8_clamp :: proc(bits: u64) -> u8 {
	exp := (bits >> 52) & 0x7FF
	frac := bits & 0x000FFFFFFFFFFFFF
	if exp == 0x7FF && frac != 0 {
		return 0
	}
	if ((bits >> 63) & 1) != 0 {
		return 0
	}
	if bits >= 0x406FE00000000000 {
		return 255
	}
	if bits <= 0x3FE0000000000000 {
		return 0
	}
	if exp == 1022 {
		return 1
	}
	mant := 0x0010000000000000 | frac
	shift := 1075 - exp
	half_shift := shift - 1
	f := mant >> shift
	half_bit := (mant >> half_shift) & 1
	if half_bit == 0 {
		return u8(f)
	}
	low_mask := (u64(1) << half_shift) - 1
	low_bits := mant & low_mask
	if low_bits != 0 || (f & 1) != 0 {
		return u8(f + 1)
	}
	return u8(f)
}

// ECMA-262 §6.1.6.1.17 Number::leftShift (x << y).
es_left_shift :: proc(a, b: u64) -> i32 {
	lnum := es_to_uint32(a)
	shift_count := es_to_uint32(b) & 0x1F
	return i32(i64(lnum << shift_count))
}

// ECMA-262 §6.1.6.1.18 Number::signedRightShift (x >> y).
es_signed_right_shift :: proc(a, b: u64) -> i32 {
	lnum := es_to_uint32(a)
	shift_count := es_to_uint32(b) & 0x1F
	if (lnum & 0x80000000) != 0 {
		return i32(i64(((lnum ~ 0xFFFFFFFF) >> shift_count) ~ 0xFFFFFFFF))
	}
	return i32(i64(lnum >> shift_count))
}

// ECMA-262 §6.1.6.1.19 Number::unsignedRightShift (x >>> y).
es_unsigned_right_shift :: proc(a, b: u64) -> u32 {
	lnum := es_to_uint32(a)
	shift_count := es_to_uint32(b) & 0x1F
	return lnum >> shift_count
}

// ECMA-262 §6.1.6.1.20 Number::bitwiseAND (x & y).
es_bitwise_and :: proc(a, b: u64) -> i32 {
	return i32(i64(es_to_uint32(a) & es_to_uint32(b)))
}

// ECMA-262 §6.1.6.1.21 Number::bitwiseOR (x | y).
es_bitwise_or :: proc(a, b: u64) -> i32 {
	return i32(i64(es_to_uint32(a) | es_to_uint32(b)))
}

// ECMA-262 §6.1.6.1.22 Number::bitwiseXOR (x ^ y).
es_bitwise_xor :: proc(a, b: u64) -> i32 {
	return i32(i64(es_to_uint32(a) ~ es_to_uint32(b)))
}

// ECMA-262 §6.1.6.1.2 Number::bitwiseNOT (~x).
es_bitwise_not :: proc(a: u64) -> i32 {
	return i32(i64(es_to_uint32(a) ~ 0xFFFFFFFF))
}

// ECMA-262 §11.1.4 Lead surrogate test: 0xD800 <= cu <= 0xDBFF.
is_lead_surrogate :: proc(cu: u16) -> bool {
	return cu >= 0xD800 && cu <= 0xDBFF
}

// ECMA-262 §11.1.4 Trail surrogate test: 0xDC00 <= cu <= 0xDFFF.
is_trail_surrogate :: proc(cu: u16) -> bool {
	return cu >= 0xDC00 && cu <= 0xDFFF
}

// ECMA-262 §11.1.4 UTF16SurrogatePairToCodePoint(lead, trail).
utf16_surrogate_to_code_point :: proc(lead, trail: u16) -> u32 {
	return ((u32(lead) - 0xD800) << 10) + (u32(trail) - 0xDC00) + 0x10000
}

// ECMA-262 §11.1.4 CodePointAt / §22.1.3.3 String.prototype.codePointAt.
// Returns (code_point, true) when 0 <= pos < len(units), or (0, false) out of range.
utf16_code_point_at :: proc(units: []u16, pos: i64) -> (u32, bool) {
	n := i64(len(units))
	if pos < 0 || pos >= n {
		return 0, false
	}
	first := units[pos]
	if !is_lead_surrogate(first) || pos + 1 >= n {
		return u32(first), true
	}
	second := units[pos + 1]
	if !is_trail_surrogate(second) {
		return u32(first), true
	}
	return utf16_surrogate_to_code_point(first, second), true
}
