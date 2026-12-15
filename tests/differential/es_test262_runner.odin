package main

// Differential test262 harness for examples/es/es_core.odin.
// Grounded against official tc39/test262 commit e4a5a93b463b02653ce963c58c9fabbfaec528d3:
//   - harness/byteConversionValues.js (56 values x 7 integer conversions = 392 checks)
//   - test/built-ins/TypedArrayConstructors/internals/Set/conversion-operation.js
//   - test/built-ins/DataView/prototype/set{Int8,Int16,Int32,Uint32}/set-values-return-undefined.js
//   - test/built-ins/Object/is/{same-value-x-y-number,not-same-value-x-y-number}.js
//   - test/built-ins/Array/prototype/includes/samevaluezero.js
//   - test/language/expressions/strict-equals/{S11.9.4_A4.1_T1,S11.9.4_A4.2,S11.9.4_A4.3}.js
//   - test/language/expressions/left-shift/{S9.5_A2.1_T1,S9.5_A2.2_T1,S9.5_A2.3_T1,S11.7.1_A4_T1}.js
//   - test/language/expressions/unsigned-right-shift/{S9.6_A1,S9.6_A2.1,S9.6_A2.2}.js
//   - test/language/expressions/{right-shift,bitwise-and,bitwise-or,bitwise-xor,bitwise-not}/*
//   - test/built-ins/String/prototype/codePointAt/{return-utf16-decode,return-first-code-unit,return-single-code-unit,returns-undefined-*}.js

import "core:fmt"
import "core:math"
import "core:os"
import es "../../examples/es"

fbits :: proc(x: f64) -> u64 {
	return transmute(u64)x
}

passed := 0
failed := 0

check_eq :: proc(name: string, got, want: $T) {
	if got == want {
		passed += 1
		fmt.printfln("CASE %s %v", name, got)
	} else {
		failed += 1
		fmt.eprintfln("FAIL %s: got=%v want=%v", name, got, want)
	}
}

main :: proc() {
	pos_zero := u64(0x0000000000000000)
	neg_zero := u64(0x8000000000000000)
	pos_inf  := u64(0x7FF0000000000000)
	neg_inf  := u64(0xFFF0000000000000)
	qnan     := u64(0x7FF8000000000000)
	qnan_neg := u64(0xFFF8000000000001)
	snan     := u64(0x7FF0000000000001)

	// -------------------------------------------------------------------------
	// 1. Official tc39/test262 harness/byteConversionValues.js (56 values x 7 ops = 392 checks)
	//    Covers Int8, Uint8, Uint8Clamped, Int16, Uint16, Int32, Uint32.
	// -------------------------------------------------------------------------
	bcv_vals := [56]u64{
		fbits(127),
		fbits(128),
		fbits(32767),
		fbits(32768),
		fbits(2147483647),
		fbits(2147483648),
		fbits(255),
		fbits(256),
		fbits(65535),
		fbits(65536),
		fbits(4294967295),
		fbits(4294967296),
		fbits(9007199254740991),
		fbits(9007199254740992),
		fbits(1.1),
		fbits(0.1),
		fbits(0.5),
		fbits(0.50000001),
		fbits(0.6),
		fbits(0.7),
		qnan, // ToNumber(undefined) = NaN
		fbits(-1),
		neg_zero,
		fbits(-0.1),
		fbits(-1.1),
		qnan, // NaN
		fbits(-127),
		fbits(-128),
		fbits(-32767),
		fbits(-32768),
		fbits(-2147483647),
		fbits(-2147483648),
		fbits(-255),
		fbits(-256),
		fbits(-65535),
		fbits(-65536),
		fbits(-4294967295),
		fbits(-4294967296),
		pos_inf,
		neg_inf,
		pos_zero,
		fbits(2049),
		fbits(2051),
		fbits(0.00006103515625),
		fbits(0.00006097555160522461),
		fbits(5.960464477539063e-8),
		fbits(2.9802322387695312e-8),
		fbits(2.980232238769532e-8),
		fbits(8.940696716308594e-8),
		fbits(1.4901161193847656e-7),
		fbits(1.490116119384766e-7),
		fbits(65504),
		fbits(65520),
		fbits(65519.99999999999),
		fbits(0.000061005353927612305),
		fbits(0.0000610053539276123),
	}

	bcv_int8 := [56]i8{
		127, -128, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0,
		1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0,
		-127, -128, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
		0, 0, 0, 1, 3,
		0, 0, 0, 0, 0, 0, 0, 0, -32, -16, -17, 0, 0,
	}
	bcv_uint8 := [56]u8{
		127, 128, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
		1, 0, 0, 0, 0, 0, 0, 255, 0, 0, 255, 0,
		129, 128, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
		0, 0, 0, 1, 3,
		0, 0, 0, 0, 0, 0, 0, 0, 224, 240, 239, 0, 0,
	}
	bcv_uint8_clamped := [56]u8{
		127, 128, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
		1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0,
		0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
		255, 0, 0, 255, 255,
		0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 0, 0,
	}
	bcv_int16 := [56]i32{
		127, 128, 32767, -32768, -1, 0, 255, 256, -1, 0, -1, 0, -1, 0,
		1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0,
		-127, -128, -32767, -32768, 1, 0, -255, -256, 1, 0, 1, 0,
		0, 0, 0, 2049, 2051,
		0, 0, 0, 0, 0, 0, 0, 0, -32, -16, -17, 0, 0,
	}
	bcv_uint16 := [56]u16{
		127, 128, 32767, 32768, 65535, 0, 255, 256, 65535, 0, 65535, 0, 65535, 0,
		1, 0, 0, 0, 0, 0, 0, 65535, 0, 0, 65535, 0,
		65409, 65408, 32769, 32768, 1, 0, 65281, 65280, 1, 0, 1, 0,
		0, 0, 0, 2049, 2051,
		0, 0, 0, 0, 0, 0, 0, 0, 65504, 65520, 65519, 0, 0,
	}
	bcv_int32 := [56]i32{
		127, 128, 32767, 32768, 2147483647, -2147483648, 255, 256, 65535, 65536, -1, 0, -1, 0,
		1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0,
		-127, -128, -32767, -32768, -2147483647, -2147483648, -255, -256, -65535, -65536, 1, 0,
		0, 0, 0, 2049, 2051,
		0, 0, 0, 0, 0, 0, 0, 0, 65504, 65520, 65519, 0, 0,
	}
	bcv_uint32 := [56]u32{
		127, 128, 32767, 32768, 2147483647, 2147483648, 255, 256, 65535, 65536, 4294967295, 0, 4294967295, 0,
		1, 0, 0, 0, 0, 0, 0, 4294967295, 0, 0, 4294967295, 0,
		4294967169, 4294967168, 4294934529, 4294934528, 2147483649, 2147483648,
		4294967041, 4294967040, 4294901761, 4294901760, 1, 0,
		0, 0, 0, 2049, 2051,
		0, 0, 0, 0, 0, 0, 0, 0, 65504, 65520, 65519, 0, 0,
	}

	for i in 0 ..< 56 {
		v := bcv_vals[i]
		check_eq(fmt.tprintf("bcv_int8_%d", i), es.es_to_int8(v), bcv_int8[i])
		check_eq(fmt.tprintf("bcv_uint8_%d", i), es.es_to_uint8(v), bcv_uint8[i])
		check_eq(fmt.tprintf("bcv_uint8_clamp_%d", i), es.es_to_uint8_clamp(v), bcv_uint8_clamped[i])
		check_eq(fmt.tprintf("bcv_int16_%d", i), es.es_to_int16(v), bcv_int16[i])
		check_eq(fmt.tprintf("bcv_uint16_%d", i), es.es_to_uint16(v), bcv_uint16[i])
		check_eq(fmt.tprintf("bcv_int32_%d", i), es.es_to_int32(v), bcv_int32[i])
		check_eq(fmt.tprintf("bcv_uint32_%d", i), es.es_to_uint32(v), bcv_uint32[i])
	}

	// Extra ToUint8Clamp ties-to-even & ULP boundaries (ECMA-262 §7.1.12)
	check_eq("clamp_0_5", es.es_to_uint8_clamp(fbits(0.5)), u8(0))
	check_eq("clamp_0_5_plus_ulp", es.es_to_uint8_clamp(0x3FE0000000000001), u8(1))
	check_eq("clamp_1_5", es.es_to_uint8_clamp(fbits(1.5)), u8(2))
	check_eq("clamp_2_5", es.es_to_uint8_clamp(fbits(2.5)), u8(2))
	check_eq("clamp_3_5", es.es_to_uint8_clamp(fbits(3.5)), u8(4))
	check_eq("clamp_4_5", es.es_to_uint8_clamp(fbits(4.5)), u8(4))
	check_eq("clamp_253_5", es.es_to_uint8_clamp(fbits(253.5)), u8(254))
	check_eq("clamp_254_5", es.es_to_uint8_clamp(fbits(254.5)), u8(254))
	check_eq("clamp_254_5_plus_ulp", es.es_to_uint8_clamp(0x406FD00000000001), u8(255))
	check_eq("clamp_255_0", es.es_to_uint8_clamp(fbits(255.0)), u8(255))
	check_eq("clamp_255_5", es.es_to_uint8_clamp(fbits(255.5)), u8(255))
	check_eq("clamp_qnan_neg", es.es_to_uint8_clamp(qnan_neg), u8(0))
	check_eq("clamp_snan", es.es_to_uint8_clamp(snan), u8(0))

	// High-exponent ToUint32 / ToInt32 boundary (exp=1106 -> 2^83 + 2^31; exp=1107 -> 2^84)
	exp1106_odd := u64((1106 << 52) | 1) // (2^52 + 1) * 2^31 = 2^83 + 2^31
	exp1106_neg := exp1106_odd | 0x8000000000000000
	exp1107_odd := u64((1107 << 52) | 1) // (2^52 + 1) * 2^32
	check_eq("to_uint32_exp1106_odd", es.es_to_uint32(exp1106_odd), u32(0x80000000))
	check_eq("to_int32_exp1106_odd", es.es_to_int32(exp1106_odd), i32(-2147483648))
	check_eq("to_uint32_exp1106_neg", es.es_to_uint32(exp1106_neg), u32(0x80000000))
	check_eq("to_uint32_exp1107_odd", es.es_to_uint32(exp1107_odd), u32(0))
	check_eq("to_uint32_max_f64", es.es_to_uint32(fbits(math.F64_MAX)), u32(0))
	check_eq("to_uint32_subnormal", es.es_to_uint32(u64(1)), u32(0))

	// -------------------------------------------------------------------------
	// 2. Object.is (SameValue), SameValueZero, and Strict Equals (Number::equal)
	//    test/built-ins/Object/is/{same-value,not-same-value}-x-y-number.js
	//    test/built-ins/Array/prototype/includes/samevaluezero.js
	//    test/language/expressions/strict-equals/S11.9.4_A4.{1_T1,2,3}.js
	// -------------------------------------------------------------------------
	check_eq("same_value_nan_nan", es.es_same_value(qnan, qnan), true)
	check_eq("same_value_nan_payloads", es.es_same_value(qnan, qnan_neg), true)
	check_eq("same_value_qnan_snan", es.es_same_value(qnan, snan), true)
	check_eq("same_value_neg0_neg0", es.es_same_value(neg_zero, neg_zero), true)
	check_eq("same_value_pos0_pos0", es.es_same_value(pos_zero, pos_zero), true)
	check_eq("same_value_pos0_neg0", es.es_same_value(pos_zero, neg_zero), false)
	check_eq("same_value_neg0_pos0", es.es_same_value(neg_zero, pos_zero), false)
	check_eq("same_value_inf_neginf", es.es_same_value(pos_inf, neg_inf), false)
	check_eq("same_value_inf_inf", es.es_same_value(pos_inf, pos_inf), true)
	check_eq("same_value_nan_zero", es.es_same_value(qnan, pos_zero), false)

	check_eq("svz_nan_nan", es.es_same_value_zero(qnan, qnan_neg), true)
	check_eq("svz_pos0_neg0", es.es_same_value_zero(pos_zero, neg_zero), true)
	check_eq("svz_neg0_pos0", es.es_same_value_zero(neg_zero, pos_zero), true)
	check_eq("svz_42_42", es.es_same_value_zero(fbits(42), fbits(42.0)), true)
	check_eq("svz_nan_0", es.es_same_value_zero(qnan, pos_zero), false)

	check_eq("num_eq_nan_nan", es.es_number_equal(qnan, qnan), false)
	check_eq("num_eq_nan_0", es.es_number_equal(qnan, pos_zero), false)
	check_eq("num_eq_pos0_neg0", es.es_number_equal(pos_zero, neg_zero), true)
	check_eq("num_eq_neg0_pos0", es.es_number_equal(neg_zero, pos_zero), true)
	check_eq("num_eq_inf_inf", es.es_number_equal(pos_inf, pos_inf), true)
	check_eq("num_eq_neginf_neginf", es.es_number_equal(neg_inf, neg_inf), true)
	check_eq("num_eq_13_13", es.es_number_equal(fbits(13), fbits(13)), true)
	check_eq("num_eq_neg13_neg13", es.es_number_equal(fbits(-13), fbits(-13)), true)
	check_eq("num_eq_1_3", es.es_number_equal(fbits(1.3), fbits(1.3)), true)
	check_eq("num_eq_1_near1", es.es_number_equal(fbits(1), fbits(0.999999999999)), false)

	// -------------------------------------------------------------------------
	// 3. Shifts & Bitwise Ops
	//    test/language/expressions/left-shift/S9.5_A2.{1,2,3}_T1.js
	//    test/language/expressions/unsigned-right-shift/S9.6_A{1,2.1,2.2}.js
	// -------------------------------------------------------------------------
	check_eq("s95_shl_neg2147483649", es.es_left_shift(fbits(-2147483649), pos_zero), i32(2147483647))
	check_eq("s95_shl_neg2147483648", es.es_left_shift(fbits(-2147483648), pos_zero), i32(-2147483648))
	check_eq("s95_shl_2147483648", es.es_left_shift(fbits(2147483648), pos_zero), i32(-2147483648))
	check_eq("s95_shl_2147483649", es.es_left_shift(fbits(2147483649), pos_zero), i32(-2147483647))
	check_eq("s95_shl_4294967295", es.es_left_shift(fbits(4294967295), pos_zero), i32(-1))
	check_eq("s95_shl_4294967296", es.es_left_shift(fbits(4294967296), pos_zero), i32(0))
	check_eq("s95_shl_4294967297", es.es_left_shift(fbits(4294967297), pos_zero), i32(1))
	check_eq("s95_shl_neg4294967295", es.es_left_shift(fbits(-4294967295), pos_zero), i32(1))
	check_eq("s95_shl_neg4294967297", es.es_left_shift(fbits(-4294967297), pos_zero), i32(-1))
	check_eq("s95_shl_8589934591", es.es_left_shift(fbits(8589934591), pos_zero), i32(-1))
	check_eq("s95_shl_8589934592", es.es_left_shift(fbits(8589934592), pos_zero), i32(0))
	check_eq("s95_shl_8589934593", es.es_left_shift(fbits(8589934593), pos_zero), i32(1))

	check_eq("s96_ushr_nan", es.es_unsigned_right_shift(qnan, pos_zero), u32(0))
	check_eq("s96_ushr_neg0", es.es_unsigned_right_shift(neg_zero, pos_zero), u32(0))
	check_eq("s96_ushr_posinf", es.es_unsigned_right_shift(pos_inf, pos_zero), u32(0))
	check_eq("s96_ushr_neginf", es.es_unsigned_right_shift(neg_inf, pos_zero), u32(0))
	check_eq("s96_ushr_neg1", es.es_unsigned_right_shift(fbits(-1), pos_zero), u32(4294967295))
	check_eq("s96_ushr_neg2147483647", es.es_unsigned_right_shift(fbits(-2147483647), pos_zero), u32(2147483649))
	check_eq("s96_ushr_neg2147483649", es.es_unsigned_right_shift(fbits(-2147483649), pos_zero), u32(2147483647))
	check_eq("s96_ushr_neg4294967297", es.es_unsigned_right_shift(fbits(-4294967297), pos_zero), u32(4294967295))
	check_eq("s96_ushr_8589934591", es.es_unsigned_right_shift(fbits(8589934591), pos_zero), u32(4294967295))
	check_eq("s96_ushr_8589934593", es.es_unsigned_right_shift(fbits(8589934593), pos_zero), u32(1))

	// Shift count modulo 32 and signed vs unsigned right shift
	check_eq("shl_1_32", es.es_left_shift(fbits(1), fbits(32)), i32(1))
	check_eq("shl_1_33", es.es_left_shift(fbits(1), fbits(33)), i32(2))
	check_eq("shl_1_neg1", es.es_left_shift(fbits(1), fbits(-1)), i32(-2147483648))
	check_eq("shl_neg65536_15", es.es_left_shift(fbits(-65536), fbits(15)), i32(-2147483648))
	check_eq("shl_neg131072_15", es.es_left_shift(fbits(-131072), fbits(15)), i32(0))
	check_eq("shr_neg1_1", es.es_signed_right_shift(fbits(-1), fbits(1)), i32(-1))
	check_eq("shr_min32_1", es.es_signed_right_shift(fbits(-2147483648), fbits(1)), i32(-1073741824))
	check_eq("shr_min32_31", es.es_signed_right_shift(fbits(-2147483648), fbits(31)), i32(-1))
	check_eq("shr_min32_32", es.es_signed_right_shift(fbits(-2147483648), fbits(32)), i32(-2147483648))
	check_eq("shr_neg5_1", es.es_signed_right_shift(fbits(-5), fbits(1)), i32(-3))
	check_eq("shr_pos5_1", es.es_signed_right_shift(fbits(5), fbits(1)), i32(2))
	check_eq("ushr_neg1_1", es.es_unsigned_right_shift(fbits(-1), fbits(1)), u32(2147483647))
	check_eq("ushr_neg1_31", es.es_unsigned_right_shift(fbits(-1), fbits(31)), u32(1))
	check_eq("ushr_neg1_32", es.es_unsigned_right_shift(fbits(-1), fbits(32)), u32(4294967295))
	check_eq("ushr_min32_1", es.es_unsigned_right_shift(fbits(-2147483648), fbits(1)), u32(1073741824))

	// Bitwise AND / OR / XOR / NOT
	check_eq("band_ff00_0ff0", es.es_bitwise_and(fbits(0xFF00), fbits(0x0FF0)), i32(0x0F00))
	check_eq("band_neg1_nan", es.es_bitwise_and(fbits(-1), qnan), i32(0))
	check_eq("bor_ff00_0ff0", es.es_bitwise_or(fbits(0xFF00), fbits(0x0FF0)), i32(0xFFF0))
	check_eq("bor_2147483648_0", es.es_bitwise_or(fbits(2147483648), pos_zero), i32(-2147483648))
	check_eq("bxor_ff00_0ff0", es.es_bitwise_xor(fbits(0xFF00), fbits(0x0FF0)), i32(0xF0F0))
	check_eq("bxor_self", es.es_bitwise_xor(fbits(123456.789), fbits(123456.789)), i32(0))
	check_eq("bnot_0", es.es_bitwise_not(pos_zero), i32(-1))
	check_eq("bnot_neg1", es.es_bitwise_not(fbits(-1)), i32(0))
	check_eq("bnot_nan", es.es_bitwise_not(qnan), i32(-1))
	check_eq("bnot_inf", es.es_bitwise_not(pos_inf), i32(-1))
	check_eq("bnot_42_9", es.es_bitwise_not(fbits(42.9)), i32(-43))

	// -------------------------------------------------------------------------
	// 4. UTF-16 Surrogate Pair Decoding & String.prototype.codePointAt
	//    test/built-ins/String/prototype/codePointAt/{return-utf16-decode,return-first-code-unit,return-single-code-unit,returns-undefined-*}.js
	// -------------------------------------------------------------------------
	// 4a. return-utf16-decode.js (all 9 official assertions)
	Pair_Case :: struct { name: string, lead, trail: u16, want: u32 }
	pair_cases := [?]Pair_Case{
		{"cp_U10000", 0xD800, 0xDC00, 65536},
		{"cp_U101D0", 0xD800, 0xDDD0, 66000},
		{"cp_U103FF", 0xD800, 0xDFFF, 66559},
		{"cp_UBA800", 0xDAAA, 0xDC00, 763904},
		{"cp_UBA9D0", 0xDAAA, 0xDDD0, 764368},
		{"cp_UBABFF", 0xDAAA, 0xDFFF, 764927},
		{"cp_U10FC00", 0xDBFF, 0xDC00, 1113088},
		{"cp_U10FDD0", 0xDBFF, 0xDDD0, 1113552},
		{"cp_U10FFFF", 0xDBFF, 0xDFFF, 1114111},
	}
	for pc in pair_cases {
		u := [2]u16{pc.lead, pc.trail}
		cp, ok := es.utf16_code_point_at(u[:], 0)
		check_eq(fmt.tprintf("%s_ok", pc.name), ok, true)
		check_eq(pc.name, cp, pc.want)
		check_eq(fmt.tprintf("%s_direct", pc.name), es.utf16_surrogate_to_code_point(pc.lead, pc.trail), pc.want)
	}

	// 4b. return-first-code-unit.js (all 12 official unpaired lead surrogate assertions)
	Unpaired_Case :: struct { name: string, a, b: u16, want: u32 }
	unpaired := [?]Unpaired_Case{
		{"unpaired_D800_DBFF", 0xD800, 0xDBFF, 0xD800},
		{"unpaired_D800_E000", 0xD800, 0xE000, 0xD800},
		{"unpaired_DAAA_DBFF", 0xDAAA, 0xDBFF, 0xDAAA},
		{"unpaired_DAAA_E000", 0xDAAA, 0xE000, 0xDAAA},
		{"unpaired_DBFF_DBFF", 0xDBFF, 0xDBFF, 0xDBFF},
		{"unpaired_DBFF_E000", 0xDBFF, 0xE000, 0xDBFF},
		{"unpaired_D800_0000", 0xD800, 0x0000, 0xD800},
		{"unpaired_D800_FFFF", 0xD800, 0xFFFF, 0xD800},
		{"unpaired_DAAA_0000", 0xDAAA, 0x0000, 0xDAAA},
		{"unpaired_DAAA_FFFF", 0xDAAA, 0xFFFF, 0xDAAA},
		{"unpaired_DBFF_0000", 0xDBFF, 0x0000, 0xDBFF},
		{"unpaired_DBFF_FFFF", 0xDBFF, 0xFFFF, 0xDBFF},
	}
	for uc in unpaired {
		u := [2]u16{uc.a, uc.b}
		cp, ok := es.utf16_code_point_at(u[:], 0)
		check_eq(fmt.tprintf("%s_ok", uc.name), ok, true)
		check_eq(uc.name, cp, uc.want)
	}

	// 4c. return-single-code-unit.js & out-of-range tests
	abc := [3]u16{'a', 'b', 'c'}
	cp0, ok0 := es.utf16_code_point_at(abc[:], 0); check_eq("abc_0", ok0 && cp0 == 97, true)
	cp1, ok1 := es.utf16_code_point_at(abc[:], 1); check_eq("abc_1", ok1 && cp1 == 98, true)
	cp2, ok2 := es.utf16_code_point_at(abc[:], 2); check_eq("abc_2", ok2 && cp2 == 99, true)
	_, ok_neg := es.utf16_code_point_at(abc[:], -1); check_eq("abc_oob_neg", ok_neg, false)
	_, ok_end := es.utf16_code_point_at(abc[:], 3); check_eq("abc_oob_end", ok_end, false)
	_, ok_far := es.utf16_code_point_at(abc[:], 100); check_eq("abc_oob_far", ok_far, false)

	tail_lead := [4]u16{'1', '2', '3', 0xD800}
	cpt, okt := es.utf16_code_point_at(tail_lead[:], 3)
	check_eq("trailing_lead_D800", okt && cpt == 0xD800, true)

	d7ff := [2]u16{0xD7FF, 0xDC00}
	cpd, okd := es.utf16_code_point_at(d7ff[:], 0)
	check_eq("non_lead_D7FF", okd && cpd == 0xD7FF, true)

	dc00 := [2]u16{0xDC00, 0xAAAA}
	cpc, okc := es.utf16_code_point_at(dc00[:], 0)
	check_eq("lone_trail_DC00", okc && cpc == 0xDC00, true)

	empty: []u16 = {}
	_, ok_empty := es.utf16_code_point_at(empty, 0)
	check_eq("empty_oob", ok_empty, false)

	if failed > 0 {
		fmt.eprintfln("TEST262 DIFF FAILED: %d passed, %d failed", passed, failed)
		os.exit(1)
	}
	fmt.printfln("SUMMARY passed=%d failed=%d", passed, failed)
}
