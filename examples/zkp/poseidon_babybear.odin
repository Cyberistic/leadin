package zkp_poseidon

BB_P :: u64(2013265921)
BB_P32 :: u32(2013265921)

bb_add :: proc(a, b: u32) -> u32 {
	s := u64(a) + u64(b)
	if s >= BB_P { s -= BB_P }
	return u32(s)
}

bb_sub :: proc(a, b: u32) -> u32 {
	if a >= b { return a - b }
	return u32(u64(a) + BB_P - u64(b))
}

bb_mul :: proc(a, b: u32) -> u32 {
	return u32((u64(a) * u64(b)) % BB_P)
}

bb_sbox7 :: proc(x: u32) -> u32 {
	x2 := bb_mul(x, x)
	x3 := bb_mul(x2, x)
	x6 := bb_mul(x3, x3)
	return bb_mul(x6, x)
}

poseidon_mds4 :: proc(s: [4]u32) -> [4]u32 {
	s0_2 := bb_add(s[0], s[0])
	s1_2 := bb_add(s[1], s[1])
	s2_2 := bb_add(s[2], s[2])
	s3_2 := bb_add(s[3], s[3])
	s0_3 := bb_add(s0_2, s[0])
	s1_3 := bb_add(s1_2, s[1])
	s2_3 := bb_add(s2_2, s[2])
	s3_3 := bb_add(s3_2, s[3])
	y0 := bb_add(bb_add(s0_2, s1_3), bb_add(s[2], s[3]))
	y1 := bb_add(bb_add(s[0], s1_2), bb_add(s2_3, s[3]))
	y2 := bb_add(bb_add(s[0], s[1]), bb_add(s2_2, s3_3))
	y3 := bb_add(bb_add(s0_3, s[1]), bb_add(s[2], s3_2))
	return [4]u32{y0, y1, y2, y3}
}

poseidon_round4 :: proc(s: [4]u32, rc: [4]u32) -> [4]u32 {
	a := [4]u32{
		bb_sbox7(bb_add(s[0], rc[0])),
		bb_sbox7(bb_add(s[1], rc[1])),
		bb_sbox7(bb_add(s[2], rc[2])),
		bb_sbox7(bb_add(s[3], rc[3])),
	}
	return poseidon_mds4(a)
}
