package neg_slice

bad_subslice :: proc(s: []u8) -> []u8 {
	return s[:len(s) + 1]
}

bad_copy :: proc(dst: []u8, src: []u8) {
	copy(dst[:len(dst) + 1], src)
}

bad_multi_slice :: proc(a, b: []u8) {
	a[0] = 1
	b[0] = 2
}

bad_ptr_and_slice :: proc(p: ^i64, b: []u8) {
	p^ = 1
	b[0] = 2
}
