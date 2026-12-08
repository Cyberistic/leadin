package neg_ptr

bad_nil :: proc(m: ^[4]u64) {
	m[0] = 1
}

bad_alias :: proc(a, b: ^i64) {
	a^ = b^
}
