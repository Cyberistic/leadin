package neg_tests

bad_ptr :: proc(p: [^]i64) -> i64 {
	return p[0]
}
