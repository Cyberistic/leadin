package neg_tests

id_i64 :: proc(x: i64) -> i64 {
	return x
}

bad_div :: proc(a, b: i64) -> i64 {
	return a / b
}
