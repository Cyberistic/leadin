package neg_oob

bad_oob :: proc(s: []i64) -> i64 {
	acc: i64 = 0
	#no_bounds_check for i in 0 ..= len(s) {
		acc += s[i]
	}
	return acc
}
