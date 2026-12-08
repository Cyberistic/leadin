package strided_col

// Slice-safe strided column indexing & selection-vector composition
// corresponding to tinyquery/lean/TinyQuery/Shape.lean (StridedCol).

Strided_Col_I64 :: struct {
	buf:       []i64,
	stride:    int,
	valid:     []bool,
	has_valid: bool,
	sel:       []int,
}

read_strided_slot :: proc(buf: []i64, stride: int, valid: []bool, has_valid: bool, p: int) -> (val: i64, ok: bool) {
	if p < 0 {
		return 0, false
	}
	if has_valid {
		if p >= len(valid) {
			return 0, false
		}
		if !valid[p] {
			return 0, false
		}
	}
	if stride < 0 {
		return 0, false
	}
	idx := p * stride
	if idx < 0 || idx >= len(buf) {
		return 0, false
	}
	return buf[idx], true
}

compose_sel_at :: proc(pi_sel, rho: []int, i: int) -> int {
	if i < 0 || i >= len(rho) {
		return -1
	}
	r := rho[i]
	if r < 0 || r >= len(pi_sel) {
		return -1
	}
	return pi_sel[r]
}

reindex_read_slot :: proc(col: Strided_Col_I64, rho: []int, i: int) -> (val: i64, ok: bool) {
	p := compose_sel_at(col.sel, rho, i)
	return read_strided_slot(col.buf, col.stride, col.valid, col.has_valid, p)
}

sum_strided_col :: proc(col: Strided_Col_I64) -> i64 {
	total := i64(0)
	#no_bounds_check for i in 0 ..< len(col.sel) {
		v, ok := read_strided_slot(col.buf, col.stride, col.valid, col.has_valid, col.sel[i])
		if ok {
			total += v
		}
	}
	return total
}
