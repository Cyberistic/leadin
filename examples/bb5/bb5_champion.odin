package bb5

// Marxen & Buntrock (1989) Busy Beaver BB(5) Champion:
//   1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA
// Halts from the all-zero tape in exactly 47,176,870 steps leaving 4,098 ones.

State :: enum {
	A,
	B,
	C,
	D,
	E,
	HALT,
}

Dir :: enum {
	L,
	R,
}

Trans :: struct {
	write: bool,
	dir:   Dir,
	next:  State,
}

bb5_trans :: proc(st: State, sym: bool) -> Trans {
	switch st {
	case .A:
		if !sym { return Trans{write = true, dir = .R, next = .B} }
		return Trans{write = true, dir = .L, next = .C}
	case .B:
		if !sym { return Trans{write = true, dir = .R, next = .C} }
		return Trans{write = true, dir = .R, next = .B}
	case .C:
		if !sym { return Trans{write = true, dir = .R, next = .D} }
		return Trans{write = false, dir = .L, next = .E}
	case .D:
		if !sym { return Trans{write = true, dir = .L, next = .A} }
		return Trans{write = true, dir = .L, next = .D}
	case .E:
		if !sym { return Trans{write = true, dir = .R, next = .HALT} }
		return Trans{write = false, dir = .L, next = .A}
	case .HALT:
		return Trans{write = sym, dir = .R, next = .HALT}
	}
	return Trans{write = sym, dir = .R, next = .HALT}
}
