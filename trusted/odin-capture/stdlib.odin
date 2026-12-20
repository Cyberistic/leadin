package odin_capture

import "core:fmt"
import "core:odin/ast"
import "core:odin/tokenizer"
import "core:strings"

@(private)
Stdlib_Arg :: enum {
	NONE,
	BOOL,
	U8,
	I8,
	I32,
	U32,
	I64,
	U64,
	F64,
	STRING,
	STRING_BUILDER,
	SLICE_STRING,
	SLICE_U8,
	DATETIME_DATE,
}

@(private)
Stdlib_Call_Spec :: struct {
	pkg:          string,
	fn:           string,
	arity:        int,
	opt_alloc:    bool,
	guard_str:    bool,
	args:         [3]Stdlib_Arg,
	ret0:         Type_Kind,
	ret0_name:    string,    // optional stdlib struct/enum lean name
	ret0_pkg:     string,    // optional stdlib pkg name
	ret1:         Type_Kind, // .INVALID => single return value; otherwise 2-tuple (ret0, ret1)
	ret1_name:    string,    // optional stdlib error tag (e.g. "datetime.Error")
	lean_fn:      string,    // empty => identity wrapper `(%s)` (or empty builder literal for arity 0)
	monadic:      bool,
	extra_zero:   bool,      // append ` ((0 : I64))` (for endian sliceLoadU*LE)
}

@(private)
STDLIB_CALL_SPECS := [?]Stdlib_Call_Spec{
	// intrinsics
	{pkg = "intrinsics", fn = "saturating_add", arity = 2, args = {.I64, .I64, .NONE}, ret0 = .I64, lean_fn = "i64SaturatingAdd", monadic = true},
	{pkg = "intrinsics", fn = "overflow_add",   arity = 2, args = {.I64, .I64, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "i64OverflowAdd", monadic = true},
	{pkg = "intrinsics", fn = "overflow_mul",   arity = 2, args = {.I64, .I64, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "i64OverflowMul", monadic = true},
	// math
	{pkg = "math",       fn = "is_nan",         arity = 1, args = {.F64, .NONE, .NONE}, ret0 = .BOOL, lean_fn = "odinFloatIsNaN"},
	{pkg = "math",       fn = "floor_div",      arity = 2, args = {.I64, .I64, .NONE},  ret0 = .I64,  lean_fn = "odinMathFloorDiv", monadic = true},
	{pkg = "math",       fn = "floor_divmod",   arity = 2, args = {.I64, .I64, .NONE},  ret0 = .I64,  ret1 = .I64, lean_fn = "odinMathFloorDivmod", monadic = true},
	{pkg = "math",       fn = "is_inf",         arity = 2, args = {.F64, .I64, .NONE},  ret0 = .BOOL, lean_fn = "odinFloatIsInf"},
	{pkg = "math",       fn = "ceil",           arity = 1, args = {.F64, .NONE, .NONE}, ret0 = .F64,  lean_fn = "odinFloatCeil"},
	// strings
	{pkg = "strings",    fn = "compare",             arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .I64, lean_fn = "odinStringCompare"},
	{pkg = "strings",    fn = "index_byte",          arity = 2, args = {.STRING, .U8, .NONE},     ret0 = .I64, lean_fn = "odinStringIndexByte", monadic = true},
	{pkg = "strings",    fn = "last_index_byte",     arity = 2, args = {.STRING, .U8, .NONE},     ret0 = .I64, lean_fn = "odinStringLastIndexByte", monadic = true},
	{pkg = "strings",    fn = "index",               arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .I64, lean_fn = "odinStringIndex", monadic = true},
	{pkg = "strings",    fn = "last_index",          arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .I64, lean_fn = "odinStringLastIndex", monadic = true},
	{pkg = "strings",    fn = "has_prefix",          arity = 2, guard_str = true, args = {.STRING, .STRING, .NONE}, ret0 = .BOOL, lean_fn = "odinStringHasPrefix"},
	{pkg = "strings",    fn = "contains",            arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .BOOL, lean_fn = "odinStringContains", monadic = true},
	{pkg = "strings",    fn = "contains_any",        arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .BOOL, lean_fn = "odinStringContainsAny", monadic = true},
	{pkg = "strings",    fn = "equal_fold",          arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .BOOL, lean_fn = "odinStringEqualFold", monadic = true},
	{pkg = "strings",    fn = "to_upper",            arity = 1, opt_alloc = true, args = {.STRING, .NONE, .NONE}, ret0 = .STRING, lean_fn = "odinStringToUpper", monadic = true},
	{pkg = "strings",    fn = "to_lower",            arity = 1, opt_alloc = true, args = {.STRING, .NONE, .NONE}, ret0 = .STRING, lean_fn = "odinStringToLower", monadic = true},
	{pkg = "strings",    fn = "clone",               arity = 1, opt_alloc = true, args = {.STRING, .NONE, .NONE}, ret0 = .STRING, lean_fn = ""},
	{pkg = "strings",    fn = "builder_make",        arity = 0, opt_alloc = true, ret0 = .STRING_BUILDER, lean_fn = ""},
	{pkg = "strings",    fn = "builder_make_len_cap", arity = 2, opt_alloc = true, args = {.I64, .I64, .NONE}, ret0 = .STRING_BUILDER, lean_fn = "odinStringBuilderMakeLenCap", monadic = true},
	{pkg = "strings",    fn = "to_string",           arity = 1, args = {.STRING_BUILDER, .NONE, .NONE}, ret0 = .STRING, lean_fn = ""},
	{pkg = "strings",    fn = "trim_left",           arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .STRING, lean_fn = "odinStringTrimLeft", monadic = true},
	{pkg = "strings",    fn = "trim_right",          arity = 2, args = {.STRING, .STRING, .NONE}, ret0 = .STRING, lean_fn = "odinStringTrimRight", monadic = true},
	{pkg = "strings",    fn = "trim_space",          arity = 1, args = {.STRING, .NONE, .NONE},   ret0 = .STRING, lean_fn = "odinStringTrimSpace"},
	{pkg = "strings",    fn = "trim_right_space",    arity = 1, args = {.STRING, .NONE, .NONE},   ret0 = .STRING, lean_fn = "odinStringTrimRightSpace"},
	{pkg = "strings",    fn = "replace_all",         arity = 3, opt_alloc = true, args = {.STRING, .STRING, .STRING}, ret0 = .STRING, ret1 = .BOOL, lean_fn = "odinStringReplaceAll", monadic = true},
	{pkg = "strings",    fn = "join",                arity = 2, opt_alloc = true, args = {.SLICE_STRING, .STRING, .NONE}, ret0 = .STRING, lean_fn = "odinStringJoin", monadic = true},
	{pkg = "strings",    fn = "concatenate",         arity = 1, opt_alloc = true, args = {.SLICE_STRING, .NONE, .NONE}, ret0 = .STRING, lean_fn = "odinStringConcatenate", monadic = true},
	// slice
	{pkg = "slice",      fn = "binary_search",       arity = 2, args = {.SLICE_STRING, .STRING, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "odinSliceBinarySearchString", monadic = true},
	// strconv
	{pkg = "strconv",    fn = "parse_int",           arity = 1, args = {.STRING, .NONE, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "odinStrconvParseIntMaybePrefixed", monadic = true},
	{pkg = "strconv",    fn = "parse_int",           arity = 2, args = {.STRING, .I64, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "odinStrconvParseInt", monadic = true},
	{pkg = "strconv",    fn = "parse_i64",           arity = 2, args = {.STRING, .I64, .NONE}, ret0 = .I64, ret1 = .BOOL, lean_fn = "odinStrconvParseInt", monadic = true},
	{pkg = "strconv",    fn = "parse_u64",           arity = 1, args = {.STRING, .NONE, .NONE}, ret0 = .U64, ret1 = .BOOL, lean_fn = "odinStrconvParseU64MaybePrefixed", monadic = true},
	{pkg = "strconv",    fn = "parse_u64",           arity = 2, args = {.STRING, .I64, .NONE}, ret0 = .U64, ret1 = .BOOL, lean_fn = "odinStrconvParseU64", monadic = true},
	// hex
	{pkg = "hex",        fn = "decode_sequence",     arity = 1, args = {.STRING, .NONE, .NONE}, ret0 = .U8, ret1 = .BOOL, lean_fn = "odinHexDecodeSequence"},
	// datetime
	{pkg = "datetime",   fn = "components_to_ordinal",  arity = 3, args = {.I64, .I64, .I64},           ret0 = .I64, ret1 = .I64, ret1_name = "datetime.Error", lean_fn = "odinDatetimeComponentsToOrdinal", monadic = true},
	{pkg = "datetime",   fn = "unsafe_date_to_ordinal", arity = 1, args = {.DATETIME_DATE, .NONE, .NONE}, ret0 = .I64, lean_fn = "odinDatetimeUnsafeDateToOrdinal"},
	{pkg = "datetime",   fn = "unsafe_ordinal_to_date", arity = 1, args = {.I64, .NONE, .NONE},         ret0 = .STRUCT, ret0_name = "OdinDatetimeDate", ret0_pkg = "datetime", lean_fn = "odinDatetimeUnsafeOrdinalToDate"},
	{pkg = "datetime",   fn = "day_of_week",            arity = 1, args = {.I64, .NONE, .NONE},         ret0 = .I8,  lean_fn = "odinDatetimeDayOfWeek"},
	{pkg = "datetime",   fn = "last_day_of_month",      arity = 2, args = {.I64, .I8, .NONE},           ret0 = .I8,  ret1 = .I64, ret1_name = "datetime.Error", lean_fn = "odinDatetimeLastDayOfMonth", monadic = true},
	{pkg = "datetime",   fn = "is_leap_year",           arity = 1, args = {.I64, .NONE, .NONE},         ret0 = .BOOL, lean_fn = "odinDatetimeIsLeapYearI64"},
	// bits
	{pkg = "bits",       fn = "count_ones",          arity = 1, args = {.U64, .NONE, .NONE}, ret0 = .U64, lean_fn = "u64CountOnes"},
	{pkg = "bits",       fn = "rotate_left32",       arity = 2, args = {.U32, .I64, .NONE},  ret0 = .U32, lean_fn = "u32RotateLeft"},
	{pkg = "bits",       fn = "rotate_left64",       arity = 2, args = {.U64, .I64, .NONE},  ret0 = .U64, lean_fn = "u64RotateLeft"},
	{pkg = "bits",       fn = "mul_u64",             arity = 2, args = {.U64, .U64, .NONE},  ret0 = .U64, ret1 = .U64, lean_fn = "u64MulHiLo"},
	{pkg = "bits",       fn = "add_u64",             arity = 3, args = {.U64, .U64, .U64},   ret0 = .U64, ret1 = .U64, lean_fn = "u64AddCarry"},
	{pkg = "bits",       fn = "log2",                arity = 1, args = {.U32, .NONE, .NONE}, ret0 = .U32, lean_fn = "u32Log2"},
	// endian (fixed []u8 loads)
	{pkg = "endian",     fn = "unchecked_get_u16le", arity = 1, args = {.SLICE_U8, .NONE, .NONE}, ret0 = .U16, lean_fn = "sliceLoadU16LE", monadic = true, extra_zero = true},
	{pkg = "endian",     fn = "unchecked_get_u32be", arity = 1, args = {.SLICE_U8, .NONE, .NONE}, ret0 = .U32, lean_fn = "loadU32BE",      monadic = true},
	{pkg = "endian",     fn = "unchecked_get_u32le", arity = 1, args = {.SLICE_U8, .NONE, .NONE}, ret0 = .U32, lean_fn = "sliceLoadU32LE", monadic = true, extra_zero = true},
}

@(private)
register_stdlib_types :: proc(ctx: ^Capture_Ctx) {
	// core:time/datetime pure types (backed by LeadinTrusted.Semantics; never re-emitted into *Captured.lean)
	reg_enum :: proc(ctx: ^Capture_Ctx, pkg, odin_name, lean_name: string, variants: []string) {
		key := Sym_Key{pkg = pkg, name = odin_name}
		if _, exists := ctx.enums[key]; exists { return }
		e := new(Enum_Info)
		e^ = Enum_Info{pkg = pkg, odin_name = odin_name, lean_name = lean_name, variants = variants}
		ctx.enums[key] = e
		ctx.visited_enums[key] = true
	}
	reg_struct :: proc(ctx: ^Capture_Ctx, pkg, odin_name, lean_name: string, fields: []Struct_Field) {
		key := Sym_Key{pkg = pkg, name = odin_name}
		if _, exists := ctx.structs[key]; exists { return }
		s := new(Struct_Info)
		s^ = Struct_Info{pkg = pkg, odin_name = odin_name, lean_name = lean_name, fields = fields, resolved = true}
		ctx.structs[key] = s
		ctx.visited_structs[key] = true
	}

	tz_kind_variants := make([]string, 3)
	tz_kind_variants[0] = "No_Leap"
	tz_kind_variants[1] = "Leap"
	tz_kind_variants[2] = "Month_Week_Day"
	reg_enum(ctx, "datetime", "TZ_Date_Kind", "OdinDatetimeTZDateKind", tz_kind_variants)

	date_fields := make([]Struct_Field, 3)
	date_fields[0] = {name = "year",  type = {kind = .I64}}
	date_fields[1] = {name = "month", type = {kind = .I8}}
	date_fields[2] = {name = "day",   type = {kind = .I8}}
	reg_struct(ctx, "datetime", "Date", "OdinDatetimeDate", date_fields)

	td_fields := make([]Struct_Field, 5)
	td_fields[0] = {name = "type",  type = {kind = .ENUM, name = "OdinDatetimeTZDateKind", pkg = "datetime"}}
	td_fields[1] = {name = "month", type = {kind = .U8}}
	td_fields[2] = {name = "week",  type = {kind = .U8}}
	td_fields[3] = {name = "day",   type = {kind = .U16}}
	td_fields[4] = {name = "time",  type = {kind = .I64}}
	reg_struct(ctx, "datetime", "TZ_Transition_Date", "OdinDatetimeTZTransitionDate", td_fields)

	rrule_fields := make([]Struct_Field, 7)
	rrule_fields[0] = {name = "has_dst",    type = {kind = .BOOL}}
	rrule_fields[1] = {name = "std_name",   type = {kind = .STRING}}
	rrule_fields[2] = {name = "std_offset", type = {kind = .I64}}
	rrule_fields[3] = {name = "std_date",   type = {kind = .STRUCT, name = "OdinDatetimeTZTransitionDate", pkg = "datetime"}}
	rrule_fields[4] = {name = "dst_name",   type = {kind = .STRING}}
	rrule_fields[5] = {name = "dst_offset", type = {kind = .I64}}
	rrule_fields[6] = {name = "dst_date",   type = {kind = .STRUCT, name = "OdinDatetimeTZTransitionDate", pkg = "datetime"}}
	reg_struct(ctx, "datetime", "TZ_RRule", "OdinDatetimeTZRRule", rrule_fields)
}

@(private)
stdlib_spec_ret_type :: proc(spec: Stdlib_Call_Spec) -> Odin_Type {
	t0 := Odin_Type{kind = spec.ret0, name = spec.ret0_name, pkg = spec.ret0_pkg}
	if spec.ret1 != .INVALID {
		return make_pair_type(t0, Odin_Type{kind = spec.ret1, name = spec.ret1_name})
	}
	return t0
}

@(private)
stdlib_arg_expected_type :: proc(a: Stdlib_Arg) -> Odin_Type {
	switch a {
	case .NONE:           return Odin_Type{}
	case .BOOL:           return Odin_Type{kind = .BOOL}
	case .U8:             return Odin_Type{kind = .U8}
	case .I8:             return Odin_Type{kind = .I8}
	case .I32:            return Odin_Type{kind = .I32}
	case .U32:            return Odin_Type{kind = .U32}
	case .I64:            return Odin_Type{kind = .I64}
	case .U64:            return Odin_Type{kind = .U64}
	case .F64:            return Odin_Type{kind = .F64}
	case .STRING:         return Odin_Type{kind = .STRING}
	case .STRING_BUILDER: return Odin_Type{kind = .STRING_BUILDER}
	case .SLICE_STRING:   return make_slice_type(Odin_Type{kind = .STRING})
	case .SLICE_U8:       return Odin_Type{kind = .SLICE}
	case .DATETIME_DATE:  return Odin_Type{kind = .STRUCT, name = "OdinDatetimeDate", pkg = "datetime"}
	}
	return Odin_Type{}
}

@(private)
stdlib_arg_matches :: proc(a: Stdlib_Arg, t: Odin_Type) -> bool {
	switch a {
	case .NONE:           return true
	case .BOOL:           return t.kind == .BOOL
	case .U8:             return t.kind == .U8
	case .I8:             return t.kind == .I8
	case .I32:            return t.kind == .I32
	case .U32:            return t.kind == .U32
	case .I64:            return t.kind == .I64
	case .U64:            return t.kind == .U64
	case .F64:            return t.kind == .F64
	case .STRING:         return t.kind == .STRING
	case .STRING_BUILDER: return t.kind == .STRING_BUILDER
	case .SLICE_STRING:   return t.kind == .SLICE && !t.nullable && t.elem != nil && t.elem.kind == .STRING
	case .SLICE_U8:       return t.kind == .SLICE && t.elem != nil && t.elem.kind == .U8
	case .DATETIME_DATE:  return t.kind == .STRUCT && t.name == "OdinDatetimeDate"
	}
	return false
}

@(private)
is_builtin_strings_proc :: proc(ctx: ^Capture_Ctx, name: string) -> bool {
	if name == "has_prefix" {
		_, has_extra := ctx.procs[canonical_key(ctx, Sym_Key{pkg = "strings", name = "has_prefix"})]
		return !has_extra
	}
	switch name {
	case "fields_iterator", "write_byte", "write_string", "write_bytes", "write_i64", "contains_rune":
		return true
	}
	for spec in STDLIB_CALL_SPECS {
		if spec.pkg == "strings" && spec.fn == name {
			return true
		}
	}
	return false
}

@(private)
infer_stdlib_call_type :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	pkg, fn: string,
	args: []^ast.Expr,
) -> (Odin_Type, bool) {
	// Polymorphic / special-return stdlib functions
	if pkg == "strings" && fn == "fields_iterator" {
		return make_pair_type(Odin_Type{kind = .STRING}, Odin_Type{kind = .BOOL}), true
	}
	if pkg == "strings" && fn == "contains_rune" {
		return Odin_Type{kind = .BOOL}, true
	}
	if pkg == "strings" && fn == "split" {
		return make_slice_type(Odin_Type{kind = .STRING}), true
	}
	if pkg == "fmt" && (fn == "tprintf" || fn == "aprintf") {
		return Odin_Type{kind = .STRING}, true
	}
	if pkg == "slice" && fn == "contains" {
		return Odin_Type{kind = .BOOL}, true
	}
	if pkg == "slice" && fn == "equal" {
		return Odin_Type{kind = .BOOL}, true
	}
	if pkg == "slice" && fn == "linear_search" {
		return make_pair_type(Odin_Type{kind = .I64}, Odin_Type{kind = .BOOL}), true
	}
	if pkg == "utf8" && fn == "encode_rune" {
		u8_elem := new(Odin_Type)
		u8_elem^ = Odin_Type{kind = .U8}
		return make_pair_type(Odin_Type{kind = .ARRAY, elem = u8_elem, arr_len = 4}, Odin_Type{kind = .I64}), true
	}
	if pkg == "net" && fn == "split_url" {
		return make_tuple_type({kind = .STRING}, {kind = .STRING}, {kind = .STRING}, {kind = .OPAQUE}, {kind = .STRING}), true
	}
	if pkg == "entity" && fn == "percent_decode" {
		return make_tuple_type({kind = .STRING}, {kind = .BOOL}, {kind = .I64, name = "entity.Percent_Error"}), true
	}
	if pkg == "bits" && fn == "count_trailing_zeros" && len(args) == 1 {
		if at, aok := infer_expr_type(ctx, pinfo, locals, args[0]); aok && (at.kind == .U32 || at.kind == .U64) {
			return at, true
		}
		return Odin_Type{}, false
	}
	if pkg == "endian" && fn == "unchecked_get_u64le" {
		return Odin_Type{kind = .U64}, true
	}
	if pkg == "endian" && len(args) == 2 {
		switch fn {
		case "get_i32": return make_pair_type(Odin_Type{kind = .I32}, Odin_Type{kind = .BOOL}), true
		case "get_i64": return make_pair_type(Odin_Type{kind = .I64}, Odin_Type{kind = .BOOL}), true
		case "get_f32": return make_pair_type(Odin_Type{kind = .F32}, Odin_Type{kind = .BOOL}), true
		case "get_f64": return make_pair_type(Odin_Type{kind = .F64}, Odin_Type{kind = .BOOL}), true
		}
	}
	if pkg == "slice" && fn == "reinterpret" && len(args) == 2 {
		if tt, terr := resolve_type_expr(ctx, pinfo.pkg, args[0]); terr == "" && tt.kind == .SLICE && tt.elem != nil && tt.elem.kind == .U8 {
			return make_slice_type(Odin_Type{kind = .U8}), true
		}
		return Odin_Type{}, false
	}
	if pkg == "crypto" && fn == "compare_constant_time" {
		return Odin_Type{kind = .I64}, true
	}
	if pkg == "intrinsics" && fn == "unaligned_load" && len(args) == 1 {
		if slice_expr, _, slice_pok := slice_unaligned_load_parts(ctx, pinfo, args[0]); slice_pok {
			if slice_t, slice_sok := infer_expr_type(ctx, pinfo, locals, slice_expr); slice_sok && is_slice_u8_or_string(slice_t) {
				return Odin_Type{kind = .U64}, true
			}
		}
		if ctx.sep_heap {
			if elem_t, _, cok := heap_ptr_cast_elem(ctx, pinfo, args[0]); cok {
				return elem_t, true
			}
		}
		return Odin_Type{}, false
	}
	if pkg == "intrinsics" && fn == "count_leading_zeros" && len(args) == 1 {
		if at, aok := infer_expr_type(ctx, pinfo, locals, args[0]); aok && (at.kind == .U8 || at.kind == .U32 || at.kind == .U64) {
			return at, true
		}
		return Odin_Type{}, false
	}
	for spec in STDLIB_CALL_SPECS {
		if spec.pkg == pkg && spec.fn == fn {
			return stdlib_spec_ret_type(spec), true
		}
	}
	return Odin_Type{}, false
}

@(private)
translate_slice_search :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	n: ^ast.Call_Expr,
	is_linear: bool,
) -> (string, Odin_Type, string) {
	label := is_linear ? "slice.linear_search" : "slice.contains"
	a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{})
	if e0 != "" { return "", Odin_Type{}, e0 }
	if t0.kind != .SLICE || t0.nullable || t0.elem == nil {
		return "", Odin_Type{}, pos_err(n.args[0].pos, "%s first argument must be a non-nullable slice", label)
	}
	et := t0.elem^
	if type_contains_f64(ctx, et) || type_contains_opaque(ctx, et) {
		return "", Odin_Type{}, pos_err(n.args[0].pos, "%s element type cannot contain f64 or opaque fields", label)
	}
	#partial switch et.kind {
	case .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .STRING, .ENUM, .STRUCT, .ARRAY, .SLICE:
	case:
		return "", Odin_Type{}, pos_err(n.args[0].pos, "%s unsupported element type", label)
	}
	a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], et)
	if e1 != "" { return "", Odin_Type{}, e1 }
	if !types_equal(t1, et) {
		return "", Odin_Type{}, pos_err(n.args[1].pos, "%s value type mismatch", label)
	}
	if is_linear {
		return fmt.tprintf("(← odinSliceLinearSearch (%s) (%s))", a0, a1), make_pair_type(Odin_Type{kind = .I64}, Odin_Type{kind = .BOOL}), ""
	}
	return fmt.tprintf("((%s).contains (%s))", a0, a1), Odin_Type{kind = .BOOL}, ""
}

@(private)
translate_stdlib_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	pkg, fn: string,
	n: ^ast.Call_Expr,
	expected: Odin_Type,
) -> (string, Odin_Type, bool, string) {
	// intrinsics.unaligned_load / unaligned_store / count_leading_zeros
	if pkg == "intrinsics" && fn == "unaligned_load" {
		if len(n.args) == 1 {
			if slice_expr, off_expr, slice_pok := slice_unaligned_load_parts(ctx, pinfo, n.args[0]); slice_pok {
				if slice_t, slice_sok := infer_expr_type(ctx, pinfo, locals, slice_expr); slice_sok && is_slice_u8_or_string(slice_t) {
					ss, st, serr := translate_expr(ctx, pinfo, locals, slice_expr, slice_t)
					if serr != "" { return "", Odin_Type{}, true, serr }
					if !is_slice_u8_or_string(st) {
						return "", Odin_Type{}, true, pos_err(slice_expr.pos, "intrinsics.unaligned_load raw_data argument must be a []u8 slice or string")
					}
					os_, ot, oerr := translate_expr(ctx, pinfo, locals, off_expr, Odin_Type{kind = .I64})
					if oerr != "" { return "", Odin_Type{}, true, oerr }
					if ot.kind != .I64 {
						casted, cerr := emit_scalar_cast(ot, Odin_Type{kind = .I64}, os_, off_expr.pos)
						if cerr != "" { return "", Odin_Type{}, true, cerr }
						os_ = casted
					}
					return fmt.tprintf("(← sliceLoadU64LE (%s) (%s))", ss, os_), Odin_Type{kind = .U64}, true, ""
				}
			}
		}
		if !ctx.sep_heap {
			return "", Odin_Type{}, true, pos_err(n.pos, "intrinsics.unaligned_load is only supported in sep-heap mode")
		}
		if len(n.args) != 1 {
			return "", Odin_Type{}, true, pos_err(n.pos, "intrinsics.unaligned_load expects 1 argument")
		}
		elem_t, ptr_inner, cok := heap_ptr_cast_elem(ctx, pinfo, n.args[0])
		if !cok {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "intrinsics.unaligned_load requires a (^T)(ptr) argument")
		}
		read_fn, rok := heap_read_fn(elem_t.kind)
		if !rok {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "unsupported heap load element type %v", elem_t.kind)
		}
		li, lok := locals["h"]
		if !lok || li.type.kind != .SEP_HEAP {
			return "", Odin_Type{}, true, pos_err(n.pos, "intrinsics.unaligned_load requires a SepHeap local 'h'")
		}
		ps, pt, perr := translate_expr(ctx, pinfo, locals, ptr_inner, Odin_Type{kind = .RAWPTR})
		if perr != "" { return "", Odin_Type{}, true, perr }
		if pt.kind != .RAWPTR {
			return "", Odin_Type{}, true, pos_err(ptr_inner.pos, "heap load pointer must have type rawptr")
		}
		return fmt.tprintf("(← %s h (%s))", read_fn, ps), elem_t, true, ""
	}
	if pkg == "intrinsics" && fn == "unaligned_store" {
		return "", Odin_Type{}, true, pos_err(n.pos, "intrinsics.unaligned_store is only supported as a statement")
	}
	if pkg == "intrinsics" && fn == "count_leading_zeros" && len(n.args) == 1 {
		inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], iok ? inferred : expected)
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		#partial switch t0.kind {
		case .U8:  return fmt.tprintf("(u8Clz (%s))", a0), Odin_Type{kind = .U8}, true, ""
		case .U32: return fmt.tprintf("(u32Clz (%s))", a0), Odin_Type{kind = .U32}, true, ""
		case .U64: return fmt.tprintf("(u64Clz (%s))", a0), Odin_Type{kind = .U64}, true, ""
		}
		return "", Odin_Type{}, true, pos_err(n.args[0].pos, "intrinsics.count_leading_zeros only supports u8, u32, u64")
	}
	if pkg == "fmt" && (fn == "tprintf" || fn == "aprintf") {
		s, t, err := translate_fmt_tprintf(ctx, pinfo, locals, n, fn == "aprintf")
		return s, t, true, err
	}
	if pkg == "slice" && (fn == "contains" || fn == "linear_search") && len(n.args) == 2 {
		s, t, err := translate_slice_search(ctx, pinfo, locals, n, fn == "linear_search")
		return s, t, true, err
	}
	if pkg == "strings" && fn == "contains_rune" {
		if len(n.args) != 2 {
			return "", Odin_Type{}, true, pos_err(n.pos, "strings.contains_rune expects 2 arguments")
		}
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		if t0.kind != .STRING {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "strings.contains_rune argument 1 must have type string")
		}
		lit, is_lit := ast.unparen_expr(n.args[1]).derived.(^ast.Basic_Lit)
		if !is_lit || lit.tok.kind != .Rune {
			return "", Odin_Type{}, true, pos_err(n.args[1].pos, "strings.contains_rune only supports ASCII rune literals (fail-closed)")
		}
		ch, cok := parse_rune_byte(lit.tok.text)
		if !cok || ch >= 128 {
			return "", Odin_Type{}, true, pos_err(n.args[1].pos, "strings.contains_rune only supports ASCII rune literals < 128 (fail-closed)")
		}
		return fmt.tprintf("((%s).contains (%d : U8))", a0, ch), Odin_Type{kind = .BOOL}, true, ""
	}
	if pkg == "utf8" && fn == "encode_rune" && len(n.args) == 1 {
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .I32})
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		if t0.kind != .I32 { return "", Odin_Type{}, true, pos_err(n.args[0].pos, "utf8.encode_rune argument must have type rune/i32") }
		u8_elem := new(Odin_Type)
		u8_elem^ = Odin_Type{kind = .U8}
		return fmt.tprintf("(odinUtf8EncodeRune (%s))", a0), make_pair_type(Odin_Type{kind = .ARRAY, elem = u8_elem, arr_len = 4}, Odin_Type{kind = .I64}), true, ""
	}
	if pkg == "bits" && fn == "count_trailing_zeros" && len(n.args) == 1 {
		inferred, iok := infer_expr_type(ctx, pinfo, locals, n.args[0])
		if !iok || (inferred.kind != .U32 && inferred.kind != .U64) {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "bits.count_trailing_zeros argument must have type u32 or u64")
		}
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], inferred)
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		if t0.kind == .U32 { return fmt.tprintf("(u32CountTrailingZeros (%s))", a0), Odin_Type{kind = .U32}, true, "" }
		if t0.kind == .U64 { return fmt.tprintf("(u64CountTrailingZeros (%s))", a0), Odin_Type{kind = .U64}, true, "" }
		return "", Odin_Type{}, true, pos_err(n.args[0].pos, "bits.count_trailing_zeros argument must have type u32 or u64")
	}
	if pkg == "endian" && (fn == "get_i32" || fn == "get_i64" || fn == "get_f32" || fn == "get_f64") {
		if len(n.args) != 2 {
			return "", Odin_Type{}, true, pos_err(n.pos, "endian.%s expects 2 arguments", fn)
		}
		if !endian_order_is_little(n.args[1]) {
			return "", Odin_Type{}, true, pos_err(n.args[1].pos, "endian.%s only supports .Little byte order (fail-closed)", fn)
		}
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], make_slice_type(Odin_Type{kind = .U8}))
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		if !(t0.kind == .SLICE && !t0.nullable && t0.elem != nil && t0.elem.kind == .U8) {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "endian.%s first argument must have type []u8", fn)
		}
		switch fn {
		case "get_i32":
			return fmt.tprintf("(endianGetI32LE (%s))", a0), make_pair_type(Odin_Type{kind = .I32}, Odin_Type{kind = .BOOL}), true, ""
		case "get_i64":
			return fmt.tprintf("(endianGetI64LE (%s))", a0), make_pair_type(Odin_Type{kind = .I64}, Odin_Type{kind = .BOOL}), true, ""
		case "get_f32":
			return fmt.tprintf("(endianGetF32LE (%s))", a0), make_pair_type(Odin_Type{kind = .F32}, Odin_Type{kind = .BOOL}), true, ""
		case "get_f64":
			pinfo.uses_f64 = true
			return fmt.tprintf("(endianGetF64LE (%s))", a0), make_pair_type(Odin_Type{kind = .F64}, Odin_Type{kind = .BOOL}), true, ""
		}
	}
	if pkg == "slice" && fn == "reinterpret" {
		if ctx.sep_heap || len(n.args) != 2 {
			return "", Odin_Type{}, true, pos_err(n.pos, "slice.reinterpret expects 2 arguments in pure value mode (fail-closed)")
		}
		tt, terr := resolve_type_expr(ctx, pinfo.pkg, n.args[0])
		if terr != "" || tt.kind != .SLICE || tt.is_dyn || tt.nullable || tt.elem == nil || tt.elem.kind != .U8 {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "slice.reinterpret only supports []byte/[]u8 destination type (fail-closed)")
		}
		vs, vt, verr := translate_expr(ctx, pinfo, locals, n.args[1], make_slice_type(Odin_Type{kind = .F32}))
		if verr != "" { return "", Odin_Type{}, true, verr }
		if vt.kind != .SLICE || vt.nullable || vt.elem == nil || vt.elem.kind != .F32 {
			return "", Odin_Type{}, true, pos_err(n.args[1].pos, "slice.reinterpret([]byte, v) only supports []f32 source slice (fail-closed)")
		}
		return fmt.tprintf("(sliceReinterpretF32ToBytes (%s))", vs), make_slice_type(Odin_Type{kind = .U8}), true, ""
	}
	if pkg == "strings" && fn == "split" {
		if is_shadowed_builtin_ident(ctx, pinfo, pinfo.pkg, locals, "strings") {
			return "", Odin_Type{}, true, pos_err(n.pos, "shadowed strings package identifier in strings.split is unsupported (fail-closed)")
		}
		if ctx.sep_heap {
			return "", Odin_Type{}, true, pos_err(n.pos, "strings.split is unsupported in sep-heap mode (fail-closed)")
		}
		if len(n.args) != 2 && len(n.args) != 3 {
			return "", Odin_Type{}, true, pos_err(n.pos, "strings.split expects 2 or 3 arguments (s, sep [, allocator]) (fail-closed)")
		}
		if len(n.args) == 3 && !is_erased_alloc_arg(pinfo, n.args[2]) {
			return "", Odin_Type{}, true, pos_err(n.args[2].pos, "strings.split allocator argument must be context.allocator, context.temp_allocator, or an erased allocator parameter (fail-closed)")
		}
		sep_bytes, sok := eval_const_string_bytes(ctx, pinfo.pkg, n.args[1])
		if !sok || len(sep_bytes) == 0 {
			return "", Odin_Type{}, true, pos_err(n.args[1].pos, "strings.split requires a non-empty compile-time constant separator (fail-closed)")
		}
		s0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		s1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .STRING})
		if e1 != "" { return "", Odin_Type{}, true, e1 }
		if t0.kind != .STRING || t1.kind != .STRING {
			return "", Odin_Type{}, true, pos_err(n.pos, "strings.split requires string arguments (fail-closed)")
		}
		return fmt.tprintf("(← odinStringSplit (%s) (%s))", s0, s1), make_slice_type(Odin_Type{kind = .STRING}), true, ""
	}
	if pkg == "slice" && fn == "equal" {
		if !ctx.sep_heap || len(n.args) != 2 {
			return "", Odin_Type{}, true, pos_err(n.pos, "slice.equal expects 2 arguments under --profile=sep-heap (fail-closed)")
		}
		li_h, lok_h := locals["h"]
		if !lok_h || li_h.type.kind != .SEP_HEAP {
			return "", Odin_Type{}, true, pos_err(n.pos, "slice.equal requires a SepHeap local 'h'")
		}
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .HEAP_I64_SLICE, nullable = true})
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		a1, t1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .HEAP_I64_SLICE, nullable = true})
		if e1 != "" { return "", Odin_Type{}, true, e1 }
		if t0.kind != .HEAP_I64_SLICE || !t0.nullable || t1.kind != .HEAP_I64_SLICE || !t1.nullable {
			return "", Odin_Type{}, true, pos_err(n.pos, "slice.equal only supports nullable sep-heap []i64 slices (fail-closed)")
		}
		return fmt.tprintf("(← sliceEqualI64Opt h (%s) (%s))", a0, a1), Odin_Type{kind = .BOOL}, true, ""
	}
	if pkg == "endian" && fn == "unchecked_get_u64le" && len(n.args) == 1 {
		if ctx.sep_heap {
			if sl, is_sl := ast.unparen_expr(n.args[0]).derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon && sl.high == nil {
				bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
				if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
					lo := "(0 : I64)"
					if sl.low != nil {
						ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
						if lerr != "" { return "", Odin_Type{}, true, lerr }
						lo = ls
					}
					return fmt.tprintf("(← if ((%s) < (0 : I64) || ((%s) + (8 : I64)) > (%d : I64)) then .ub \"unchecked_get_u64le out of bounds\" else do let __p ← ptrAdd (%s) (%s); readU64LE h __p)", lo, lo, bt.arr_len, bs, lo), Odin_Type{kind = .U64}, true, ""
				}
			}
		}
		a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .SLICE})
		if e0 != "" { return "", Odin_Type{}, true, e0 }
		if !(t0.kind == .SLICE && t0.elem != nil && t0.elem.kind == .U8) {
			return "", Odin_Type{}, true, pos_err(n.args[0].pos, "endian.unchecked_get_u64le argument must have type []u8")
		}
		return fmt.tprintf("(← sliceLoadU64LE (%s) ((0 : I64)))", a0), Odin_Type{kind = .U64}, true, ""
	}
	if ctx.sep_heap && pkg == "crypto" && fn == "compare_constant_time" && len(n.args) == 2 {
		p0, t0, ok0 := extract_heap_arr_slice_ptr(locals, n.args[0])
		p1, t1, ok1 := extract_heap_arr_slice_ptr(locals, n.args[1])
		if ok0 && ok1 && t0.elem != nil && t1.elem != nil && t0.elem.kind == .U8 && t1.elem.kind == .U8 && t0.arr_len == t1.arr_len {
			return fmt.tprintf("(← compareBytesCT h (%s) (%s) %d)", p0, p1, t0.arr_len), Odin_Type{kind = .I64}, true, ""
		}
		if !ok0 && ok1 && t1.elem != nil && t1.elem.kind == .U8 {
			s0, st0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .HEAP_BYTE_SLICE})
			if e0 == "" && st0.kind == .HEAP_BYTE_SLICE {
				return fmt.tprintf("(← if (%s).2 != (%d : I64) then .ok (0 : I64) else compareBytesCT h (%s).1 (%s) %d)", s0, t1.arr_len, s0, p1, t1.arr_len), Odin_Type{kind = .I64}, true, ""
			}
			if e0 == "" && st0.kind == .SLICE && st0.elem != nil && st0.elem.kind == .U8 {
				return fmt.tprintf("(← compareHeapSliceCT h (%s) %d (%s))", p1, t1.arr_len, s0), Odin_Type{kind = .I64}, true, ""
			}
		}
		if ok0 && !ok1 && t0.elem != nil && t0.elem.kind == .U8 {
			s1, st1, e1 := translate_expr(ctx, pinfo, locals, n.args[1], Odin_Type{kind = .HEAP_BYTE_SLICE})
			if e1 == "" && st1.kind == .HEAP_BYTE_SLICE {
				return fmt.tprintf("(← if (%s).2 != (%d : I64) then .ok (0 : I64) else compareBytesCT h (%s) (%s).1 %d)", s1, t0.arr_len, p0, s1, t0.arr_len), Odin_Type{kind = .I64}, true, ""
			}
			if e1 == "" && st1.kind == .SLICE && st1.elem != nil && st1.elem.kind == .U8 {
				return fmt.tprintf("(← compareHeapSliceCT h (%s) %d (%s))", p0, t0.arr_len, s1), Odin_Type{kind = .I64}, true, ""
			}
		}
	}

	if (pkg == "net" && fn == "split_url") || (pkg == "entity" && fn == "percent_decode") {
		if len(n.args) == 1 || (len(n.args) == 2 && is_erased_alloc_arg(pinfo, n.args[1])) {
			a0, t0, e0 := translate_expr(ctx, pinfo, locals, n.args[0], Odin_Type{kind = .STRING})
			if e0 != "" { return "", Odin_Type{}, true, e0 }
			if t0.kind != .STRING {
				return "", Odin_Type{}, true, pos_err(n.args[0].pos, "%s.%s argument 1 must have type string", pkg, fn)
			}
			ret_t, _ := infer_stdlib_call_type(ctx, pinfo, locals, pkg, fn, n.args)
			lfn := pkg == "net" ? "odinNetSplitUrl" : "odinEntityPercentDecode"
			return fmt.tprintf("(← %s (%s))", lfn, a0), ret_t, true, ""
		}
	}

	// Table-driven stdlib dispatch
	for spec in STDLIB_CALL_SPECS {
		if spec.pkg != pkg || spec.fn != fn { continue }
		if spec.guard_str && !is_builtin_strings_proc(ctx, fn) { continue }
		arity_ok := len(n.args) == spec.arity || (spec.opt_alloc && len(n.args) == spec.arity + 1 && is_erased_alloc_arg(pinfo, n.args[spec.arity]))
		if !arity_ok { continue }

		ret_t := stdlib_spec_ret_type(spec)
		if spec.ret0 == .F64 || spec.ret1 == .F64 || spec.args[0] == .F64 || spec.args[1] == .F64 || spec.args[2] == .F64 {
			pinfo.uses_f64 = true
		}
		if spec.arity == 0 {
			return "(#[] : OdinString)", ret_t, true, ""
		}

		arg_s: [3]string
		for i in 0 ..< spec.arity {
			exp_t := stdlib_arg_expected_type(spec.args[i])
			as, at, aerr := translate_expr(ctx, pinfo, locals, n.args[i], exp_t)
			if aerr != "" { return "", Odin_Type{}, true, aerr }
			if !stdlib_arg_matches(spec.args[i], at) {
				return "", Odin_Type{}, true, pos_err(n.args[i].pos, "%s.%s argument %d type mismatch", pkg, fn, i + 1)
			}
			arg_s[i] = as
		}
		if spec.lean_fn == "" {
			return fmt.tprintf("(%s)", arg_s[0]), ret_t, true, ""
		}
		sb := strings.builder_make()
		strings.write_string(&sb, spec.monadic ? "(← " : "(")
		strings.write_string(&sb, spec.lean_fn)
		for i in 0 ..< spec.arity {
			fmt.sbprintf(&sb, " (%s)", arg_s[i])
		}
		if spec.extra_zero {
			strings.write_string(&sb, " ((0 : I64))")
		}
		strings.write_byte(&sb, ')')
		return strings.to_string(sb), ret_t, true, ""
	}
	return "", Odin_Type{}, false, ""
}

@(private)
try_emit_fields_iterator :: proc(
	ctx: ^Capture_Ctx,
	locals: ^map[string]Local_Info,
	expr: ^ast.Expr,
	indent: int,
	sb: ^strings.Builder,
) -> (string, Odin_Type, bool, string) {
	e := ast.unparen_expr(expr)
	call, cok := e.derived.(^ast.Call_Expr)
	if !cok { return "", Odin_Type{}, false, "" }
	sel, sok := ast.unparen_expr(call.expr).derived.(^ast.Selector_Expr)
	if !sok { return "", Odin_Type{}, false, "" }
	pid, pok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
	if !pok || pid.name != "strings" || sel.field.name != "fields_iterator" {
		return "", Odin_Type{}, false, ""
	}
	if len(call.args) != 1 {
		return "", Odin_Type{}, true, pos_err(call.pos, "strings.fields_iterator expects exactly 1 argument (&local)")
	}
	uarg, uok := ast.unparen_expr(call.args[0]).derived.(^ast.Unary_Expr)
	if !uok || uarg.op.kind != .And {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator argument must be &local")
	}
	sid, sid_ok := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
	if !sid_ok {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator argument must be &ident")
	}
	li, lok := locals[sid.name]
	if !lok || !li.is_mut || li.type.kind != .STRING {
		return "", Odin_Type{}, true, pos_err(call.args[0].pos, "strings.fields_iterator target '%s' must be a mutable string local", sid.name)
	}
	sl := local_lean_name(locals, sid.name)
	tmp := next_tmp(ctx, "fi")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s := odinStringFieldsIterator (%s)\n", tmp, sl)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := %s.2.2\n", sl, tmp)
	return fmt.tprintf("(%s.1, %s.2.1)", tmp, tmp), make_pair_type(Odin_Type{kind = .STRING}, Odin_Type{kind = .BOOL}), true, ""
}

@(private)
translate_fmt_tprintf :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	n: ^ast.Call_Expr,
	allow_alloc_arg: bool,
) -> (string, Odin_Type, string) {
	return translate_fmt_format_args(ctx, pinfo, locals, n.pos, n.args, allow_alloc_arg, "fmt.tprintf")
}

@(private)
translate_fmt_format_args :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	pos: tokenizer.Pos,
	args: []^ast.Expr,
	allow_alloc_arg: bool,
	label: string,
) -> (string, Odin_Type, string) {
	if len(args) < 1 {
		return "", Odin_Type{}, pos_err(pos, "%s requires a format string", label)
	}
	fmt_bytes, pok := eval_const_string_bytes(ctx, pinfo.pkg, args[0])
	if !pok {
		return "", Odin_Type{}, pos_err(args[0].pos, "%s format must be a compile-time constant string", label)
	}
	parts: [dynamic]string
	lit_buf: [dynamic]u8
	num_args := len(args) - 1
	if allow_alloc_arg && num_args > 0 {
		// fmt.aprintf is variadic (args: ..any, allocator := context.allocator), so ONLY a named `allocator = ...`
		// binds the allocator parameter; a positional context.allocator is a vararg and must remain fail-closed.
		if fv, fok := ast.unparen_expr(args[len(args) - 1]).derived.(^ast.Field_Value); fok {
			if fid, id_ok := ast.unparen_expr(fv.field).derived.(^ast.Ident); id_ok && fid.name == "allocator" && is_erased_alloc_arg(pinfo, args[len(args) - 1]) {
				num_args -= 1
			}
		}
	}
	if !allow_alloc_arg {
		for k in 0 ..< num_args {
			if _, is_fv := ast.unparen_expr(args[1 + k]).derived.(^ast.Field_Value); is_fv {
				return "", Odin_Type{}, pos_err(args[1 + k].pos, "%s named arguments are unsupported (fail-closed)", label)
			}
		}
	}
	ref_count := make([]int, num_args)
	cached_arg := make([]string, num_args)
	has_cached := make([]bool, num_args)
	cached_is_hex16 := make([]bool, num_args)
	next_arg := 0
	is_in_order_once := true
	used_brace := false
	used_percent := false
	is_pure_tprintf_arg :: proc(expr: ^ast.Expr) -> bool {
		e := ast.unparen_expr(expr)
		#partial switch v in e.derived {
		case ^ast.Basic_Lit, ^ast.Ident:
			return true
		case ^ast.Selector_Expr:
			_, base_ok := ast.unparen_expr(v.expr).derived.(^ast.Ident)
			return base_ok
		}
		return false
	}
	flush_lit :: proc(parts: ^[dynamic]string, lit_buf: ^[dynamic]u8) {
		if len(lit_buf^) > 0 {
			append(parts, bytes_to_lean_odin_string(lit_buf^[:]))
			clear(lit_buf)
		}
	}
	i := 0
	for i < len(fmt_bytes) {
		c := fmt_bytes[i]
		if c == '%' {
			if used_brace {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s '%%' format verbs are unsupported (fail-closed)", label)
			}
			// Only sequential %02d, %04d (i64/i8), and %c (u8) are modeled; all other % verbs remain fail-closed.
			verb_pad := 0
			verb_char := false
			verb_len := 0
			if i + 3 < len(fmt_bytes) && fmt_bytes[i + 1] == '0' && fmt_bytes[i + 3] == 'd' &&
			   (fmt_bytes[i + 2] == '2' || fmt_bytes[i + 2] == '4') {
				verb_pad = int(fmt_bytes[i + 2] - '0')
				verb_len = 4
			} else if i + 1 < len(fmt_bytes) && fmt_bytes[i + 1] == 'c' {
				verb_char = true
				verb_len = 2
			} else {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s '%%' format verbs are unsupported (fail-closed)", label)
			}
			used_percent = true
			if next_arg >= num_args {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s placeholder index out of range", label)
			}
			flush_lit(&parts, &lit_buf)
			aexpr := args[1 + next_arg]
			if verb_char {
				// Pass empty expected type so untyped integer/rune literals are never coerced to u8 mod 256.
				arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, aexpr, Odin_Type{})
				if arg_err != "" { return "", Odin_Type{}, arg_err }
				if arg_t.kind != .U8 {
					return "", Odin_Type{}, pos_err(aexpr.pos, "%s '%%c' requires a u8/byte argument (fail-closed)", label)
				}
				append(&parts, fmt.tprintf("(odinFormatCharU8 (%s))", arg_s))
			} else {
				arg_expected := Odin_Type{kind = .I64}
				if inferred, iok := infer_expr_type(ctx, pinfo, locals, aexpr); iok && (inferred.kind == .I64 || inferred.kind == .I8) {
					arg_expected = inferred
				}
				arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, aexpr, arg_expected)
				if arg_err != "" { return "", Odin_Type{}, arg_err }
				if arg_t.kind == .I64 {
					append(&parts, fmt.tprintf("(odinFormatI64ZeroPad %d (%s))", verb_pad, arg_s))
				} else if arg_t.kind == .I8 {
					append(&parts, fmt.tprintf("(odinFormatI64ZeroPad %d (i8ToI64 (%s)))", verb_pad, arg_s))
				} else {
					return "", Odin_Type{}, pos_err(aexpr.pos, "%s '%%0%dd' requires an i64/i8 argument (fail-closed)", label, verb_pad)
				}
			}
			ref_count[next_arg] += 1
			next_arg += 1
			i += verb_len
			continue
		}
		if c == '}' {
			if i + 1 < len(fmt_bytes) && fmt_bytes[i + 1] == '}' {
				append(&lit_buf, '}')
				i += 2
				continue
			}
			return "", Odin_Type{}, pos_err(args[0].pos, "%s unmatched '}' in format string", label)
		}
		if c == '{' {
			if i + 1 < len(fmt_bytes) && fmt_bytes[i + 1] == '{' {
				append(&lit_buf, '{')
				i += 2
				continue
			}
			if used_percent {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s '%%' format verbs are unsupported (fail-closed)", label)
			}
			used_brace = true
			j := i + 1
			idx := 0
			digits := 0
			for j < len(fmt_bytes) && fmt_bytes[j] >= '0' && fmt_bytes[j] <= '9' {
				if idx > 1000 { return "", Odin_Type{}, pos_err(args[0].pos, "%s placeholder index overflow", label) }
				idx = idx * 10 + int(fmt_bytes[j] - '0')
				digits += 1
				j += 1
			}
			is_hex16 := false
			if digits > 0 && j + 5 < len(fmt_bytes) &&
			   fmt_bytes[j] == ':' && fmt_bytes[j + 1] == '0' && fmt_bytes[j + 2] == '1' &&
			   fmt_bytes[j + 3] == '6' && fmt_bytes[j + 4] == 'x' && fmt_bytes[j + 5] == '}' {
				is_hex16 = true
				j += 5
			}
			if digits == 0 || j >= len(fmt_bytes) || fmt_bytes[j] != '}' {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s only supports plain positional {{0}}..{{k}} or {{k:016x}} placeholders", label)
			}
			if idx >= num_args {
				return "", Odin_Type{}, pos_err(args[0].pos, "%s placeholder index out of range", label)
			}
			if idx != next_arg || ref_count[idx] > 0 {
				is_in_order_once = false
			}
			flush_lit(&parts, &lit_buf)
			if !has_cached[idx] {
				if is_hex16 {
					arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, args[1 + idx], Odin_Type{kind = .U64})
					if arg_err != "" { return "", Odin_Type{}, arg_err }
					if arg_t.kind != .U64 {
						return "", Odin_Type{}, pos_err(args[1 + idx].pos, "%s {{:016x}} requires a u64 argument (fail-closed)", label)
					}
					cached_arg[idx] = fmt.tprintf("(odinU64ToHexLower16 (%s))", arg_s)
					cached_is_hex16[idx] = true
				} else {
					arg_expected := Odin_Type{kind = .STRING}
					if inferred, iok := infer_expr_type(ctx, pinfo, locals, args[1 + idx]); iok {
						arg_expected = inferred
					} else if bl, is_bl := ast.unparen_expr(args[1 + idx]).derived.(^ast.Basic_Lit); is_bl && bl.tok.kind == .Integer {
						arg_expected = Odin_Type{kind = .I64}
					}
					arg_s, arg_t, arg_err := translate_expr(ctx, pinfo, locals, args[1 + idx], arg_expected)
					if arg_err != "" { return "", Odin_Type{}, arg_err }
					if arg_t.kind == .STRING {
						cached_arg[idx] = arg_s
					} else if arg_t.kind == .I64 {
						cached_arg[idx] = fmt.tprintf("(odinFormatI64 (%s))", arg_s)
					} else {
						return "", Odin_Type{}, pos_err(args[1 + idx].pos, "%s only supports string or i64 arguments (fail-closed)", label)
					}
					cached_is_hex16[idx] = false
				}
				has_cached[idx] = true
			} else if cached_is_hex16[idx] != is_hex16 {
				return "", Odin_Type{}, pos_err(args[1 + idx].pos, "%s inconsistent placeholder format for same argument (fail-closed)", label)
			}
			append(&parts, cached_arg[idx])
			ref_count[idx] += 1
			next_arg += 1
			i = j + 1
			continue
		}
		append(&lit_buf, c)
		i += 1
	}
	for k in 0 ..< num_args {
		if ref_count[k] == 0 {
			return "", Odin_Type{}, pos_err(pos, "%s has unreferenced arguments (fail-closed)", label)
		}
		if !is_in_order_once && !is_pure_tprintf_arg(args[1 + k]) {
			return "", Odin_Type{}, pos_err(args[1 + k].pos, "%s repeated/reordered placeholders only support pure ident/literal/const arguments (fail-closed)", label)
		}
	}
	flush_lit(&parts, &lit_buf)
	if len(parts) == 0 {
		return "(#[] : OdinString)", Odin_Type{kind = .STRING}, ""
	}
	return fmt.tprintf("(← odinStringConcatenate (#[%s] : (OdinSlice OdinString)))", strings.join(parts[:], ", ")), Odin_Type{kind = .STRING}, ""
}

@(private)
translate_fmt_sbprintf_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if ctx.sep_heap {
		return pos_err(call.pos, "fmt.sbprintf is only supported in pure value mode (fail-closed)")
	}
	if len(call.args) < 2 {
		return pos_err(call.pos, "fmt.sbprintf expects at least 2 arguments (builder and format string)")
	}
	b_name := ""
	b_is_ptr := false
	arg0_u := ast.unparen_expr(call.args[0])
	if uarg, uok := arg0_u.derived.(^ast.Unary_Expr); uok && uarg.op.kind == .And {
		bid, bid_ok := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
		if !bid_ok {
			return pos_err(call.args[0].pos, "fmt.sbprintf first argument must be &ident or builder pointer")
		}
		li, lok := locals[bid.name]
		if !lok || !li.is_mut || li.type.kind != .STRING_BUILDER {
			return pos_err(call.args[0].pos, "fmt.sbprintf target '%s' must be a mutable strings.Builder local", bid.name)
		}
		b_name = bid.name
	} else if bid, bid_ok := arg0_u.derived.(^ast.Ident); bid_ok {
		li, lok := locals[bid.name]
		if !lok || !li.is_mut || li.type.kind != .PTR || li.type.elem == nil || li.type.elem.kind != .STRING_BUILDER {
			return pos_err(call.args[0].pos, "fmt.sbprintf target '%s' must be a mutable ^strings.Builder pointer", bid.name)
		}
		b_name = bid.name
		b_is_ptr = true
	} else {
		return pos_err(call.args[0].pos, "fmt.sbprintf first argument must be &builder or ^strings.Builder")
	}
	for a in call.args[1:] {
		if node_refs_ident(a, b_name) {
			return pos_err(a.pos, "fmt.sbprintf cannot alias builder target '%s' in format arguments (fail-closed)", b_name)
		}
	}
	fmt_lean, _, ferr := translate_fmt_format_args(ctx, pinfo, locals, call.pos, call.args[1:], false, "fmt.sbprintf")
	if ferr != "" { return ferr }
	bl := local_lean_name(locals, b_name)
	ftmp := next_tmp(ctx, "sbf")
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : OdinString := %s\n", ftmp, fmt_lean)
	if b_is_ptr {
		dtmp := next_tmp(ctx, "sb")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : OdinString := (← derefMut (%s))\n", dtmp, bl)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (some (%s ++ %s))\n", bl, dtmp, ftmp)
	} else {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := %s ++ %s\n", bl, bl, ftmp)
	}
	return ""
}

@(private)
translate_slice_sort_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if ctx.sep_heap {
		return pos_err(call.pos, "slice.sort is only supported in pure value mode (fail-closed)")
	}
	if len(call.args) != 1 {
		return pos_err(call.pos, "slice.sort expects exactly 1 argument (fail-closed)")
	}
	target_name := ""
	arg0 := ast.unparen_expr(call.args[0])
	if id, is_id := arg0.derived.(^ast.Ident); is_id {
		target_name = id.name
	} else if sl, is_sl := arg0.derived.(^ast.Slice_Expr); is_sl {
		if sl.interval.kind != .Colon || sl.low != nil || sl.high != nil {
			return pos_err(call.args[0].pos, "slice.sort only supports full slice v or v[:] (sub-slices unsupported, fail-closed)")
		}
		sid, is_sid := ast.unparen_expr(sl.expr).derived.(^ast.Ident)
		if !is_sid {
			return pos_err(call.args[0].pos, "slice.sort target must be a mutable local slice/dynamic array (fail-closed)")
		}
		target_name = sid.name
	} else {
		return pos_err(call.args[0].pos, "slice.sort target must be a mutable local slice/dynamic array (fail-closed)")
	}
	li, lok := locals[target_name]
	if !lok || !li.is_mut || is_proc_param(pinfo, target_name) || li.type.kind != .SLICE || !li.type.is_dyn || li.type.nullable || li.type.readonly_dyn || li.type.elem == nil {
		return pos_err(call.args[0].pos, "slice.sort target '%s' must be a mutable local [dynamic]T variable (fail-closed)", target_name)
	}
	lt_fn := ""
	#partial switch li.type.elem.kind {
	case .U8, .I8, .U16, .I16, .U32, .I32, .U64, .I64, .U128, .I128:
		lt_fn = "(fun a b => decide (a < b))"
	case .STRING:
		lt_fn = "(fun a b => odinStringCompare a b == (-1 : Int64))"
	case:
		return pos_err(call.args[0].pos, "slice.sort only supports strictly-ordered integer and string element types (fail-closed)")
	}
	vl := local_lean_name(locals, target_name)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := odinSliceSort %s (%s)\n", vl, lt_fn, vl)
	return ""
}

@(private)
translate_copy_call :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if len(call.args) != 2 {
		return pos_err(call.pos, "copy() expects 2 arguments")
	}
	dst_expr := call.args[0]
	src_expr := call.args[1]
	dst_un := ast.unparen_expr(dst_expr)
	// Special form: `copy(slice.reinterpret([]byte, out), src)` where `out` is a mutable `[]f32` local.
	if rcall, is_rcall := dst_un.derived.(^ast.Call_Expr); is_rcall && len(rcall.args) == 2 {
		if rsel, rsok := ast.unparen_expr(rcall.expr).derived.(^ast.Selector_Expr); rsok && rsel.field.name == "reinterpret" {
			if rpid, rpok := ast.unparen_expr(rsel.expr).derived.(^ast.Ident); rpok && rpid.name == "slice" {
				if ctx.sep_heap {
					return pos_err(dst_expr.pos, "copy(slice.reinterpret(...), ...) is only supported in pure value mode")
				}
				tt, terr := resolve_type_expr(ctx, pinfo.pkg, rcall.args[0])
				if terr != "" || tt.kind != .SLICE || tt.is_dyn || tt.nullable || tt.elem == nil || tt.elem.kind != .U8 {
					return pos_err(rcall.args[0].pos, "copy(slice.reinterpret(...)) only supports []byte/[]u8 target view (fail-closed)")
				}
				oid, o_ok := ast.unparen_expr(rcall.args[1]).derived.(^ast.Ident)
				if !o_ok {
					return pos_err(rcall.args[1].pos, "copy(slice.reinterpret([]byte, out)) destination must be a mutable []f32 local")
				}
				li, lok := locals[oid.name]
				if !lok || !li.is_mut || li.type.kind != .SLICE || li.type.nullable || li.type.elem == nil || li.type.elem.kind != .F32 {
					return pos_err(rcall.args[1].pos, "copy(slice.reinterpret([]byte, out)) destination must be a mutable []f32 local")
				}
				inferred, iok := infer_expr_type(ctx, pinfo, locals, src_expr)
				if !iok || !is_slice_u8_or_string(inferred) {
					return pos_err(src_expr.pos, "copy(slice.reinterpret([]byte, out), src) requires []u8 or string source")
				}
				src_lean, _, serr := translate_expr(ctx, pinfo, locals, src_expr, inferred)
				if serr != "" { return serr }
				tmp := next_tmp(ctx, "copy")
				out_lean := local_lean_name(locals, oid.name)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : (OdinSlice OdinFloat32) := (← sliceCopyIntoF32Reinterpret (%s) (%s))\n", tmp, out_lean, src_lean)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := %s\n", out_lean, tmp)
				return ""
			}
		}
	}
	buf_name := ""
	lo := ""
	hi := ""
	dst_slice_t := Odin_Type{}
	if id, is_id := dst_un.derived.(^ast.Ident); is_id {
		buf_name = id.name
		li, lok := locals[buf_name]
		if !lok || !li.is_mut || li.type.kind != .SLICE {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		dst_slice_t = li.type
		lo = "(0 : I64)"
		hi = fmt.tprintf("(← sliceLen (%s))", local_lean_name(locals, buf_name))
	} else if sl, is_slice := dst_un.derived.(^ast.Slice_Expr); is_slice {
		if sl.interval.kind != .Colon {
			return pos_err(dst_expr.pos, "copy() destination slice interval is unsupported")
		}
		base_id, base_ok := ast.unparen_expr(sl.expr).derived.(^ast.Ident)
		if !base_ok {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		buf_name = base_id.name
		li, lok := locals[buf_name]
		if !lok || !li.is_mut || li.type.kind != .SLICE {
			return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
		}
		dst_slice_t = li.type
		default_hi := fmt.tprintf("(← sliceLen (%s))", local_lean_name(locals, buf_name))
		b_lo, b_hi, bnd_err := translate_slice_bounds(ctx, pinfo, locals, sl.low, sl.high, default_hi)
		if bnd_err != "" { return bnd_err }
		lo, hi = b_lo, b_hi
	} else {
		return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
	}
	if dst_slice_t.elem == nil {
		return pos_err(dst_expr.pos, "copy() destination must be a mutable slice local")
	}
	inferred, iok := infer_expr_type(ctx, pinfo, locals, src_expr)
	if !iok {
		return pos_err(src_expr.pos, "cannot infer copy() source type")
	}
	src_ok := (inferred.kind == .SLICE && inferred.elem != nil && types_equal(dst_slice_t.elem^, inferred.elem^)) ||
		(inferred.kind == .STRING && dst_slice_t.elem^.kind == .U8)
	if !src_ok {
		return pos_err(src_expr.pos, "copy() source type mismatch")
	}
	src_lean, _, serr := translate_expr(ctx, pinfo, locals, src_expr, inferred)
	if serr != "" { return serr }
	tmp := next_tmp(ctx, "copy")
	buf_lean := local_lean_name(locals, buf_name)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "let %s : %s := (← sliceCopyInto (%s) (%s) (%s) (%s))\n", tmp, lean_type_name(dst_slice_t), buf_lean, lo, hi, src_lean)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := %s\n", buf_lean, tmp)
	return ""
}

@(private)
translate_append_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if len(call.args) < 2 {
		return pos_err(call.pos, "append requires at least 2 arguments (fail-closed)")
	}
	Append_Target_Kind :: enum { LOCAL_DYN, LOCAL_STRUCT_FIELD, PTR_DYN, PTR_STRUCT_FIELD }
	tkind: Append_Target_Kind
	var_lean := ""
	fld_lean := ""
	sinfo: Struct_Info
	elem_t: Odin_Type
	arg0_u := ast.unparen_expr(call.args[0])
	if uarg, uok := arg0_u.derived.(^ast.Unary_Expr); uok && uarg.op.kind == .And {
		target_u := ast.unparen_expr(uarg.expr)
		if vid, vid_ok := target_u.derived.(^ast.Ident); vid_ok {
			li, lok := locals[vid.name]
			if !lok || !li.is_mut || is_proc_param(pinfo, vid.name) || li.type.kind != .SLICE || !li.type.is_dyn || li.type.elem == nil {
				return pos_err(call.args[0].pos, "append target '%s' must be a mutable local [dynamic]T variable", vid.name)
			}
			tkind = .LOCAL_DYN
			var_lean = local_lean_name(locals, vid.name)
			elem_t = li.type.elem^
		} else if sel, sel_ok := target_u.derived.(^ast.Selector_Expr); sel_ok {
			sid, sid_ok := ast.unparen_expr(sel.expr).derived.(^ast.Ident)
			if !sid_ok {
				return pos_err(call.args[0].pos, "append struct target must be &local.field or &ptr.field (fail-closed)")
			}
			li, lok := locals[sid.name]
			struct_t := Odin_Type{}
			if lok && li.is_mut && !is_proc_param(pinfo, sid.name) && li.type.kind == .STRUCT {
				tkind = .LOCAL_STRUCT_FIELD
				struct_t = li.type
			} else if lok && li.is_mut && li.type.kind == .PTR && li.type.elem != nil && li.type.elem.kind == .STRUCT {
				tkind = .PTR_STRUCT_FIELD
				struct_t = li.type.elem^
			} else {
				return pos_err(call.args[0].pos, "append struct target '%s' must be a mutable local struct or struct pointer", sid.name)
			}
			si, sok := find_struct_info(ctx, struct_t)
			if !sok {
				return pos_err(call.args[0].pos, "missing struct info for append target '%s'", sid.name)
			}
			sinfo = si^
			fld_t := Odin_Type{}
			found := false
			for f in sinfo.fields {
				if f.name == sel.field.name { fld_t = f.type; found = true; break }
			}
			if !found || fld_t.kind != .SLICE || !fld_t.readonly_dyn || fld_t.elem == nil {
				return pos_err(call.args[0].pos, "append field '%s.%s' must be a [dynamic]T struct field", sid.name, sel.field.name)
			}
			var_lean = local_lean_name(locals, sid.name)
			fld_lean = lean_ident(sel.field.name)
			elem_t = fld_t.elem^
		} else {
			return pos_err(call.args[0].pos, "unsupported append target (only &local, &local.field, ptr, or &ptr.field supported)")
		}
	} else if pid, pid_ok := arg0_u.derived.(^ast.Ident); pid_ok {
		li, lok := locals[pid.name]
		if !lok || !li.is_mut || li.type.kind != .PTR || li.type.elem == nil || li.type.elem.kind != .SLICE || !li.type.elem.is_dyn || li.type.elem.elem == nil {
			return pos_err(call.args[0].pos, "append pointer target '%s' must be a mutable ^[dynamic]T pointer", pid.name)
		}
		tkind = .PTR_DYN
		var_lean = local_lean_name(locals, pid.name)
		elem_t = li.type.elem.elem^
	} else {
		return pos_err(call.args[0].pos, "append first argument must be &target or ^[dynamic]T pointer (fail-closed)")
	}

	extract_spread_expr :: proc(a: ^ast.Expr) -> (^ast.Expr, bool) {
		ua := ast.unparen_expr(a)
		if ell, is_ell := ua.derived.(^ast.Ellipsis); is_ell && ell.expr != nil { return ell.expr, true }
		if vu, vu_ok := ua.derived.(^ast.Unary_Expr); vu_ok && vu.op.kind == .Ellipsis && vu.expr != nil { return vu.expr, true }
		return nil, false
	}
	has_spread := call.ellipsis.kind != .Invalid
	if !has_spread {
		for a in call.args[1:] {
			if _, sok := extract_spread_expr(a); sok { has_spread = true; break }
		}
	}
	if has_spread {
		if len(call.args) != 2 {
			return pos_err(call.pos, "append spread '..slice' only supports 2-argument form (fail-closed)")
		}
		spread_inner := call.args[1]
		if si, sok := extract_spread_expr(call.args[1]); sok { spread_inner = si }
		exp_slice := make_slice_type(elem_t)
		vs, vt, verr := translate_expr(ctx, pinfo, locals, spread_inner, exp_slice)
		if verr != "" { return verr }
		if vt.kind != .SLICE || vt.nullable || vt.elem == nil || !types_equal(vt.elem^, elem_t) {
			return pos_err(call.args[1].pos, "append spread '..slice' requires a non-nullable slice with matching element type (fail-closed)")
		}
		switch tkind {
		case .LOCAL_DYN:
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := ((%s) ++ (%s))\n", var_lean, var_lean, vs)
		case .LOCAL_STRUCT_FIELD:
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := (%c %s with %s := (((%s).%s) ++ (%s)) } : %s)\n", var_lean, '{', var_lean, fld_lean, var_lean, fld_lean, vs, sinfo.lean_name)
		case .PTR_DYN:
			vtmp := next_tmp(ctx, "appv")
			dtmp := next_tmp(ctx, "appd")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (%s)\n", vtmp, lean_type_name(exp_slice), vs)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, lean_type_name(exp_slice), var_lean)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := (some (((%s) ++ (%s))))\n", var_lean, dtmp, vtmp)
		case .PTR_STRUCT_FIELD:
			vtmp := next_tmp(ctx, "appv")
			dtmp := next_tmp(ctx, "appd")
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (%s)\n", vtmp, lean_type_name(exp_slice), vs)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, sinfo.lean_name, var_lean)
			write_indent(sb, indent)
			fmt.sbprintf(sb, "%s := (some ((%c %s with %s := (((%s).%s) ++ (%s)) } : %s)))\n", var_lean, '{', dtmp, fld_lean, dtmp, fld_lean, vtmp, sinfo.lean_name)
		}
		return ""
	}

	val_strs := make([dynamic]string, 0, len(call.args) - 1)
	for a in call.args[1:] {
		vs, vt, verr := translate_expr(ctx, pinfo, locals, a, elem_t)
		if verr != "" { return verr }
		if !types_equal(vt, elem_t) {
			return pos_err(a.pos, "append element type mismatch")
		}
		append(&val_strs, vs)
	}
	if len(val_strs) == 1 && tkind == .LOCAL_DYN {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (%s).push (%s)\n", var_lean, var_lean, val_strs[0])
		return ""
	}
	if len(val_strs) == 1 && tkind == .LOCAL_STRUCT_FIELD {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (%c %s with %s := ((%s).%s).push (%s) } : %s)\n", var_lean, '{', var_lean, fld_lean, var_lean, fld_lean, val_strs[0], sinfo.lean_name)
		return ""
	}
	el_lean_t := lean_type_name(elem_t)
	val_tmps := make([dynamic]string, 0, len(val_strs))
	for vs in val_strs {
		vt := next_tmp(ctx, "appv")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (%s)\n", vt, el_lean_t, vs)
		append(&val_tmps, vt)
	}
	chain_pushes :: proc(base: string, tmps: []string) -> string {
		cur := base
		for t in tmps { cur = fmt.tprintf("(%s).push (%s)", cur, t) }
		return cur
	}
	switch tkind {
	case .LOCAL_DYN:
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := %s\n", var_lean, chain_pushes(var_lean, val_tmps[:]))
	case .LOCAL_STRUCT_FIELD:
		base := fmt.tprintf("(%s).%s", var_lean, fld_lean)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (%c %s with %s := %s } : %s)\n", var_lean, '{', var_lean, fld_lean, chain_pushes(base, val_tmps[:]), sinfo.lean_name)
	case .PTR_DYN:
		slice_lean_t := lean_type_name(make_slice_type(elem_t))
		dtmp := next_tmp(ctx, "appd")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, slice_lean_t, var_lean)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (some (%s))\n", var_lean, chain_pushes(dtmp, val_tmps[:]))
	case .PTR_STRUCT_FIELD:
		dtmp := next_tmp(ctx, "appd")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : %s := (← derefMut (%s))\n", dtmp, sinfo.lean_name, var_lean)
		base := fmt.tprintf("(%s).%s", dtmp, fld_lean)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (some ((%c %s with %s := %s } : %s)))\n", var_lean, '{', dtmp, fld_lean, chain_pushes(base, val_tmps[:]), sinfo.lean_name)
	}
	return ""
}

@(private)
translate_strings_write_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	fn: string,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	b_name := ""
	b_is_ptr := false
	arg0_u := ast.unparen_expr(call.args[0])
	if uarg, uok := arg0_u.derived.(^ast.Unary_Expr); uok && uarg.op.kind == .And {
		bid, bid_ok := ast.unparen_expr(uarg.expr).derived.(^ast.Ident)
		if !bid_ok {
			return pos_err(call.args[0].pos, "strings.%s first argument must be &ident or builder pointer", fn)
		}
		li, lok := locals[bid.name]
		if !lok || !li.is_mut || li.type.kind != .STRING_BUILDER {
			return pos_err(call.args[0].pos, "strings.%s target '%s' must be a mutable strings.Builder local", fn, bid.name)
		}
		b_name = bid.name
	} else if bid, bid_ok := arg0_u.derived.(^ast.Ident); bid_ok {
		li, lok := locals[bid.name]
		if !lok || !li.is_mut || li.type.kind != .PTR || li.type.elem == nil || li.type.elem.kind != .STRING_BUILDER {
			return pos_err(call.args[0].pos, "strings.%s target '%s' must be a mutable ^strings.Builder pointer", fn, bid.name)
		}
		b_name = bid.name
		b_is_ptr = true
	} else {
		return pos_err(call.args[0].pos, "strings.%s first argument must be &builder or ^strings.Builder", fn)
	}
	bl := local_lean_name(locals, b_name)
	suffix := ""
	switch fn {
	case "write_byte":
		vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .U8})
		if verr != "" { return verr }
		if vt.kind != .U8 { return pos_err(call.args[1].pos, "strings.write_byte value must have type u8") }
		suffix = fmt.tprintf(".push (%s)", vs)
	case "write_i64":
		vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .I64})
		if verr != "" { return verr }
		if vt.kind != .I64 { return pos_err(call.args[1].pos, "strings.write_i64 value must have type i64/int") }
		suffix = fmt.tprintf(" ++ (odinFormatI64 (%s))", vs)
	case "write_bytes":
		vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], make_slice_type(Odin_Type{kind = .U8}))
		if verr != "" { return verr }
		if !is_slice_u8_or_string(vt) { return pos_err(call.args[1].pos, "strings.write_bytes value must have type []u8") }
		suffix = fmt.tprintf(" ++ (%s)", vs)
	case:
		vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], Odin_Type{kind = .STRING})
		if verr != "" { return verr }
		if vt.kind != .STRING { return pos_err(call.args[1].pos, "strings.write_string value must have type string") }
		suffix = fmt.tprintf(" ++ (%s)", vs)
	}
	if b_is_ptr {
		dtmp := next_tmp(ctx, "sb")
		write_indent(sb, indent)
		fmt.sbprintf(sb, "let %s : OdinString := (← derefMut (%s))\n", dtmp, bl)
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := (some (%s%s))\n", bl, dtmp, suffix)
	} else {
		write_indent(sb, indent)
		fmt.sbprintf(sb, "%s := %s%s\n", bl, bl, suffix)
	}
	return ""
}

@(private)
translate_endian_put_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	fn: string,
	pos: tokenizer.Pos,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	is_u64 := fn == "unchecked_put_u64le"
	is_be := fn == "unchecked_put_u32be"
	val_t := Odin_Type{kind = is_u64 ? .U64 : .U32}
	nbytes := is_u64 ? 8 : 4
	vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[1], val_t)
	if verr != "" { return verr }
	if vt.kind != val_t.kind {
		return pos_err(call.args[1].pos, "endian.%s value type mismatch", fn)
	}
	dst_u := ast.unparen_expr(call.args[0])
	if sl, is_sl := dst_u.derived.(^ast.Slice_Expr); is_sl && sl.interval.kind == .Colon {
		if sl.high != nil {
			lo_c := 0
			if sl.low != nil {
				v, ok := eval_const_len(ctx, pinfo.pkg, sl.low)
				if !ok {
					return pos_err(sl.pos, "unsupported non-constant slice bounds in endian.%s", fn)
				}
				lo_c = v
			}
			hi_c, hok := eval_const_len(ctx, pinfo.pkg, sl.high)
			if !hok || hi_c < lo_c || hi_c - lo_c != nbytes {
				return pos_err(sl.pos, "unsupported or out-of-bounds slice high bound in endian.%s", fn)
			}
		}
		lo := "(0 : I64)"
		if sl.low != nil {
			ls, _, lerr := translate_expr(ctx, pinfo, locals, sl.low, Odin_Type{kind = .I64})
			if lerr != "" { return lerr }
			lo = ls
		}
		if ctx.sep_heap && !is_be {
			bs, bt, berr := translate_expr(ctx, pinfo, locals, sl.expr, Odin_Type{})
			if berr == "" && bt.kind == .HEAP_ARR_PTR && bt.elem != nil && bt.elem.kind == .U8 {
				wfn := is_u64 ? "writeU64LE" : "writeU32LE"
				ltmp := next_tmp(ctx, "off")
				ptmp := next_tmp(ctx, "ptr")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : I64 := %s\n", ltmp, lo)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "if (%s < (0 : I64) || (%s + (%d : I64)) > (%d : I64)) then do\n", ltmp, ltmp, nbytes, bt.arr_len)
				write_indent(sb, indent + 2)
				strings.write_string(sb, "let _ ← (Result.ub \"unchecked_put out of bounds\" : Result PUnit)\n")
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : Ptr := (← ptrAdd (%s) (%s))\n", ptmp, bs, ltmp)
				emit_heap_step(ctx, sb, indent, "hst", fmt.tprintf("%s h (%s) (%s)", wfn, ptmp, vs))
				return ""
			}
		}
		if sid, is_sid := ast.unparen_expr(sl.expr).derived.(^ast.Ident); is_sid {
			if li, lok := locals[sid.name]; lok && li.is_mut && li.type.kind == .SLICE && li.type.elem != nil && li.type.elem.kind == .U8 {
				sfn := is_u64 ? "sliceStoreU64LE" : (is_be ? "sliceStoreU32BE" : "sliceStoreU32LE")
				off_expr := lo
				if sid.name == pinfo.mut_param_name && pinfo.mut_slice_off_var != "" {
					off_expr = fmt.tprintf("(%s + %s)", pinfo.mut_slice_off_var, lo)
				}
				stmp := next_tmp(ctx, "sst")
				sl_name := local_lean_name(locals, sid.name)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "let %s : (OdinSlice U8) := (← %s (%s) (%s) (%s))\n", stmp, sfn, sl_name, off_expr, vs)
				write_indent(sb, indent)
				fmt.sbprintf(sb, "%s := %s\n", sl_name, stmp)
				return ""
			}
		}
	}
	return pos_err(pos, "unsupported endian.%s destination", fn)
}

@(private)
endian_order_is_little :: proc(expr: ^ast.Expr) -> bool {
	e := ast.unparen_expr(expr)
	if isel, is_isel := e.derived.(^ast.Implicit_Selector_Expr); is_isel {
		return isel.field.name == "Little"
	}
	if sel, is_sel := e.derived.(^ast.Selector_Expr); is_sel && sel.field.name == "Little" {
		if bid, bok := ast.unparen_expr(sel.expr).derived.(^ast.Ident); bok && bid.name == "Byte_Order" {
			return true
		}
		if bsel, bsok := ast.unparen_expr(sel.expr).derived.(^ast.Selector_Expr); bsok && bsel.field.name == "Byte_Order" {
			if pid, pok := ast.unparen_expr(bsel.expr).derived.(^ast.Ident); pok && pid.name == "endian" {
				return true
			}
		}
	}
	return false
}

@(private)
translate_endian_checked_put_stmt :: proc(
	ctx: ^Capture_Ctx,
	pinfo: ^Proc_Info,
	locals: ^map[string]Local_Info,
	call: ^ast.Call_Expr,
	fn: string,
	pos: tokenizer.Pos,
	indent: int,
	sb: ^strings.Builder,
) -> string {
	if ctx.sep_heap {
		return pos_err(pos, "endian.%s is only supported in pure value mode (fail-closed)", fn)
	}
	if !endian_order_is_little(call.args[1]) {
		return pos_err(call.args[1].pos, "endian.%s only supports .Little byte order (fail-closed)", fn)
	}
	val_t := Odin_Type{}
	lean_fn := ""
	switch fn {
	case "put_i32":
		val_t = Odin_Type{kind = .I32}
		lean_fn = "endianPutI32LE"
	case "put_i64":
		val_t = Odin_Type{kind = .I64}
		lean_fn = "endianPutI64LE"
	case "put_f64":
		val_t = Odin_Type{kind = .F64}
		lean_fn = "endianPutF64LE"
		pinfo.uses_f64 = true
	case:
		return pos_err(pos, "unsupported endian.%s", fn)
	}
	vs, vt, verr := translate_expr(ctx, pinfo, locals, call.args[2], val_t)
	if verr != "" { return verr }
	if vt.kind != val_t.kind {
		return pos_err(call.args[2].pos, "endian.%s value type mismatch", fn)
	}
	dst_u := ast.unparen_expr(call.args[0])
	sid, is_sid := dst_u.derived.(^ast.Ident)
	if !is_sid {
		return pos_err(call.args[0].pos, "endian.%s destination must be a mutable []u8 local (fail-closed)", fn)
	}
	li, lok := locals[sid.name]
	if !lok || !li.is_mut || li.type.kind != .SLICE || li.type.nullable || li.type.elem == nil || li.type.elem.kind != .U8 {
		return pos_err(call.args[0].pos, "endian.%s destination '%s' must be a mutable []u8 local", fn, sid.name)
	}
	if sid.name == pinfo.mut_param_name && pinfo.mut_slice_off_var != "" {
		return pos_err(pos, "unsupported use of re-sliced mutable slice '%s' in endian.%s", sid.name, fn)
	}
	sl_name := local_lean_name(locals, sid.name)
	write_indent(sb, indent)
	fmt.sbprintf(sb, "%s := (%s (%s) (%s)).1\n", sl_name, lean_fn, sl_name, vs)
	return ""
}
