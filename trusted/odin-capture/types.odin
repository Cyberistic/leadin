package odin_capture

import "core:odin/ast"

Extra_Source :: struct {
	alias: string,
	path:  string,
}

Capture_Request :: struct {
	source_path:   string,
	extra_sources: []Extra_Source,
	procs:         []string,
	mono_args:     []string,
	module_name:   string,
	sep_heap:      bool,
	certify_ir:    bool,
	total_folds:   bool,
}

Source_Hash :: struct {
	path:   string,
	sha256: string,
}

Capture_Result :: struct {
	lean_source:           string,
	source_hashes:         []Source_Hash,
	captured_procs:        []string,
	captured_types:        []string,
	no_bounds_check_sites: []string,
	fuel_bounded_procs:    []string,
	inline_specs:          []string,
	opaque_f64_used:       bool,
	heap_profile:          string,
	ir_certified_procs:    []string,
}

Type_Kind :: enum {
	INVALID,
	BOOL,
	U8,
	I8,
	U16,
	I16,
	I32,
	U32,
	I64,
	U64,
	I128,
	U128,
	F32,
	F64,
	STRING,
	CSTRING,
	STRING_BUILDER,
	ENUM,
	STRUCT,
	UNION,
	ARRAY,
	SLICE,
	PTR,
	RAWPTR,
	HEAP_ARR_PTR,
	HEAP_STRUCT_PTR,
	HEAP_BYTE_SLICE,
	HEAP_SCALAR_PTR,
	HEAP_I64_SLICE,
	SEP_HEAP,
	TUPLE,
	OPAQUE,
	ENUM_TABLE,
}

Odin_Type :: struct {
	kind:     Type_Kind,
	name:     string, // Lean type name for ENUM / STRUCT / HEAP_STRUCT_PTR
	pkg:      string,
	elem:     ^Odin_Type,
	arr_len:  int,
	elems:        []Odin_Type,
	nullable:     bool,
	readonly_dyn: bool,
	is_dyn:       bool,
	is_recursive: bool,
}

Enum_Info :: struct {
	pkg:          string,
	odin_name:    string,
	lean_name:    string,
	variants:     []string,
	is_backed:    bool,
	backing_type: Odin_Type,
	variant_vals: []i64,
	backed_err:   string,
	ast_type:     ^ast.Enum_Type,
}

Struct_Field :: struct {
	name: string,
	type: Odin_Type,
}

Struct_Info :: struct {
	pkg:            string,
	odin_name:      string,
	lean_name:      string,
	fields:         []Struct_Field,
	has_f64:        bool,
	has_opaque:     bool,
	has_ro_ptr:     bool,
	is_heap_struct:     bool,
	is_recursive:       bool,
	self_ref_field_idx: int,
	ast_type:           ^ast.Struct_Type,
	resolved:       bool,
}

Union_Variant :: struct {
	ctor_name: string,
	type:      Odin_Type,
}

Union_Info :: struct {
	pkg:        string,
	odin_name:  string,
	lean_name:  string,
	variants:   []Union_Variant,
	has_f64:    bool,
	has_opaque: bool,
	ast_type:   ^ast.Union_Type,
	resolved:   bool,
}

Const_Info :: struct {
	pkg:       string,
	odin_name: string,
	lean_name: string,
	type:      Odin_Type,
	val_u64:   u64,
	val_i64:   i64,
	has_i64:   bool,
	has_u64:   bool,
	is_string: bool,
	enum_variant: string,
	expr:      ^ast.Expr,
	resolved:  bool,
}

Alias_Info :: struct {
	target_pkg:  string,
	target_name: string,
}

Ro_Array_Info :: struct {
	pkg:       string,
	odin_name: string,
	lean_name: string,
	type:      Odin_Type,
	vals:      []u64,
	zero_init: bool,
}

Ro_Struct_Field :: struct {
	name: string,
	vals: []u64,
}

Ro_Struct_Info :: struct {
	pkg:         string,
	odin_name:   string,
	lean_name:   string,
	struct_type: Odin_Type,
	fields:      []Ro_Struct_Field,
}

Enum_Table_Info :: struct {
	pkg:        string,
	odin_name:  string,
	lean_name:  string,
	outer_enum: ^Enum_Info,
	inner_enum: ^Enum_Info, // nil for 1D [E]string, non-nil for 2D [E1][E2]string
	type:       Odin_Type,
	vals_1d:    []string,   // Lean OdinString literals per outer variant (1D)
	vals_2d:    [][]string, // Lean OdinString literals [outer][inner] (2D)
	comp_lit:   ^ast.Comp_Lit,
}

Ro_String_Global_Info :: struct {
	pkg:       string,
	odin_name: string,
	lean_name: string,
	type:      Odin_Type, // .STRING or .SLICE of .STRING
	lean_val:  string,
	init_expr: ^ast.Expr,
}

Proc_Param :: struct {
	name:         string,
	type:         Odin_Type,
	default_nil:  bool,
	default_expr: ^ast.Expr,
	is_variadic:  bool,
}

Proc_Info :: struct {
	pkg:                string,
	odin_name:          string,
	lean_name:          string,
	file_path:          string,
	params:                     []Proc_Param,
	mono_param_indices:         []int,
	mono_param_names:           []string,
	erased_alloc_param_indices: []int,
	erased_alloc_param_names:   []string,
	ret_type:           Odin_Type,
	orig_ret_type:      Odin_Type,
	is_void:            bool,
	mut_param_name:     string,
	mut_param_idx:      int,
	mut_param_type:     Odin_Type,
	mut_slice_off_var:  string,
	named_ret_names:    []string,
	named_ret_types:    []Odin_Type,
	needs_fuel:         bool,
	is_self_recursive:  bool,
	uses_heap:          bool,
	mutates_heap:       bool,
	uses_stack_alloc:   bool,
	stack_slots:        int,
	slot_guards:        map[int]string,
	cur_guard:          string,
	defers:             [dynamic]^ast.Stmt,
	ro_ptrs:            map[Sym_Key]string,
	ro_struct_ptrs:     map[Sym_Key]string,
	uses_f64:           bool,
	lit:                ^ast.Proc_Lit,
	body_lean:             string,
	ir_lean:               string,
	inline_spec_defs:      [dynamic]string,
	local_procs:           map[string]^ast.Proc_Lit,
	local_pure_procs:      map[string]^Proc_Info,
	emitted_mut_locals:    map[string]bool,
	inlining_procs:        map[string]bool,
	local_inline_ret_expr: string,
	cur_loop_post:         ^ast.Stmt,
	loop_labels:           [dynamic]Loop_Label_Info,
}

Loop_Label_Info :: struct {
	label:   string,
	brk_var: string,
	depth:   int,
}

Parsed_Source :: struct {
	pkg_alias: string,
	path:      string,
	sha256:    string,
	file:      ^ast.File,
}

Sym_Key :: struct {
	pkg:  string,
	name: string,
}

Struct_Field_Key :: struct {
	struct_key: Sym_Key,
	field:      string,
}

Local_Info :: struct {
	type:               Odin_Type,
	is_mut:             bool,
	lean_name:          string,
	owned_slice:        bool,
	ro_addr:            bool,
	fresh_local_struct: bool,
}

Capture_Ctx :: struct {
	sep_heap:              bool,
	certify_ir:            bool,
	total_folds:           bool,
	primary_pkg_name:      string,
	sources:               [dynamic]Parsed_Source,
	enums:                 map[Sym_Key]^Enum_Info,
	structs:               map[Sym_Key]^Struct_Info,
	unions:                map[Sym_Key]^Union_Info,
	consts:                map[Sym_Key]^Const_Info,
	type_defs:             map[Sym_Key]^ast.Expr,
	ro_arrays:             map[Sym_Key]^Ro_Array_Info,
	ro_structs:            map[Sym_Key]^Ro_Struct_Info,
	enum_tables:               map[Sym_Key]^Enum_Table_Info,
	ro_string_globals:         map[Sym_Key]^Ro_String_Global_Info,
	aliases:                   map[Sym_Key]Alias_Info,
	procs:                     map[Sym_Key]^Proc_Info,
	proc_groups:               map[Sym_Key]^ast.Proc_Group,
	ordered_enums:             [dynamic]^Enum_Info,
	ordered_structs:           [dynamic]^Struct_Info,
	ordered_unions:            [dynamic]^Union_Info,
	ordered_consts:            [dynamic]^Const_Info,
	ordered_ro_arrays:         [dynamic]^Ro_Array_Info,
	ordered_enum_tables:       [dynamic]^Enum_Table_Info,
	ordered_ro_string_globals: [dynamic]^Ro_String_Global_Info,
	ordered_procs:             [dynamic]^Proc_Info,
	visited_enums:             map[Sym_Key]bool,
	visiting_structs:          map[Sym_Key]bool,
	visited_structs:           map[Sym_Key]bool,
	visiting_unions:           map[Sym_Key]bool,
	visited_unions:            map[Sym_Key]bool,
	visited_consts:            map[Sym_Key]bool,
	visited_ro_arrays:         map[Sym_Key]bool,
	visited_ro_structs:        map[Sym_Key]bool,
	visited_enum_tables:       map[Sym_Key]bool,
	visited_ro_string_globals: map[Sym_Key]bool,
	visiting_procs:        map[Sym_Key]bool,
	visited_procs:         map[Sym_Key]bool,
	no_bounds_check_sites: [dynamic]string,
	mono_types:            map[string]Odin_Type,
	mono_type_names:       map[string]string,
	mono_deferred:         map[string]string,
	mono_bools:            map[string]bool,
	inline_specs:          [dynamic]string,
	reachable_read_fields: map[Struct_Field_Key]bool,
	tmp_counter:           int,
}

@(private)
make_pair_type :: proc(a, b: Odin_Type) -> Odin_Type {
	elems := make([]Odin_Type, 2)
	elems[0] = a
	elems[1] = b
	return Odin_Type{kind = .TUPLE, elems = elems}
}

@(private)
make_tuple_type :: proc(ts: ..Odin_Type) -> Odin_Type {
	elems := make([]Odin_Type, len(ts))
	for t, i in ts { elems[i] = t }
	return Odin_Type{kind = .TUPLE, elems = elems}
}

@(private)
make_slice_type :: proc(elem: Odin_Type, is_dyn := false) -> Odin_Type {
	ep := new(Odin_Type)
	ep^ = elem
	return Odin_Type{kind = .SLICE, elem = ep, is_dyn = is_dyn}
}

@(private)
scalar_int_kind_by_name :: proc(name: string) -> (Type_Kind, bool) {
	switch name {
	case "u8", "byte":  return .U8, true
	case "i8":          return .I8, true
	case "u16":         return .U16, true
	case "i16":         return .I16, true
	case "i32":         return .I32, true
	case "u32":         return .U32, true
	case "i64", "int":  return .I64, true
	case "u64", "uint": return .U64, true
	case "i128":        return .I128, true
	case "u128":        return .U128, true
	}
	return .INVALID, false
}

@(private)
builtin_type_by_name :: proc(name: string) -> (Odin_Type, bool) {
	if kt, ok := scalar_int_kind_by_name(name); ok {
		return Odin_Type{kind = kt}, true
	}
	switch name {
	case "bool":   return Odin_Type{kind = .BOOL}, true
	case "rune":   return Odin_Type{kind = .I32}, true
	case "f32":     return Odin_Type{kind = .F32}, true
	case "f64":     return Odin_Type{kind = .F64}, true
	case "string":  return Odin_Type{kind = .STRING}, true
	case "cstring": return Odin_Type{kind = .CSTRING}, true
	}
	return Odin_Type{}, false
}

@(private)
is_int_kind :: proc(k: Type_Kind) -> bool {
	return k == .U8 || k == .I8 || k == .U16 || k == .I16 || k == .I32 || k == .U32 || k == .I64 || k == .U64 || k == .I128 || k == .U128
}

@(private)
types_equal :: proc(a, b: Odin_Type) -> bool {
	if a.kind != b.kind { return false }
	switch a.kind {
	case .ENUM, .STRUCT, .UNION:
		return a.name == b.name
	case .HEAP_STRUCT_PTR:
		return a.name == b.name && a.nullable == b.nullable
	case .HEAP_I64_SLICE:
		return a.nullable == b.nullable
	case .ARRAY, .HEAP_ARR_PTR:
		return a.arr_len == b.arr_len && a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .SLICE, .PTR, .HEAP_SCALAR_PTR:
		return a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .ENUM_TABLE:
		return a.name == b.name && a.elem != nil && b.elem != nil && types_equal(a.elem^, b.elem^)
	case .TUPLE:
		if len(a.elems) != len(b.elems) { return false }
		for i in 0 ..< len(a.elems) {
			if !types_equal(a.elems[i], b.elems[i]) { return false }
		}
		return true
	case .INVALID, .BOOL, .U8, .I8, .U16, .I16, .I32, .U32, .I64, .U64, .I128, .U128, .F32, .F64, .STRING, .CSTRING, .STRING_BUILDER, .RAWPTR, .HEAP_BYTE_SLICE, .SEP_HEAP, .OPAQUE:
		return true
	}
	return false
}

@(private)
type_contains_kind :: proc(ctx: ^Capture_Ctx, t: Odin_Type, target: Type_Kind) -> bool {
	if t.kind == target { return true }
	#partial switch t.kind {
	case .ARRAY, .SLICE, .PTR:
		return t.elem != nil && type_contains_kind(ctx, t.elem^, target)
	case .STRUCT:
		sinfo, ok := ctx.structs[Sym_Key{pkg = t.pkg, name = t.name}]
		if !ok {
			for s in ctx.ordered_structs {
				if s.lean_name == t.name { sinfo = s; ok = true; break }
			}
		}
		if !ok { return false }
		return target == .F64 ? sinfo.has_f64 : sinfo.has_opaque
	case .UNION:
		uinfo, ok := ctx.unions[Sym_Key{pkg = t.pkg, name = t.name}]
		if !ok {
			for u in ctx.ordered_unions {
				if u.lean_name == t.name { uinfo = u; ok = true; break }
			}
		}
		if !ok { return false }
		return target == .F64 ? uinfo.has_f64 : uinfo.has_opaque
	case .TUPLE:
		for e in t.elems {
			if type_contains_kind(ctx, e, target) { return true }
		}
	}
	return false
}

@(private)
type_contains_f64 :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	return type_contains_kind(ctx, t, .F64)
}

@(private)
type_contains_opaque :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	return type_contains_kind(ctx, t, .OPAQUE)
}

@(private)
type_contains_ro_ptr :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> bool {
	#partial switch t.kind {
	case .STRUCT:
		if sinfo, ok := find_struct_info(ctx, t); ok {
			return sinfo.has_ro_ptr
		}
	case .ARRAY, .SLICE, .PTR:
		return t.elem != nil && type_contains_ro_ptr(ctx, t.elem^)
	case .UNION:
		for u in ctx.ordered_unions {
			if u.lean_name == t.name {
				for v in u.variants {
					if type_contains_ro_ptr(ctx, v.type) { return true }
				}
				return false
			}
		}
	case .TUPLE:
		for e in t.elems {
			if type_contains_ro_ptr(ctx, e) { return true }
		}
	}
	return false
}

@(private)
find_struct_info :: proc(ctx: ^Capture_Ctx, t: Odin_Type) -> (^Struct_Info, bool) {
	if t.kind != .STRUCT && t.kind != .HEAP_STRUCT_PTR { return nil, false }
	for sinfo in ctx.ordered_structs {
		if sinfo.lean_name == t.name { return sinfo, true }
	}
	for _, sinfo in ctx.structs {
		if sinfo.resolved && sinfo.lean_name == t.name { return sinfo, true }
	}
	return nil, false
}

@(private)
find_enum_by_lean :: proc(ctx: ^Capture_Ctx, lean_name: string) -> (^Enum_Info, bool) {
	for e in ctx.ordered_enums {
		if e.lean_name == lean_name { return e, true }
	}
	for _, e in ctx.enums {
		if e.lean_name == lean_name && len(e.variants) > 0 { return e, true }
	}
	return nil, false
}
