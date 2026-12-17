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
	F64,
	STRING,
	STRING_BUILDER,
	ENUM,
	STRUCT,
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
	is_heap_struct: bool,
	ast_type:       ^ast.Struct_Type,
	resolved:       bool,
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

Local_Info :: struct {
	type:      Odin_Type,
	is_mut:    bool,
	lean_name: string,
}

Capture_Ctx :: struct {
	sep_heap:              bool,
	certify_ir:            bool,
	total_folds:           bool,
	primary_pkg_name:      string,
	sources:               [dynamic]Parsed_Source,
	enums:                 map[Sym_Key]^Enum_Info,
	structs:               map[Sym_Key]^Struct_Info,
	consts:                map[Sym_Key]^Const_Info,
	type_defs:             map[Sym_Key]^ast.Expr,
	ro_arrays:             map[Sym_Key]^Ro_Array_Info,
	ro_structs:            map[Sym_Key]^Ro_Struct_Info,
	enum_tables:               map[Sym_Key]^Enum_Table_Info,
	ro_string_globals:         map[Sym_Key]^Ro_String_Global_Info,
	aliases:                   map[Sym_Key]Alias_Info,
	procs:                     map[Sym_Key]^Proc_Info,
	ordered_enums:             [dynamic]^Enum_Info,
	ordered_structs:           [dynamic]^Struct_Info,
	ordered_consts:            [dynamic]^Const_Info,
	ordered_ro_arrays:         [dynamic]^Ro_Array_Info,
	ordered_enum_tables:       [dynamic]^Enum_Table_Info,
	ordered_ro_string_globals: [dynamic]^Ro_String_Global_Info,
	ordered_procs:             [dynamic]^Proc_Info,
	visited_enums:             map[Sym_Key]bool,
	visiting_structs:          map[Sym_Key]bool,
	visited_structs:           map[Sym_Key]bool,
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
	tmp_counter:           int,
}
