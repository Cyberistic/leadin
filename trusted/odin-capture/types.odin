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
	module_name:   string,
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
}

Type_Kind :: enum {
	INVALID,
	BOOL,
	U8,
	I32,
	U32,
	I64,
	U64,
	F64,
	ENUM,
}

Odin_Type :: struct {
	kind: Type_Kind,
	name: string, // Lean type name for ENUM
	pkg:  string,
}

Enum_Info :: struct {
	pkg:      string,
	odin_name: string,
	lean_name: string,
	variants: []string,
}

Const_Info :: struct {
	pkg:       string,
	odin_name: string,
	lean_name: string,
	type:      Odin_Type,
	val_text:  string,
}

Proc_Param :: struct {
	name: string,
	type: Odin_Type,
}

Proc_Info :: struct {
	pkg:      string,
	odin_name: string,
	lean_name: string,
	file_path: string,
	params:   []Proc_Param,
	ret_type: Odin_Type,
	lit:      ^ast.Proc_Lit,
	body_lean: string,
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

Env_Frame :: struct {
	vars: map[string]Odin_Type,
}

Capture_Ctx :: struct {
	sources:               [dynamic]Parsed_Source,
	enums:                 map[Sym_Key]^Enum_Info,
	consts:                map[Sym_Key]^Const_Info,
	procs:                 map[Sym_Key]^Proc_Info,
	ordered_enums:         [dynamic]^Enum_Info,
	ordered_consts:        [dynamic]^Const_Info,
	ordered_procs:         [dynamic]^Proc_Info,
	visited_enums:         map[Sym_Key]bool,
	visited_consts:        map[Sym_Key]bool,
	visiting_procs:        map[Sym_Key]bool,
	visited_procs:         map[Sym_Key]bool,
	no_bounds_check_sites: [dynamic]string,
}
