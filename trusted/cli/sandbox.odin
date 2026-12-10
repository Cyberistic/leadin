package main

import "core:fmt"
import "core:os"
import "core:strings"

sandbox_name :: proc() -> string {
	when ODIN_OS == .Darwin {
		if os.exists("/usr/bin/sandbox-exec") {
			return "macos-seatbelt"
		}
		return "none"
	} else {
		return "none"
	}
}

escape_seatbelt_path :: proc(s: string) -> string {
	sb := strings.builder_make()
	for i in 0 ..< len(s) {
		c := s[i]
		switch c {
		case '\\': strings.write_string(&sb, "\\\\")
		case '"':  strings.write_string(&sb, "\\\"")
		case:      strings.write_byte(&sb, c)
		}
	}
	return strings.to_string(sb)
}

wrap_sandboxed_cmd :: proc(cmd: []string) -> []string {
	when ODIN_OS == .Darwin {
		if !os.exists("/usr/bin/sandbox-exec") {
			return cmd
		}
		cwd, _ := os.get_working_directory(context.allocator)
		home := os.get_env("HOME", context.allocator)
		esc_cwd := escape_seatbelt_path(cwd)
		esc_home := escape_seatbelt_path(home)

		sb := strings.builder_make()
		strings.write_string(&sb, "(version 1)\n(allow default)\n(deny network*)\n")
		fmt.sbprintf(&sb, "(deny file-read* (subpath \"%s/.ssh\") (subpath \"%s/.aws\") (subpath \"%s/.gnupg\"))\n", esc_home, esc_home, esc_home)
		strings.write_string(&sb, "(deny file-write*)\n")
		fmt.sbprintf(&sb, "(allow file-write* (subpath \"%s/.lake\") (subpath \"/private/tmp\") (subpath \"/private/var/folders\") (literal \"/dev/null\"))\n", esc_cwd)
		profile := strings.to_string(sb)

		out: [dynamic]string
		append(&out, "/usr/bin/sandbox-exec", "-p", profile)
		append(&out, ..cmd)
		return out[:]
	} else {
		return cmd
	}
}
