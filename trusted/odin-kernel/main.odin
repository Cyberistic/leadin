package main

// CLI: odin-kernel <export_file> [--check-thm=<Name>] [--jobs=<N>]
//      odin-kernel --self-test
// Success: "ODIN-KERNEL OK: checked <N> decl(s), <T> theorem(s), axioms=[...], <ms>ms" exit 0
// Failure: "ODIN-KERNEL REJECTED: <reason>" exit 1  (fail closed)

import "core:fmt"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:time"

main :: proc() {
	start := time.tick_now()
	args := os.args
	if len(args) < 2 {
		fmt.printf("ODIN-KERNEL REJECTED: usage: odin-kernel <export_file> [--check-thm=<Name>] [--jobs=<N>] | --self-test\n")
		os.exit(1)
	}
	for a in args[1:] {
		if a == "--self-test" {
			os.exit(run_self_test(start))
		}
	}
	file := ""
	check_thms: [dynamic]string
	jobs := os.get_processor_core_count()
	if jobs < 1 { jobs = 1 }
	profile_ms := -1

	for a in args[1:] {
		if strings.has_prefix(a, "--check-thm=") {
			raw_list := a[len("--check-thm="):]
			if raw_list == "" {
				fmt.printf("ODIN-KERNEL REJECTED: --check-thm requires non-empty name(s)\n")
				os.exit(1)
			}
			for part in strings.split(raw_list, ",") {
				t := strings.trim_space(part)
				if t == "" {
					fmt.printf("ODIN-KERNEL REJECTED: empty theorem name in --check-thm\n")
					os.exit(1)
				}
				append(&check_thms, t)
			}
		} else if a == "--check-thm" {
			fmt.printf("ODIN-KERNEL REJECTED: --check-thm requires =<Name>\n")
			os.exit(1)
		} else if strings.has_prefix(a, "--jobs=") {
			v, ok := strconv.parse_int(a[len("--jobs="):])
			if !ok || v < 1 {
				fmt.printf("ODIN-KERNEL REJECTED: --jobs requires a positive integer\n")
				os.exit(1)
			}
			jobs = v
		} else if a == "--jobs" {
			fmt.printf("ODIN-KERNEL REJECTED: --jobs requires =<N>\n")
			os.exit(1)
		} else if strings.has_prefix(a, "--profile-ms=") {
			v, ok := strconv.parse_int(a[len("--profile-ms="):])
			if !ok || v < 0 {
				fmt.printf("ODIN-KERNEL REJECTED: --profile-ms requires a non-negative integer\n")
				os.exit(1)
			}
			profile_ms = v
		} else if a == "--profile-ms" {
			fmt.printf("ODIN-KERNEL REJECTED: --profile-ms requires =<N>\n")
			os.exit(1)
		} else if strings.has_prefix(a, "--") {
			fmt.printf("ODIN-KERNEL REJECTED: unknown flag %s\n", a)
			os.exit(1)
		} else if file == "" {
			file = a
		} else {
			fmt.printf("ODIN-KERNEL REJECTED: unexpected extra argument %s\n", a)
			os.exit(1)
		}
	}
	if file == "" {
		fmt.printf("ODIN-KERNEL REJECTED: usage: odin-kernel <export_file> [--check-thm=<Name>] [--jobs=<N>] [--profile-ms=<N>]\n")
		os.exit(1)
	}
	raw, rerr := os.read_entire_file(file, context.allocator)
	if rerr != nil {
		fmt.printf("ODIN-KERNEL REJECTED: cannot read %s: %v\n", file, rerr)
		os.exit(1)
	}
	env, perr := parse_export(raw)
	if perr != "" {
		fmt.printf("ODIN-KERNEL REJECTED: %s\n", perr)
		os.exit(1)
	}
	for ct in check_thms {
		d, ok := env_get(env, ct)
		if !ok {
			fmt.printf("ODIN-KERNEL REJECTED: unknown theorem %s\n", ct)
			os.exit(1)
		}
		if d.kind != .Theorem {
			fmt.printf("ODIN-KERNEL REJECTED: %s is not a theorem\n", ct)
			os.exit(1)
		}
	}
	checked, theorems, axioms, cerr := check_env(env, jobs, profile_ms)
	if cerr != "" {
		fmt.printf("ODIN-KERNEL REJECTED: %s\n", cerr)
		os.exit(1)
	}
	ms := int(time.duration_milliseconds(time.tick_since(start)))
	ax_str := ""
	for ax, i in axioms {
		if i > 0 { ax_str = fmt.tprintf("%s,%s", ax_str, ax) } else { ax_str = ax }
	}
	fmt.printf("ODIN-KERNEL OK: checked %d decl(s), %d theorem(s), axioms=[%s], %dms\n", checked, theorems, ax_str, ms)
	os.exit(0)
}

// ---------- self-tests ----------

ST :: struct {
	env:          ^Env,
	k:            ^Kernel,
	passed:       int,
	failed:       int,
	pos_checked:  int,
	pos_theorems: int,
}

st_expect_ok :: proc(st: ^ST, d: ^Decl) {
	dname := env_name_str(st.env, d.name_id)
	if perr := env_put_checked(st.env, d); perr != "" {
		st.failed += 1
		fmt.printf("FAIL %s: env_put_checked rejected: %s\n", dname, perr)
		return
	}
	env_finalize(st.env)
	err := check_decl(st.k, d)
	if err != "" {
		st.failed += 1
		fmt.printf("FAIL %s: unexpectedly rejected: %s\n", dname, err)
		return
	}
	st.passed += 1
	st.pos_checked += 1
	if d.kind == .Theorem { st.pos_theorems += 1 }
	fmt.printf("PASS %s\n", dname)
}

st_expect_reject :: proc(st: ^ST, d: ^Decl) {
	dname := env_name_str(st.env, d.name_id)
	if perr := env_put_checked(st.env, d); perr != "" {
		st.passed += 1
		fmt.printf("PASS (rejected) %s: %s\n", dname, perr)
		return
	}
	env_finalize(st.env)
	err := check_decl(st.k, d)
	if err == "" {
		st.failed += 1
		fmt.printf("FAIL %s: ill-formed declaration was ACCEPTED (unsound!)\n", dname)
		return
	}
	st.passed += 1
	fmt.printf("PASS (rejected) %s: %s\n", dname, err)
}

eq_app :: proc(env: ^Env, alpha, a, b: ExprId, lvl: LevelId) -> ExprId {
	return base_app_spine(env, base_mk_const(env, env.ids.eq, []LevelId{lvl}), []ExprId{alpha, a, b})
}

eq_nat :: proc(env: ^Env, a, b: ExprId) -> ExprId {
	return eq_app(env, base_mk_const(env, env.ids.nat), a, b, LEVEL_ONE)
}

refl_app :: proc(env: ^Env, alpha, a: ExprId, lvl: LevelId) -> ExprId {
	return base_app_spine(env, base_mk_const(env, env.ids.eq_refl, []LevelId{lvl}), []ExprId{alpha, a})
}

register_pairnat :: proc(env: ^Env) {
	pn := env_intern_name(env, "PairNat")
	pmk := env_intern_name(env, "PairNat.mk")
	prec := env_intern_name(env, "PairNat.rec")
	ind := mk_decl_id(.Inductive, pn, base_mk_sort(env, LEVEL_ONE), EXPR_NIL)
	ind.ctor_ids = make_name_ids([]NameId{pmk})
	ind.is_structure = true
	env_put_builtin(env, ind)
	nat_c := base_mk_const(env, env.ids.nat)
	pn_c := base_mk_const(env, pn)
	ty := base_mk_forall(env, env_intern_name(env, "a"), nat_c,
		base_mk_forall(env, env_intern_name(env, "b"), nat_c, pn_c))
	cd := mk_decl_id(.Ctor, pmk, ty, EXPR_NIL)
	cd.ind_id = pn; cd.num_fields = 2; cd.ctor_idx = 0
	env_put_builtin(env, cd)

	u := base_level_param(env, env.ids.u_param)
	motive_ty := base_mk_forall(env, env_intern_name(env, "x"), pn_c, base_mk_sort(env, u))
	mk_ab := base_app_spine(env, base_mk_const(env, pmk), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
	minor_ty := base_mk_forall(env, env_intern_name(env, "a"), nat_c,
		base_mk_forall(env, env_intern_name(env, "b"), nat_c, base_mk_app(env, base_mk_bvar(env, 2), mk_ab)))
	target_ty := base_mk_forall(env, env_intern_name(env, "t"), pn_c, base_mk_app(env, base_mk_bvar(env, 2), base_mk_bvar(env, 0)))
	rec_ty := base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
		base_mk_forall(env, env_intern_name(env, "mk"), minor_ty, target_ty), 1)
	rd := mk_decl_id(.Recursor, prec, rec_ty, EXPR_NIL, []NameId{env.ids.u_param})
	rd.rec_ind_id = pn
	rd.num_motives = 1
	rd.num_minors = 1
	rd.rules = slice.clone([]Rec_Rule{{ctor_id = pmk, nfields = 2, rhs = EXPR_NIL}})
	env_put_builtin(env, rd)
}

run_self_test :: proc(start: time.Tick) -> int {
	env := env_init()
	register_builtins(env)
	register_pairnat(env)
	env_finalize(env)
	st := ST{env = env, k = kernel_new(env)}
	defer kernel_destroy(st.k)

	u := base_level_param(env, env.ids.u_param)
	nat_c := base_mk_const(env, env.ids.nat)
	nat_zero_c := base_mk_const(env, env.ids.nat_zero)
	nat_succ_c := base_mk_const(env, env.ids.nat_succ)
	false_c := base_mk_const(env, env.ids.false_)
	sort0 := base_mk_sort0(env)

	// 0. Every builtin declaration must itself be well-formed.
	{
		bad := 0
		count := 0
		for d in env.decls_by_id {
			if d == nil { continue }
			count += 1
			if err := check_decl(st.k, d); err != "" {
				bad += 1
				fmt.printf("FAIL builtin %s: %s\n", env_name_str(env, d.name_id), err)
			}
		}
		if bad == 0 {
			st.passed += 1
			fmt.printf("PASS builtins-wellformed (%d decls)\n", count)
		} else {
			st.failed += bad
		}
	}

	// 1. Polymorphic identity: ∀ (α : Sort u), α → α
	{
		anm := env_intern_name(env, "a")
		xnm := env_intern_name(env, "x")
		ty := base_mk_forall(env, anm, base_mk_sort(env, u), base_mk_forall(env, xnm, base_mk_bvar(env, 0), base_mk_bvar(env, 1)))
		val := base_mk_lam(env, anm, base_mk_sort(env, u), base_mk_lam(env, xnm, base_mk_bvar(env, 0), base_mk_bvar(env, 0)))
		st_expect_ok(&st, mk_decl(env, .Def, "test.id", ty, val, []string{"u"}))
	}

	// 2. Modus ponens: ∀ (A B : Prop), (A → B) → A → B
	{
		a_to_b := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 1), base_mk_bvar(env, 1))
		ty := base_mk_forall(env, env_intern_name(env, "A"), sort0,
			base_mk_forall(env, env_intern_name(env, "B"), sort0,
				base_mk_forall(env, env_intern_name(env, "f"), a_to_b,
					base_mk_forall(env, env_intern_name(env, "h"), base_mk_bvar(env, 2), base_mk_bvar(env, 2)))))
		val := base_mk_lam(env, env_intern_name(env, "A"), sort0,
			base_mk_lam(env, env_intern_name(env, "B"), sort0,
				base_mk_lam(env, env_intern_name(env, "f"), a_to_b,
					base_mk_lam(env, env_intern_name(env, "h"), base_mk_bvar(env, 2), base_mk_app(env, base_mk_bvar(env, 1), base_mk_bvar(env, 0))))))
		st_expect_ok(&st, mk_decl(env, .Def, "test.modus_ponens", ty, val))
	}

	// 3. Nat addition: 2 + 2 = 4 by Eq.refl
	{
		add := base_app_spine(env, base_mk_const(env, env.ids.nat_add), []ExprId{base_mk_litnat(env, 2), base_mk_litnat(env, 2)})
		ty := eq_nat(env, add, base_mk_litnat(env, 4))
		val := refl_app(env, nat_c, add, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.two_plus_two", ty, val))
	}

	// 4. Nat.rec reduction
	{
		nnm := env_intern_name(env, "n")
		motive := base_mk_lam(env, nnm, nat_c, nat_c)
		ih_ty := base_mk_app(env, motive, base_mk_bvar(env, 0))
		succ_case := base_mk_lam(env, nnm, nat_c, base_mk_lam(env, env_intern_name(env, "ih"), ih_ty, base_mk_app(env, nat_succ_c, base_mk_bvar(env, 0))))
		rec_app := base_app_spine(env, base_mk_const(env, env.ids.nat_rec, []LevelId{LEVEL_ONE}), []ExprId{motive, nat_zero_c, succ_case, base_mk_litnat(env, 2)})
		ty := eq_nat(env, rec_app, base_mk_litnat(env, 2))
		val := refl_app(env, nat_c, rec_app, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.nat_rec_id_two", ty, val))
	}

	// 5. Proof irrelevance
	{
		p_ty := eq_nat(env, nat_zero_c, nat_zero_c)
		eq_body := eq_app(env, p_ty, base_mk_bvar(env, 1), base_mk_bvar(env, 0), LEVEL_ZERO)
		ty := base_mk_forall(env, env_intern_name(env, "p"), p_ty, base_mk_forall(env, env_intern_name(env, "q"), p_ty, eq_body))
		val := base_mk_lam(env, env_intern_name(env, "p"), p_ty, base_mk_lam(env, env_intern_name(env, "q"), p_ty, refl_app(env, p_ty, base_mk_bvar(env, 1), LEVEL_ZERO)))
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.proof_irrel", ty, val))
	}

	// 6. Quot.lift reduction
	{
		r_expr := base_mk_lam(env, env_intern_name(env, "a"), nat_c, base_mk_lam(env, env_intern_name(env, "b"), nat_c, eq_nat(env, base_mk_bvar(env, 1), base_mk_bvar(env, 0))))
		f_expr := base_mk_lam(env, env_intern_name(env, "x"), nat_c, nat_zero_c)
		r_ab := base_app_spine(env, r_expr, []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		h_expr := base_mk_lam(env, env_intern_name(env, "a"), nat_c,
			base_mk_lam(env, env_intern_name(env, "b"), nat_c,
				base_mk_lam(env, env_intern_name(env, "hab"), r_ab, refl_app(env, nat_c, nat_zero_c, LEVEL_ONE))))
		q_expr := base_app_spine(env, base_mk_const(env, env.ids.quot_mk, []LevelId{LEVEL_ONE}), []ExprId{nat_c, r_expr, base_mk_litnat(env, 0)})
		lift_expr := base_app_spine(env, base_mk_const(env, env.ids.quot_lift, []LevelId{LEVEL_ONE, LEVEL_ONE}), []ExprId{nat_c, r_expr, nat_c, f_expr, h_expr, q_expr})
		ty := eq_nat(env, lift_expr, base_mk_litnat(env, 0))
		val := refl_app(env, nat_c, lift_expr, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.quot_lift", ty, val))
	}

	// 7. Struct projection
	{
		pair := base_app_spine(env, base_mk_const_name(env, "PairNat.mk"), []ExprId{base_mk_litnat(env, 1), base_mk_litnat(env, 2)})
		proj := base_mk_proj(env, env_intern_name(env, "PairNat"), 1, pair)
		ty := eq_nat(env, proj, base_mk_litnat(env, 2))
		val := refl_app(env, nat_c, proj, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.proj_pair", ty, val))
	}

	// 8. Let / zeta
	{
		let_body := base_app_spine(env, base_mk_const(env, env.ids.nat_add), []ExprId{base_mk_bvar(env, 0), base_mk_litnat(env, 1)})
		let_expr := base_mk_let(env, env_intern_name(env, "x"), nat_c, base_mk_litnat(env, 3), let_body)
		ty := eq_nat(env, let_expr, base_mk_litnat(env, 4))
		val := refl_app(env, nat_c, let_expr, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.let_zeta", ty, val))
	}

	// 9. Canonical Iff inductive + whitelisted axiom propext
	{
		iff_id := env.ids.iff
		iff_intro := env_intern_name(env, "Iff.intro")
		anm := env_intern_name(env, "a")
		bnm := env_intern_name(env, "b")
		iff_ind_ty := base_mk_forall(env, anm, sort0, base_mk_forall(env, bnm, sort0, sort0))
		iff_d := mk_decl_id(.Inductive, iff_id, iff_ind_ty, EXPR_NIL)
		iff_d.num_params = 2
		iff_d.ctor_ids = make_name_ids([]NameId{iff_intro})

		a_to_b := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 1), base_mk_bvar(env, 1))
		b_to_a := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 1), base_mk_bvar(env, 3))
		iff_res := base_app_spine(env, base_mk_const(env, iff_id), []ExprId{base_mk_bvar(env, 3), base_mk_bvar(env, 2)})
		intro_ty := base_mk_forall(env, anm, sort0,
			base_mk_forall(env, bnm, sort0,
				base_mk_forall(env, env_intern_name(env, "mp"), a_to_b,
					base_mk_forall(env, env_intern_name(env, "mpr"), b_to_a, iff_res))))
		cd := mk_decl_id(.Ctor, iff_intro, intro_ty, EXPR_NIL)
		cd.ind_id = iff_id; cd.num_fields = 2; cd.ctor_idx = 0

		if perr := env_put_checked(env, iff_d); perr != "" {
			st.failed += 1; fmt.printf("FAIL Iff: %s\n", perr)
		} else if perr2 := env_put_checked(env, cd); perr2 != "" {
			st.failed += 1; fmt.printf("FAIL Iff.intro: %s\n", perr2)
		} else {
			env_finalize(env)
			for x in ([]^Decl{iff_d, cd}) {
				xname := env_name_str(env, x.name_id)
				if err := check_decl(st.k, x); err != "" {
					st.failed += 1; fmt.printf("FAIL %s: %s\n", xname, err)
				} else {
					st.passed += 1; st.pos_checked += 1; fmt.printf("PASS %s\n", xname)
				}
			}
		}

		iff_ab := base_app_spine(env, base_mk_const(env, iff_id), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		eq_body := eq_app(env, sort0, base_mk_bvar(env, 2), base_mk_bvar(env, 1), LEVEL_ONE)
		ty := base_mk_forall(env, anm, sort0,
			base_mk_forall(env, bnm, sort0,
				base_mk_forall(env, env_intern_name(env, "h"), iff_ab, eq_body)))
		st_expect_ok(&st, mk_decl(env, .Axiom, "propext", ty, EXPR_NIL))
	}

	// 10. BigNat (>= 2^64) arithmetic + ASCII #ELN parser check: 2^64 + 1 = 18446744073709551617
	{
		pow64 := base_mk_litnat_limbs(env, []u64{0, 1})
		pow64_plus1 := base_mk_litnat_limbs(env, []u64{1, 1})
		add := base_app_spine(env, base_mk_const(env, env.ids.nat_add), []ExprId{pow64, base_mk_litnat(env, 1)})
		ty := eq_nat(env, add, pow64_plus1)
		val := refl_app(env, nat_c, add, LEVEL_ONE)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.bignat_add", ty, val))

		ascii_exp := strings.concatenate([]string{
			"1 #NS 0 Nat\n2 #NS 1 add\n3 #NS 0 Eq\n4 #NS 3 refl\n5 #NS 0 test\n6 #NS 5 bignat_ascii\n",
			"1 #US 0\n1 #EC 1\n2 #EC 2\n3 #ELN 18446744073709551616\n4 #ELN 1\n5 #ELN 18446744073709551617\n",
			"6 #EA 2 3\n7 #EA 6 4\n8 #EC 3 1\n9 #EA 8 1\n10 #EA 9 7\n11 #EA 10 5\n",
			"12 #EC 4 1\n13 #EA 12 1\n14 #EA 13 7\n",
			"#THM 6 11 14\n",
		})
		penv, perr := parse_export(transmute([]u8)ascii_exp)
		if perr == "" {
			_, _, _, perr = check_env(penv, 1)
		}
		if perr != "" {
			st.failed += 1
			fmt.printf("FAIL test.bignat_ascii_parse: %s\n", perr)
		} else {
			st.passed += 1
			fmt.printf("PASS test.bignat_ascii_parse\n")
		}
	}

	// 11. Structure-eta recursor reduction on abstract PairNat variable
	{
		pn := env_intern_name(env, "PairNat")
		pn_c := base_mk_const(env, pn)
		motive := base_mk_lam(env, env_intern_name(env, "_"), pn_c, nat_c)
		minor := base_mk_lam(env, env_intern_name(env, "a"), nat_c,
			base_mk_lam(env, env_intern_name(env, "b"), nat_c, base_mk_bvar(env, 1)))
		lhs := base_app_spine(env, base_mk_const_name(env, "PairNat.rec", []LevelId{LEVEL_ONE}), []ExprId{motive, minor, base_mk_bvar(env, 0)})
		rhs := base_mk_proj(env, pn, 0, base_mk_bvar(env, 0))
		eq_body := eq_nat(env, lhs, rhs)
		ty := base_mk_forall(env, env_intern_name(env, "p"), pn_c, eq_body)
		val := base_mk_lam(env, env_intern_name(env, "p"), pn_c, refl_app(env, nat_c, lhs, LEVEL_ONE))
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.struct_eta_rec", ty, val))
	}

	// 12. Universe level equivalence: succ(max(succ(u), v)) == max(succ(v), succ(succ(u)))
	{
		v := base_level_param(env, env.ids.v_param)
		succ_u := base_level_succ(env, u)
		lhs_lvl := base_level_succ(env, base_level_max(env, succ_u, v))
		rhs_lvl := base_level_max(env, base_level_succ(env, v), base_level_succ(env, succ_u))
		eq_u := base_level_succ(env, base_level_succ(env, lhs_lvl))
		alpha := base_mk_sort(env, base_level_succ(env, lhs_lvl))
		ty := eq_app(env, alpha, base_mk_sort(env, lhs_lvl), base_mk_sort(env, rhs_lvl), eq_u)
		val := refl_app(env, alpha, base_mk_sort(env, lhs_lvl), eq_u)
		st_expect_ok(&st, mk_decl(env, .Theorem, "test.univ_succ_max", ty, val, []string{"u", "v"}))
	}

	// Verify parallel checking over positive declarations in env.order.
	{
		chk, thms, _, perr := check_env(env, 4)
		if perr != "" || chk != st.pos_checked || thms != st.pos_theorems {
			st.failed += 1
			fmt.printf("FAIL parallel check_env: chk=%d thms=%d err=%s\n", chk, thms, perr)
		}
	}

	// ---------- negative tests (ALL MUST BE REJECTED) ----------

	// N1. Forged proof of False from Nat.zero
	st_expect_reject(&st, mk_decl(env, .Theorem, "test.bad_false", false_c, nat_zero_c))

	// N2. Wrong theorem: 2 + 2 = 5 by Eq.refl
	{
		add := base_app_spine(env, base_mk_const(env, env.ids.nat_add), []ExprId{base_mk_litnat(env, 2), base_mk_litnat(env, 2)})
		ty := eq_nat(env, add, base_mk_litnat(env, 5))
		val := refl_app(env, nat_c, add, LEVEL_ONE)
		st_expect_reject(&st, mk_decl(env, .Theorem, "test.bad_two_plus_two", ty, val))
	}

	// N3. Ill-typed application: Nat.succ applied to Bool.true
	{
		val := base_mk_app(env, nat_succ_c, base_mk_const(env, env.ids.bool_true))
		st_expect_reject(&st, mk_decl(env, .Def, "test.bad_app", nat_c, val))
	}

	// N4. Unbound de Bruijn variable as a proof of Nat
	st_expect_reject(&st, mk_decl(env, .Def, "test.bad_bvar", nat_c, base_mk_bvar(env, 0)))

	// N5. Disallowed axiom sorryAx
	st_expect_reject(&st, mk_decl(env, .Axiom, "sorryAx", false_c, EXPR_NIL))

	// N6. Disallowed axiom Lean.ofReduceBool
	{
		ty := base_mk_forall(env, env_intern_name(env, "p"), sort0, base_mk_bvar(env, 0))
		st_expect_reject(&st, mk_decl(env, .Axiom, "Lean.ofReduceBool", ty, EXPR_NIL))
	}

	// N7. Ill-typed lambda body: λ (x:Nat), x x
	{
		ty := base_mk_forall(env, env_intern_name(env, "x"), nat_c, nat_c)
		val := base_mk_lam(env, env_intern_name(env, "x"), nat_c, base_mk_app(env, base_mk_bvar(env, 0), base_mk_bvar(env, 0)))
		st_expect_reject(&st, mk_decl(env, .Def, "test.bad_self_app", ty, val))
	}

	// N8. Disallowed custom axiom
	st_expect_reject(&st, mk_decl(env, .Axiom, "myCheat", false_c, EXPR_NIL))

	// N9. Bool.true claimed as False proof
	st_expect_reject(&st, mk_decl(env, .Theorem, "test.bad_bool_false", false_c, base_mk_const(env, env.ids.bool_true)))

	// N10. Projection out of range on a 2-field struct
	{
		pair := base_app_spine(env, base_mk_const_name(env, "PairNat.mk"), []ExprId{base_mk_litnat(env, 1), base_mk_litnat(env, 2)})
		proj := base_mk_proj(env, env_intern_name(env, "PairNat"), 5, pair)
		st_expect_reject(&st, mk_decl(env, .Def, "test.bad_proj", nat_c, proj))
	}

	// N11. Nil-value theorem must be rejected
	{
		id_prop := base_mk_forall(env, env_intern_name(env, "p"), sort0, base_mk_bvar(env, 0))
		st_expect_reject(&st, mk_decl(env, .Theorem, "test.bad_nil_thm", id_prop, EXPR_NIL))
	}

	// N12. Forged whitelisted axiom (propext : False) in fresh env must be rejected
	{
		e2 := env_init()
		register_builtins(e2)
		k2 := kernel_new(e2)
		defer kernel_destroy(k2)
		bad_px := mk_decl(e2, .Axiom, "propext", base_mk_const(e2, e2.ids.false_), EXPR_NIL)
		_ = env_put_checked(e2, bad_px)
		env_finalize(e2)
		perr := check_decl(k2, bad_px)
		if perr == "" {
			st.failed += 1
			fmt.printf("FAIL test.bad_forged_propext: ACCEPTED (unsound!)\n")
		} else {
			st.passed += 1
			fmt.printf("PASS (rejected) test.bad_forged_propext: %s\n", perr)
		}
	}

	// N13. Self-referential cyclic theorem must be rejected
	{
		nm := env_intern_name(env, "test.bad_cyclic_thm")
		st_expect_reject(&st, mk_decl_id(.Theorem, nm, false_c, base_mk_const(env, nm)))
	}

	// N14. Undeclared universe parameter must be rejected
	{
		ty := base_mk_sort(env, base_level_succ(env, u))
		val := base_mk_sort(env, u)
		st_expect_reject(&st, mk_decl(env, .Def, "test.bad_uparam", ty, val))
	}

	// N15. Non-strictly-positive inductive constructor must be rejected
	{
		bp := env_intern_name(env, "BadPos")
		bmk := env_intern_name(env, "BadPos.mk")
		ind := mk_decl_id(.Inductive, bp, base_mk_sort(env, LEVEL_ONE), EXPR_NIL)
		ind.ctor_ids = make_name_ids([]NameId{bmk})
		_ = env_put_checked(env, ind)
		neg_dom := base_mk_forall(env, env_intern_name(env, "x"), base_mk_const(env, bp), nat_c)
		ctor_ty := base_mk_forall(env, env_intern_name(env, "f"), neg_dom, base_mk_const(env, bp))
		cd := mk_decl_id(.Ctor, bmk, ctor_ty, EXPR_NIL)
		cd.ind_id = bp; cd.num_fields = 1; cd.ctor_idx = 0
		st_expect_reject(&st, cd)
	}

	// N16. Prop -> Type projection must be rejected
	{
		ex := env_intern_name(env, "BadEx")
		ex_mk := env_intern_name(env, "BadEx.mk")
		ind := mk_decl_id(.Inductive, ex, sort0, EXPR_NIL)
		ind.ctor_ids = make_name_ids([]NameId{ex_mk})
		cd := mk_decl_id(.Ctor, ex_mk, base_mk_forall(env, env_intern_name(env, "n"), nat_c, base_mk_const(env, ex)), EXPR_NIL)
		cd.ind_id = ex; cd.num_fields = 1; cd.ctor_idx = 0
		_ = env_put_checked(env, ind)
		st_expect_ok(&st, cd)
		proof := base_mk_app(env, base_mk_const(env, ex_mk), base_mk_litnat(env, 7))
		st_expect_reject(&st, mk_decl(env, .Def, "test.bad_prop_proj", nat_c, base_mk_proj(env, ex, 0, proof)))
	}

	// N17. Large elimination from 2-constructor Prop inductive must be rejected
	{
		ob := env_intern_name(env, "BadOrBool")
		obl := env_intern_name(env, "BadOrBool.left")
		obr := env_intern_name(env, "BadOrBool.right")
		ind := mk_decl_id(.Inductive, ob, sort0, EXPR_NIL)
		ind.ctor_ids = make_name_ids([]NameId{obl, obr})
		c1 := mk_decl_id(.Ctor, obl, base_mk_const(env, ob), EXPR_NIL)
		c1.ind_id = ob; c1.num_fields = 0; c1.ctor_idx = 0
		c2 := mk_decl_id(.Ctor, obr, base_mk_const(env, ob), EXPR_NIL)
		c2.ind_id = ob; c2.num_fields = 0; c2.ctor_idx = 1
		_ = env_put_checked(env, ind)
		st_expect_ok(&st, c1)
		st_expect_ok(&st, c2)
		ob_c := base_mk_const(env, ob)
		motive_ty := base_mk_forall(env, env_intern_name(env, "x"), ob_c, base_mk_sort(env, u))
		ml := base_mk_app(env, base_mk_bvar(env, 0), base_mk_const(env, obl))
		mr := base_mk_app(env, base_mk_bvar(env, 1), base_mk_const(env, obr))
		target := base_mk_forall(env, env_intern_name(env, "t"), ob_c, base_mk_app(env, base_mk_bvar(env, 3), base_mk_bvar(env, 0)))
		rec_ty := base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
			base_mk_forall(env, env_intern_name(env, "hl"), ml,
				base_mk_forall(env, env_intern_name(env, "hr"), mr, target)))
		rd := mk_decl_id(.Recursor, env_intern_name(env, "BadOrBool.rec"), rec_ty, EXPR_NIL, []NameId{env.ids.u_param})
		rd.rec_ind_id = ob; rd.num_motives = 1; rd.num_minors = 2
		rd.rules = slice.clone([]Rec_Rule{
			{ctor_id = obl, nfields = 0, rhs = base_mk_bvar(env, 1)},
			{ctor_id = obr, nfields = 0, rhs = base_mk_bvar(env, 0)},
		})
		st_expect_reject(&st, rd)
	}

	ms := int(time.duration_milliseconds(time.tick_since(start)))
	if st.failed > 0 {
		fmt.printf("ODIN-KERNEL REJECTED: self-test failed: %d failure(s), %d passed\n", st.failed, st.passed)
		return 1
	}
	fmt.printf("ODIN-KERNEL OK: checked %d decl(s), %d theorem(s), axioms=[propext], %dms\n", st.pos_checked, st.pos_theorems, ms)
	fmt.printf("ODIN-KERNEL SELF-TEST: %d passed, 0 failed\n", st.passed)
	return 0
}
