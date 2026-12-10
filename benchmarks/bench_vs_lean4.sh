#!/usr/bin/env bash
# bench_vs_lean4.sh -- reproducible speed benchmarks for leadin' vs. raw Lean 4.
#
# Follows AGENTS.md section 5 ("A benchmark is one process, one measurement"):
#   * Every timed run below is a FRESH process that measures one thing and
#     exits. Rounds are separate OS processes launched by this shell script;
#     nothing is ever timed in a long in-process loop.
#   * Gate before EACH timed run: available memory and 1-minute load average
#     are checked and the whole suite refuses to continue (exit 2) if memory
#     is critically low or load is insane. CPU model, macOS / Odin / Lean
#     versions are printed at start and repeated in the Markdown summary.
#   * Every timed command runs under a per-command wall-clock watchdog:
#         perl -e 'alarm shift; exec @ARGV' <seconds> <command...>
#     A runaway process is killed by SIGALRM instead of taking the machine.
#   * Noise floor first: two identical `./build/leadin audit` streams (A/B,
#     interleaved round-by-round) are measured before anything else. Any
#     claimed difference at or below |median(A) - median(B)| is just noise.
#
# What is measured (3 fresh-process rounds each; min/median/max reported):
#   1. A/B noise floor:  ./build/leadin audit        (A and B, identical)
#   2. leadin capture:   Odin AST -> Lean 4 for eval.odin and snappy.odin
#   3. Per-module:       raw `lake env lean <Proof.lean>` vs. full
#                        `leadin verify` (capture + preflight + Seatbelt
#                        lake build + Seatbelt leadin-audit + SHA-256 receipt)
#                        on Stage0/Proof, Stage6/ScalarIRProof,
#                        Stage7/IEEE754IRProof (warm Lake cache).
#   4. Full suite:       ./build/leadin audit vs.
#                        ./build/leadin verify-all --jobs=8 vs.
#                        ./build/leadin verify-all --jobs=1
#
# Notes / preconditions:
#   * Run from anywhere; the script cd's to the repo root (its parent dir).
#   * ./build/leadin must already be built (odin build trusted/cli -vet
#     -out:build/leadin). The TinyQuery sources default to
#     /Users/cyberistic/Documents/tinyquery (override with the *_ODIN vars).
#   * Section 3 does ONE untimed, watchdog-bounded, fresh-process
#     `lake build TinyQueryVerified leadin-audit` warm-up so the Lake cache
#     is warm. That warm-up is explicitly NOT a measurement.
#   * `leadin verify` benchmarks use the canonical captured-out paths (that
#     is the only way the sandboxed `lake build <proof-mod>` sees the files
#     it names; verify only rewrites a captured file if content changed),
#     but receipts are written into the benchmark temp dir, never over the
#     checked-in example receipts. Raw lean writes its .olean to temp too.
#   * Capture outputs, raw .oleans, verify receipts and per-run stdout/stderr
#     logs are kept under the printed benchmark temp dir for inspection.
#   * Outputs a Markdown block at the end (delimited by MARKDOWN SUMMARY
#     markers) that can be pasted into docs/benchmarks.md.
#
# Environment overrides (all optional):
#   LEADIN_BENCH_ROUNDS               rounds per benchmark (default 3)
#   LEADIN_BENCH_MIN_FREE_MB          refuse below this available RAM (2048)
#   LEADIN_BENCH_MAX_LOAD1            refuse above this load1 (default 2*ncpu)
#   LEADIN_BENCH_AUDIT_TIMEOUT_S      watchdog per audit run     (default 120)
#   LEADIN_BENCH_CAPTURE_TIMEOUT_S    watchdog per capture run   (default 120)
#   LEADIN_BENCH_RAW_LEAN_TIMEOUT_S   watchdog per raw lean run  (default 300)
#   LEADIN_BENCH_VERIFY_TIMEOUT_S     watchdog per verify run    (default 600)
#   LEADIN_BENCH_VERIFY_ALL_TIMEOUT_S watchdog per verify-all    (default 1200)
#   LEADIN_BENCH_WARMUP_TIMEOUT_S     watchdog for the warm-up    (default 600)
#   LEADIN_BENCH_TMPPARENT            parent for the temp dir (see below)
#   LEADIN_BIN                        CLI binary (default ./build/leadin)
#   TINYQUERY_EVAL_ODIN / TINYQUERY_SNAPPY_ODIN / TINYQUERY_PROFILE_ODIN
#
# No `set -e`: failures are checked explicitly so a failed run prints its
# captured log tail and aborts the suite fail-closed instead of producing a
# table of meaningless timings. `set -u` is kept. Bash 3.2 compatible
# (stock macOS /bin/bash): no associative arrays, no namerefs, no mapfile.

set -u

# --------------------------------------------------------------------------
# Configuration
# --------------------------------------------------------------------------

ROUNDS="${LEADIN_BENCH_ROUNDS:-3}"
MIN_FREE_MB="${LEADIN_BENCH_MIN_FREE_MB:-2048}"
MAX_LOAD1="${LEADIN_BENCH_MAX_LOAD1:-}"
AUDIT_TIMEOUT_S="${LEADIN_BENCH_AUDIT_TIMEOUT_S:-120}"
CAPTURE_TIMEOUT_S="${LEADIN_BENCH_CAPTURE_TIMEOUT_S:-120}"
RAW_LEAN_TIMEOUT_S="${LEADIN_BENCH_RAW_LEAN_TIMEOUT_S:-300}"
VERIFY_TIMEOUT_S="${LEADIN_BENCH_VERIFY_TIMEOUT_S:-600}"
VERIFY_ALL_TIMEOUT_S="${LEADIN_BENCH_VERIFY_ALL_TIMEOUT_S:-1200}"
WARMUP_TIMEOUT_S="${LEADIN_BENCH_WARMUP_TIMEOUT_S:-600}"

LEADIN_BIN="${LEADIN_BIN:-./build/leadin}"
EVAL_ODIN="${TINYQUERY_EVAL_ODIN:-/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin}"
SNAPPY_ODIN="${TINYQUERY_SNAPPY_ODIN:-/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin}"
PROFILE_ODIN="${TINYQUERY_PROFILE_ODIN:-/Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/profile.odin}"

# shellcheck disable=SC1007 # CDPATH= is the intentional empty-env idiom for cd
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(dirname -- "$SCRIPT_DIR")"
cd "$REPO_ROOT" || exit 1

# Benchmark temp dir: prefer the shared opencode temp root, else $TMPDIR.
DEFAULT_TMPROOT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode"
if [ -n "${LEADIN_BENCH_TMPPARENT:-}" ]; then
	TMP_PARENT="$LEADIN_BENCH_TMPPARENT"
elif [ -d "$DEFAULT_TMPROOT" ]; then
	TMP_PARENT="$DEFAULT_TMPROOT"
else
	TMP_PARENT="${TMPDIR:-/private/tmp}"
fi

# Globals set by gate snapshot / measure_one / record_result.
GATE_DATE=""
GATE_MACOS=""
GATE_CPU=""
GATE_NCPU=""
GATE_TOTAL_MB=""
GATE_FREE_MB=""
GATE_LOAD1=""
GATE_ODIN=""
GATE_LEAN=""
GATE_TOOLCHAIN=""
LAST_MS=0
STAT_MIN=0
STAT_MEDIAN=0
STAT_MAX=0
NOISE_A_MEDIAN=0
NOISE_B_MEDIAN=0
NOISE_FLOOR_MS=0

RESULT_LABELS=()
RESULT_SAMPLES=()
RESULT_MIN=()
RESULT_MEDIAN=()
RESULT_MAX=()
DERIVED_LINES=()

die() {
	printf 'ERROR: %s\n' "$*" >&2
	exit 1
}

# --------------------------------------------------------------------------
# Small helpers
# --------------------------------------------------------------------------

# Millisecond clock via perl Time::HiRes (macOS `date +%N` is unavailable).
now_ms() {
	perl -MTime::HiRes=gettimeofday -e 'my ($s,$u)=gettimeofday; printf "%d\n", ($s*1000)+int($u/1000)'
}

append_csv() {
	if [ -n "$1" ]; then
		printf '%s,%s' "$1" "$2"
	else
		printf '%s' "$2"
	fi
}

ratio2() {
	awk -v a="$1" -v b="$2" 'BEGIN{if (b==0) print "n/a"; else printf "%.2f", a/b}'
}

cpu_count() {
	local v=""
	if command -v sysctl >/dev/null 2>&1; then
		v="$(sysctl -n hw.ncpu 2>/dev/null)"
	fi
	if [ -z "$v" ]; then
		v="$(getconf _NPROCESSORS_ONLN 2>/dev/null)"
	fi
	if [ -n "$v" ]; then
		printf '%s\n' "$v"
	else
		printf '1\n'
	fi
}

# Available memory (free + inactive + speculative pages on macOS), in MiB.
available_memory_mb() {
	local page_size pages
	if command -v vm_stat >/dev/null 2>&1 && command -v sysctl >/dev/null 2>&1; then
		page_size="$(sysctl -n hw.pagesize 2>/dev/null)"
		pages="$(vm_stat 2>/dev/null | awk '/Pages free:/{f=$3} /Pages inactive:/{i=$3} /Pages speculative:/{s=$3} END{gsub(/\./,"",f); gsub(/\./,"",i); gsub(/\./,"",s); print f+i+s}')"
		if [ -n "$page_size" ] && [ -n "$pages" ]; then
			awk -v p="$pages" -v sz="$page_size" 'BEGIN{printf "%d", (p*sz)/1048576}'
			return 0
		fi
	fi
	if [ -r /proc/meminfo ]; then
		awk '/MemAvailable:/{printf "%d", $2/1024}' /proc/meminfo
		return 0
	fi
	return 1
}

total_memory_mb() {
	local memsize=""
	if command -v sysctl >/dev/null 2>&1; then
		memsize="$(sysctl -n hw.memsize 2>/dev/null)"
	fi
	if [ -n "$memsize" ]; then
		awk -v m="$memsize" 'BEGIN{printf "%d", m/1048576}'
		return 0
	fi
	if [ -r /proc/meminfo ]; then
		awk '/MemTotal:/{printf "%d", $2/1024}' /proc/meminfo
		return 0
	fi
	return 1
}

load_average_1() {
	local v=""
	if command -v sysctl >/dev/null 2>&1; then
		v="$(sysctl -n vm.loadavg 2>/dev/null | awk '{print $2}')"
	fi
	if [ -z "$v" ] && [ -r /proc/loadavg ]; then
		v="$(awk '{print $1}' /proc/loadavg)"
	fi
	if [ -n "$v" ]; then
		printf '%s\n' "$v"
		return 0
	fi
	return 1
}

# Gate before each run (AGENTS.md section 5): refuse on critically low
# memory or insane load. Exits the whole suite with status 2 on refusal --
# a benchmark taken on a thrashing/saturated box is just the machine.
gate_check() {
	local label="$1"
	local free_mb load1 ncpu max_load
	free_mb="$(available_memory_mb)" || die "gate: cannot determine free memory before '$label'"
	load1="$(load_average_1)" || die "gate: cannot determine load average before '$label'"
	ncpu="$(cpu_count)"
	if [ -n "$MAX_LOAD1" ]; then
		max_load="$MAX_LOAD1"
	else
		max_load=$((ncpu * 2))
	fi
	if [ "$free_mb" -lt "$MIN_FREE_MB" ]; then
		printf 'REFUSING TO RUN %s: available memory %sMB < minimum %sMB (gate numbers are results too)\n' "$label" "$free_mb" "$MIN_FREE_MB" >&2
		exit 2
	fi
	if awk -v l="$load1" -v m="$max_load" 'BEGIN{exit !(l > m)}'; then
		printf 'REFUSING TO RUN %s: load1 %s > maximum %s on %s CPUs (insane load)\n' "$label" "$load1" "$max_load" "$ncpu" >&2
		exit 2
	fi
	printf '[gate] %s: free=%sMB load1=%s (max %s, ncpu=%s) OK\n' "$label" "$free_mb" "$load1" "$max_load" "$ncpu"
}

# One fresh timed process. Sets LAST_MS. stdout/stderr go to per-run log
# files (never mixed into the timing). On failure: prints log tails and
# aborts the suite fail-closed.
measure_one() {
	local label="$1" timeout_s="$2" log_stem="$3"
	shift 3
	local out_log err_log start_ms end_ms status
	gate_check "$label"
	out_log="$LOG_DIR/$log_stem.out"
	err_log="$LOG_DIR/$log_stem.err"
	start_ms="$(now_ms)"
	perl -e 'alarm shift; exec @ARGV' "$timeout_s" "$@" >"$out_log" 2>"$err_log"
	status=$?
	end_ms="$(now_ms)"
	LAST_MS=$((end_ms - start_ms))
	printf '[run] %s: %sms (status=%s, watchdog=%ss, log=%s)\n' "$label" "$LAST_MS" "$status" "$timeout_s" "$LOG_DIR/$log_stem"
	if [ "$status" -ne 0 ]; then
		printf 'FAILED: %s (exit %s; 142 = watchdog timeout at %ss)\n' "$label" "$status" "$timeout_s" >&2
		printf '%s\n' '--- stdout tail ---' >&2
		tail -n 50 "$out_log" >&2
		printf '%s\n' '--- stderr tail ---' >&2
		tail -n 50 "$err_log" >&2
		exit 1
	fi
}

# Record one benchmark's samples (CSV of ms) into the result tables and
# set STAT_MIN / STAT_MEDIAN / STAT_MAX. Median = middle sample (rounds
# default to 3, an odd count; for an even count this picks the upper one).
record_result() {
	local label="$1" csv="$2"
	local sorted_text v old_ifs count_value median_index
	local -a sorted_values
	old_ifs="$IFS"
	IFS=','
	# Word-splitting the CSV here is intentional: samples are plain integers.
	# shellcheck disable=SC2086
	set -- $csv
	IFS="$old_ifs"
	sorted_text="$(printf '%s\n' "$@" | sort -n)"
	sorted_values=()
	while IFS= read -r v; do
		if [ -n "$v" ]; then
			sorted_values+=("$v")
		fi
	done <<EOF_SORTED
$sorted_text
EOF_SORTED
	count_value=${#sorted_values[@]}
	if [ "$count_value" -eq 0 ]; then
		die "no samples recorded for '$label'"
	fi
	median_index=$((count_value / 2))
	STAT_MIN="${sorted_values[0]}"
	STAT_MEDIAN="${sorted_values[$median_index]}"
	STAT_MAX="${sorted_values[$((count_value - 1))]}"
	RESULT_LABELS+=("$label")
	RESULT_SAMPLES+=("$csv")
	RESULT_MIN+=("$STAT_MIN")
	RESULT_MEDIAN+=("$STAT_MEDIAN")
	RESULT_MAX+=("$STAT_MAX")
	printf '[result] %s: min=%sms median=%sms max=%sms samples=%s\n' "$label" "$STAT_MIN" "$STAT_MEDIAN" "$STAT_MAX" "$csv"
}

require_file() {
	if [ ! -f "$1" ]; then
		die "required file not found: $1"
	fi
}

require_command() {
	if ! command -v "$1" >/dev/null 2>&1; then
		die "required command not found in PATH: $1"
	fi
}

# --------------------------------------------------------------------------
# Preflight + gate snapshot (untimed; happens once, before any measurement)
# --------------------------------------------------------------------------

preflight() {
	local v
	case "$ROUNDS" in
		''|*[!0-9]*) die "LEADIN_BENCH_ROUNDS must be a positive integer, got '$ROUNDS'" ;;
	esac
	if [ "$ROUNDS" -lt 1 ]; then
		die "LEADIN_BENCH_ROUNDS must be >= 1, got '$ROUNDS'"
	fi
	case "$MIN_FREE_MB" in
		''|*[!0-9]*) die "LEADIN_BENCH_MIN_FREE_MB must be a non-negative integer, got '$MIN_FREE_MB'" ;;
	esac

	require_command perl
	require_command awk
	require_command sort
	require_command tail
	require_command odin
	require_command lake
	if [ ! -x "$LEADIN_BIN" ]; then
		die "$LEADIN_BIN is not executable -- build it first: odin build trusted/cli -vet -out:build/leadin"
	fi

	require_file lean-toolchain
	require_file "$EVAL_ODIN"
	require_file "$SNAPPY_ODIN"
	require_file "$PROFILE_ODIN"
	require_file examples/tinyquery/f64_order.odin
	require_file examples/tinyquery/TinyQueryVerified/Stage0/Captured.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage0/Spec.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage0/Proof.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage6/ScalarIRCaptured.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage6/ScalarIRSpec.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage6/ScalarIRProof.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage7/IEEE754IRCaptured.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage7/IEEE754IRSpec.lean
	require_file examples/tinyquery/TinyQueryVerified/Stage7/IEEE754IRProof.lean

	GATE_DATE="$(date -u '+%Y-%m-%dT%H:%M:%SZ' 2>/dev/null)"
	if command -v sw_vers >/dev/null 2>&1; then
		v="$(sw_vers -productVersion 2>/dev/null)"
		GATE_MACOS="macOS $v ($(sw_vers -buildVersion 2>/dev/null))"
	else
		GATE_MACOS="$(uname -sr 2>/dev/null)"
	fi
	if command -v sysctl >/dev/null 2>&1; then
		v="$(sysctl -n machdep.cpu.brand_string 2>/dev/null)"
	fi
	if [ -n "${v:-}" ]; then
		GATE_CPU="$v"
	else
		GATE_CPU="$(uname -sm 2>/dev/null)"
	fi
	GATE_NCPU="$(cpu_count)"
	GATE_TOTAL_MB="$(total_memory_mb)" || GATE_TOTAL_MB="unknown"
	GATE_FREE_MB="$(available_memory_mb)" || GATE_FREE_MB="unknown"
	GATE_LOAD1="$(load_average_1)" || GATE_LOAD1="unknown"
	GATE_ODIN="$(odin version 2>/dev/null | head -n 1)"
	GATE_LEAN="$(lake env lean --version 2>/dev/null | head -n 1)"
	GATE_TOOLCHAIN="$(head -n 1 lean-toolchain 2>/dev/null)"

	printf '%s\n' '=== leadin vs Lean 4 speed benchmarks (AGENTS.md section 5) ==='
	printf '[gate] date(UTC)=%s macos=%s cpu=%s ncpu=%s\n' "$GATE_DATE" "$GATE_MACOS" "$GATE_CPU" "$GATE_NCPU"
	printf '[gate] total RAM=%sMB available(start)=%sMB load1(start)=%s (refuse if available <%sMB or load1 >%s)\n' "$GATE_TOTAL_MB" "$GATE_FREE_MB" "$GATE_LOAD1" "$MIN_FREE_MB" "${MAX_LOAD1:-$((GATE_NCPU * 2))}"
	printf '[gate] odin=%s\n' "$GATE_ODIN"
	printf '[gate] lean=%s toolchain=%s\n' "$GATE_LEAN" "$GATE_TOOLCHAIN"
	printf '[bench] repo=%s rounds=%s temp=%s logs=%s\n' "$REPO_ROOT" "$ROUNDS" "$BENCH_TMP" "$LOG_DIR"
	gate_check "preflight"
}

# One untimed warm-up fresh process so section 3 measures a warm Lake
# cache. This is setup, not a measurement, and is never reported as timing.
warmup_lake_cache() {
	local status
	# shellcheck disable=SC2016 # backticks are literal text here
	printf '%s\n' '[warmup] NOT a measurement: one fresh `lake build TinyQueryVerified leadin-audit` so the Lake cache is warm'
	gate_check "warmup lake build"
	perl -e 'alarm shift; exec @ARGV' "$WARMUP_TIMEOUT_S" lake build TinyQueryVerified leadin-audit >"$LOG_DIR/warmup.out" 2>"$LOG_DIR/warmup.err"
	status=$?
	if [ "$status" -ne 0 ]; then
		printf 'FAILED: warmup lake build (exit %s)\n' "$status" >&2
		tail -n 50 "$LOG_DIR/warmup.out" >&2
		tail -n 50 "$LOG_DIR/warmup.err" >&2
		exit 1
	fi
	printf '%s\n' '[warmup] done'
}

# --------------------------------------------------------------------------
# Section 3 helper: raw lean vs. leadin verify for one proof module.
# Args: short proof_file source procs captured_out captured_mod spec_mod
#       proof_mod theorems extra_flag   (extra_flag may be empty)
# Rounds interleave raw/verify/raw/verify so cache/thermal drift affects
# both sides of the comparison instead of masquerading as a difference.
# --------------------------------------------------------------------------
bench_proof_module() {
	local short="$1" proof_file="$2" source="$3" procs="$4"
	local captured_out="$5" captured_mod="$6" spec_mod="$7" proof_mod="$8"
	local theorems="$9" extra_flag="${10}"
	local raw_csv="" verify_csv="" raw_median verify_median
	local r lean_stem receipt_path olean_path
	lean_stem="$(printf '%s' "$proof_mod" | tr '.' '_')"
	receipt_path="$RECEIPT_DIR/${lean_stem}_receipt.json"
	olean_path="$RAW_DIR/${lean_stem}.olean"
	r=1
	while [ "$r" -le "$ROUNDS" ]; do
		rm -f "$olean_path"
		measure_one "raw lean r$r: $proof_file" "$RAW_LEAN_TIMEOUT_S" "raw_${lean_stem}_r$r" \
			lake env lean -o "$olean_path" "$proof_file"
		raw_csv="$(append_csv "$raw_csv" "$LAST_MS")"
		if [ -n "$extra_flag" ]; then
			measure_one "leadin verify r$r: $proof_mod" "$VERIFY_TIMEOUT_S" "verify_${lean_stem}_r$r" \
				"$LEADIN_BIN" verify \
				"--source=$source" "--procs=$procs" "$extra_flag" \
				"--captured-out=$captured_out" "--captured-mod=$captured_mod" \
				"--spec-mod=$spec_mod" "--proof-mod=$proof_mod" \
				"--theorems=$theorems" "--receipt=$receipt_path"
		else
			measure_one "leadin verify r$r: $proof_mod" "$VERIFY_TIMEOUT_S" "verify_${lean_stem}_r$r" \
				"$LEADIN_BIN" verify \
				"--source=$source" "--procs=$procs" \
				"--captured-out=$captured_out" "--captured-mod=$captured_mod" \
				"--spec-mod=$spec_mod" "--proof-mod=$proof_mod" \
				"--theorems=$theorems" "--receipt=$receipt_path"
		fi
		verify_csv="$(append_csv "$verify_csv" "$LAST_MS")"
		r=$((r + 1))
	done
	record_result "raw lean: $proof_file" "$raw_csv"
	raw_median="$STAT_MEDIAN"
	record_result "leadin verify: $proof_mod" "$verify_csv"
	verify_median="$STAT_MEDIAN"
	DERIVED_LINES+=("$short ($proof_mod): leadin verify median / raw lean median = $(ratio2 "$verify_median" "$raw_median")x (verify median ${verify_median}ms vs raw median ${raw_median}ms)")
}

# --------------------------------------------------------------------------
# Markdown summary (paste between the markers into docs/benchmarks.md)
# --------------------------------------------------------------------------
print_summary() {
	local i derived
	printf '%s\n' '===== MARKDOWN SUMMARY (copy below) ====='
	printf '## Leadin speed benchmarks\n\n'
	# shellcheck disable=SC2016 # backticks are literal markdown here
	printf '> Every number is a fresh process (one process, one measurement; no in-process loops), gated before each run on free memory + load average, under a per-command `perl` alarm watchdog. Differences <= the noise floor are not wins.\n\n'
	printf '| Gate | Value |\n'
	printf '| :--- | :--- |\n'
	printf '| Date (UTC) | %s |\n' "$GATE_DATE"
	printf '| macOS | %s |\n' "$GATE_MACOS"
	printf '| CPU | %s (%s cores) |\n' "$GATE_CPU" "$GATE_NCPU"
	printf '| Total RAM | %s MB |\n' "$GATE_TOTAL_MB"
	printf '| Available RAM at start | %s MB (refuse below %s MB) |\n' "$GATE_FREE_MB" "$MIN_FREE_MB"
	printf '| Load average (1 min, start) | %s (refuse above %s) |\n' "$GATE_LOAD1" "${MAX_LOAD1:-$((GATE_NCPU * 2))}"
	printf '| Odin | %s |\n' "$GATE_ODIN"
	printf '| Lean | %s |\n' "$GATE_LEAN"
	printf '| lean-toolchain | %s |\n' "$GATE_TOOLCHAIN"
	printf '| Rounds per benchmark | %s (fresh process each) |\n' "$ROUNDS"
	printf '| Noise floor | median A %sms vs median B %sms -> |delta| = %sms; treat differences <= %sms as noise |\n' "$NOISE_A_MEDIAN" "$NOISE_B_MEDIAN" "$NOISE_FLOOR_MS" "$NOISE_FLOOR_MS"
	# shellcheck disable=SC2016 # backticks are literal markdown here
	printf '| Benchmark temp / logs | `%s` |\n' "$BENCH_TMP"
	printf '\n'
	printf '| Benchmark | min (ms) | median (ms) | max (ms) | samples (ms) |\n'
	printf '| :--- | ---: | ---: | ---: | :--- |\n'
	for i in "${!RESULT_LABELS[@]}"; do
		printf '| %s | %s | %s | %s | %s |\n' "${RESULT_LABELS[$i]}" "${RESULT_MIN[$i]}" "${RESULT_MEDIAN[$i]}" "${RESULT_MAX[$i]}" "${RESULT_SAMPLES[$i]}"
	done
	if [ "${#DERIVED_LINES[@]}" -gt 0 ]; then
		printf '\nDerived (from medians above):\n\n'
		for derived in "${DERIVED_LINES[@]}"; do
			printf -- '- %s\n' "$derived"
		done
	fi
	# shellcheck disable=SC2016 # backticks are literal markdown here
	printf '\nNotes: `leadin audit` is hash/preflight/receipt checking only (no Lake build, no kernel replay), so it is not directly comparable to `verify-all`. `leadin verify` above is warm-cache: capture + preflight + Seatbelt-sandboxed `lake build` + Seatbelt-sandboxed `leadin-audit` + SHA-256 receipt. Raw lean is `lake env lean -o <temp>.olean <Proof.lean>` (pure typecheck/elaboration, imports from the warm `.lake` cache).\n'
	printf '%s\n' '===== END MARKDOWN SUMMARY ====='
}

# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

mkdir -p "$TMP_PARENT" || die "cannot create temp parent $TMP_PARENT"
BENCH_TMP="$(mktemp -d "$TMP_PARENT/leadin-bench.XXXXXX")" || die "cannot create benchmark temp dir under $TMP_PARENT"
CAPTURE_DIR="$BENCH_TMP/capture"
RAW_DIR="$BENCH_TMP/raw-olean"
LOG_DIR="$BENCH_TMP/logs"
RECEIPT_DIR="$BENCH_TMP/verify-receipts"
mkdir -p "$CAPTURE_DIR" "$RAW_DIR" "$LOG_DIR" "$RECEIPT_DIR" || die "cannot create benchmark subdirs under $BENCH_TMP"

preflight

# --- 1. A/B noise floor: two identical commands, interleaved --------------
printf '%s\n' '' '=== 1. A/B noise floor: ./build/leadin audit (A vs B, identical) ==='
A_CSV=""
B_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "noise A r$r: ./build/leadin audit" "$AUDIT_TIMEOUT_S" "noise_a_r$r" "$LEADIN_BIN" audit
	A_CSV="$(append_csv "$A_CSV" "$LAST_MS")"
	measure_one "noise B r$r: ./build/leadin audit" "$AUDIT_TIMEOUT_S" "noise_b_r$r" "$LEADIN_BIN" audit
	B_CSV="$(append_csv "$B_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "noise floor A: ./build/leadin audit" "$A_CSV"
NOISE_A_MEDIAN="$STAT_MEDIAN"
record_result "noise floor B: ./build/leadin audit (identical to A)" "$B_CSV"
NOISE_B_MEDIAN="$STAT_MEDIAN"
if [ "$NOISE_A_MEDIAN" -ge "$NOISE_B_MEDIAN" ]; then
	NOISE_FLOOR_MS=$((NOISE_A_MEDIAN - NOISE_B_MEDIAN))
else
	NOISE_FLOOR_MS=$((NOISE_B_MEDIAN - NOISE_A_MEDIAN))
fi
printf '[noise] median A=%sms median B=%sms noise floor |A-B|=%sms (differences <= this are noise)\n' "$NOISE_A_MEDIAN" "$NOISE_B_MEDIAN" "$NOISE_FLOOR_MS"
DERIVED_LINES+=("Noise floor: |median A - median B| = ${NOISE_FLOOR_MS}ms from identical ./build/leadin audit runs; treat any smaller difference as measurement noise")

# --- 2. leadin capture: Odin AST -> Lean 4 ---------------------------------
printf '%s\n' '' '=== 2. leadin capture (Odin AST -> Lean 4, fresh process each) ==='
EVAL_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "capture r$r: eval.odin tri_and,tri_or,tri_not,ascii_fold" "$CAPTURE_TIMEOUT_S" "capture_eval_r$r" \
		"$LEADIN_BIN" capture "$EVAL_ODIN" \
		--procs=tri_and,tri_or,tri_not,ascii_fold \
		--module=TinyQueryVerified.Stage0.Captured \
		--out="$CAPTURE_DIR/eval_captured.lean"
	EVAL_CSV="$(append_csv "$EVAL_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "leadin capture: eval.odin (tri_and,tri_or,tri_not,ascii_fold)" "$EVAL_CSV"

# --procs=copy_run resolves its callees (ptr_at/load64/store64/move16)
# transitively during capture, matching the Stage8 receipt's proc closure.
SNAPPY_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "capture r$r: snappy.odin copy_run --profile=sep-heap --total-folds" "$CAPTURE_TIMEOUT_S" "capture_snappy_r$r" \
		"$LEADIN_BIN" capture "$SNAPPY_ODIN" \
		--procs=copy_run \
		--profile=sep-heap --total-folds \
		--module=TinyQueryVerified.Stage8.CopyRunCaptured \
		--out="$CAPTURE_DIR/snappy_copy_run_captured.lean"
	SNAPPY_CSV="$(append_csv "$SNAPPY_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "leadin capture: snappy.odin copy_run (--profile=sep-heap --total-folds)" "$SNAPPY_CSV"

if [ ! -s "$CAPTURE_DIR/eval_captured.lean" ]; then
	die "capture produced no output at $CAPTURE_DIR/eval_captured.lean"
fi
if [ ! -s "$CAPTURE_DIR/snappy_copy_run_captured.lean" ]; then
	die "capture produced no output at $CAPTURE_DIR/snappy_copy_run_captured.lean"
fi
printf '[capture] outputs in %s\n' "$CAPTURE_DIR"

# --- 3. Raw lean vs. leadin verify per proof module ------------------------
printf '%s\n' '' '=== 3. Raw lake env lean vs. leadin verify (per-module elaboration overhead) ==='
warmup_lake_cache

# Theorem lists mirror the checked-in receipts exactly (audit.theorems).
STAGE0_THEOREMS="TinyQueryVerified.Stage0.Proof.tri_and_matches_spec,TinyQueryVerified.Stage0.Proof.tri_or_matches_spec,TinyQueryVerified.Stage0.Proof.tri_not_matches_spec,TinyQueryVerified.Stage0.Proof.tri_and_no_ub,TinyQueryVerified.Stage0.Proof.tri_or_no_ub,TinyQueryVerified.Stage0.Proof.tri_not_no_ub,TinyQueryVerified.Stage0.Proof.tri_and_comm,TinyQueryVerified.Stage0.Proof.tri_or_comm,TinyQueryVerified.Stage0.Proof.tri_and_assoc,TinyQueryVerified.Stage0.Proof.tri_or_assoc,TinyQueryVerified.Stage0.Proof.tri_and_idem,TinyQueryVerified.Stage0.Proof.tri_or_idem,TinyQueryVerified.Stage0.Proof.tri_and_absorb,TinyQueryVerified.Stage0.Proof.tri_or_absorb,TinyQueryVerified.Stage0.Proof.tri_demorgan_and,TinyQueryVerified.Stage0.Proof.tri_demorgan_or,TinyQueryVerified.Stage0.Proof.tri_not_not,TinyQueryVerified.Stage0.Proof.tri_and_true,TinyQueryVerified.Stage0.Proof.tri_or_false,TinyQueryVerified.Stage0.Proof.tri_and_false,TinyQueryVerified.Stage0.Proof.tri_or_true,TinyQueryVerified.Stage0.Proof.ascii_fold_matches_spec,TinyQueryVerified.Stage0.Proof.ascii_fold_no_ub,TinyQueryVerified.Stage0.Proof.ascii_fold_idempotent,TinyQueryVerified.Stage0.Proof.ascii_fold_upper,TinyQueryVerified.Stage0.Proof.ascii_fold_non_upper"
bench_proof_module "Stage0" \
	"examples/tinyquery/TinyQueryVerified/Stage0/Proof.lean" \
	"$EVAL_ODIN" \
	"tri_and,tri_or,tri_not,ascii_fold" \
	"examples/tinyquery/TinyQueryVerified/Stage0/Captured.lean" \
	"TinyQueryVerified.Stage0.Captured" \
	"TinyQueryVerified.Stage0.Spec" \
	"TinyQueryVerified.Stage0.Proof" \
	"$STAGE0_THEOREMS" \
	""

STAGE6_SCALARIR_THEOREMS="TinyQueryVerified.Stage6.ScalarIRProof.splitmix64_ir_correspondence,TinyQueryVerified.Stage6.ScalarIRProof.hash_i64_key_ir_correspondence,TinyQueryVerified.Stage6.ScalarIRProof.splitmix64_ir_no_ub,TinyQueryVerified.Stage6.ScalarIRProof.hash_i64_key_ir_no_ub"
bench_proof_module "Stage6/ScalarIR" \
	"examples/tinyquery/TinyQueryVerified/Stage6/ScalarIRProof.lean" \
	"$PROFILE_ODIN" \
	"splitmix64,hash_i64_key" \
	"examples/tinyquery/TinyQueryVerified/Stage6/ScalarIRCaptured.lean" \
	"TinyQueryVerified.Stage6.ScalarIRCaptured" \
	"TinyQueryVerified.Stage6.ScalarIRSpec" \
	"TinyQueryVerified.Stage6.ScalarIRProof" \
	"$STAGE6_SCALARIR_THEOREMS" \
	"--certify-ir"

STAGE7_IEEE754IR_THEOREMS="TinyQueryVerified.Stage7.IEEE754IRProof.f64_is_nan_ir_correspondence,TinyQueryVerified.Stage7.IEEE754IRProof.f64_is_zero_ir_correspondence,TinyQueryVerified.Stage7.IEEE754IRProof.f64_neg_ir_correspondence,TinyQueryVerified.Stage7.IEEE754IRProof.f64_ieee_eq_ir_correspondence,TinyQueryVerified.Stage7.IEEE754IRProof.f64_ieee_eq_ir_matches_ieee754"
bench_proof_module "Stage7/IEEE754IR" \
	"examples/tinyquery/TinyQueryVerified/Stage7/IEEE754IRProof.lean" \
	"examples/tinyquery/f64_order.odin" \
	"f64_is_nan,f64_is_zero,f64_neg,f64_ieee_eq" \
	"examples/tinyquery/TinyQueryVerified/Stage7/IEEE754IRCaptured.lean" \
	"TinyQueryVerified.Stage7.IEEE754IRCaptured" \
	"TinyQueryVerified.Stage7.IEEE754IRSpec" \
	"TinyQueryVerified.Stage7.IEEE754IRProof" \
	"$STAGE7_IEEE754IR_THEOREMS" \
	"--certify-ir"

# --- 4. Full suite: audit vs. verify-all --jobs=8 vs. --jobs=1 -------------
printf '%s\n' '' '=== 4. Full suite: leadin audit vs. leadin verify-all --jobs=8 vs. --jobs=1 ==='
FULL_AUDIT_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "full audit r$r: ./build/leadin audit" "$AUDIT_TIMEOUT_S" "full_audit_r$r" "$LEADIN_BIN" audit
	FULL_AUDIT_CSV="$(append_csv "$FULL_AUDIT_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "./build/leadin audit (full suite, hash+preflight+TCB)" "$FULL_AUDIT_CSV"

# Interleave jobs=8 / jobs=1 rounds so drift hits both; the ratio of the
# medians is the exact parallel speedup of the kernel-audit replay phase.
JOBS8_CSV=""
JOBS1_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "verify-all r$r: --jobs=8" "$VERIFY_ALL_TIMEOUT_S" "verify_all_jobs8_r$r" "$LEADIN_BIN" verify-all --jobs=8
	JOBS8_CSV="$(append_csv "$JOBS8_CSV" "$LAST_MS")"
	measure_one "verify-all r$r: --jobs=1" "$VERIFY_ALL_TIMEOUT_S" "verify_all_jobs1_r$r" "$LEADIN_BIN" verify-all --jobs=1
	JOBS1_CSV="$(append_csv "$JOBS1_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "./build/leadin verify-all --jobs=8 (parallel)" "$JOBS8_CSV"
JOBS8_MEDIAN="$STAT_MEDIAN"
record_result "./build/leadin verify-all --jobs=1 (sequential)" "$JOBS1_CSV"
JOBS1_MEDIAN="$STAT_MEDIAN"
DERIVED_LINES+=("Parallel speedup: verify-all --jobs=1 median ${JOBS1_MEDIAN}ms / --jobs=8 median ${JOBS8_MEDIAN}ms = $(ratio2 "$JOBS1_MEDIAN" "$JOBS8_MEDIAN")x")

print_summary
