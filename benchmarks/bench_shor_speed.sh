#!/usr/bin/env bash
# bench_shor_speed.sh -- the Stage 12 Shor's algorithm speed showdown:
# native Odin vs. pure-kernel Lean 4 proof vs. leadin verify, on the exact
# period-finding + factor-extraction pipeline in examples/quantum/shor.odin.
#
# Follows AGENTS.md section 5 ("A benchmark is one process, one measurement"):
#   * Every timed run below is a FRESH process that measures one thing and
#     exits. Rounds are separate OS processes launched by this shell script;
#     nothing is ever timed in a long in-process loop.
#   * Gate before EACH timed run: available memory and 1-minute load average
#     are checked and the whole suite refuses to continue (exit 2) if memory
#     is critically low or load is insane. OS, CPU model, free RAM, load1,
#     Odin / Lean versions are printed at start and repeated in the summary.
#   * Every timed command runs under a per-command wall-clock watchdog:
#         perl -e 'alarm shift; exec @ARGV' <seconds> <command...>
#     A runaway process is killed by SIGALRM instead of taking the machine.
#   * Noise floor first: two identical `shor_odin_bench` runs (A/B,
#     interleaved round-by-round) are measured before anything else. Any
#     claimed difference at or below |median(A) - median(B)| is just noise.
#
# What is measured (3 fresh-process rounds each; min/median/max reported):
#   0. A/B noise floor:  shor_odin_bench              (A and B, identical)
#   1. leadin capture:   examples/quantum/shor.odin (9 procs -> Lean 4,
#                        --out into the benchmark temp dir)
#   2. Pure kernel:      `lake env lean -o <temp>.olean
#                        examples/quantum/QuantumVerified/ShorProof.lean`
#                        (ZERO Mathlib; preflight rejects `import Mathlib`)
#   3. leadin verify:    QuantumVerified.ShorProof (capture + preflight +
#                        Seatbelt sandbox + kernel audit + SHA-256 receipt
#                        into the temp dir; theorem names read dynamically
#                        from examples/quantum/shor_receipt.json)
#   4. leadin audit:     --receipts=examples/quantum/shor_receipt.json
#                        (cryptographic re-verification)
#   5. Native Odin:      shor_odin_bench (-o:speed): cf_find_period +
#                        shor_extract_factor on N=15/21/35 plus 100,000
#                        pipeline/gate iterations, importing the real procs
#                        from examples/quantum/shor.odin
#
# Ratios printed from the medians (numerator / denominator):
#   * leadin verify / pure-kernel elaboration (same proof, overhead factor)
#   * pure-kernel elaboration / native Odin bench (DIFFERENT work -- proof
#     elaboration vs. 100,000 pipeline iterations; descriptive only)
#
# Notes / preconditions:
#   * Run from anywhere; the script cd's to the repo root (its parent dir's
#     parent). ./build/leadin must already be built (odin build trusted/cli
#     -vet -out:build/leadin).
#   * Untimed setup (gated, watchdog-bounded, never reported as a timing):
#     build shor_odin_bench into the temp dir, then ONE fresh
#     `lake build QuantumVerified leadin-audit` so the Lake cache is warm.
#   * `leadin capture` writes only into the temp dir. `leadin verify` uses
#     the canonical captured-out path (the only way the sandboxed
#     `lake build <proof-mod>` sees the file it names) but writes its
#     receipt into the benchmark temp dir, never over the checked-in
#     `examples/quantum/shor_receipt.json`. Raw lean writes its .olean to
#     the temp dir too. Per-run stdout/stderr logs are kept under the
#     printed benchmark temp dir. Every Odin bench log is asserted to
#     contain its `SHOR_ODIN_BENCH OK factors=3|15,7|21,7|35 ...` marker,
#     so a fast-but-wrong run can never enter the table.
#   * Theorem list for `leadin verify`: by default extracted at runtime
#     from the checked-in receipt's `audit.theorems[].name` entries (the
#     proof module is authored independently of this script), overridable
#     with LEADIN_SHOR_BENCH_THEOREMS. The optional --spec-mod is likewise
#     derived from the receipt's first `audit.spec_modules` entry, omitted
#     when the receipt has none, overridable with
#     LEADIN_SHOR_BENCH_SPEC_MOD (set it empty to force no spec module).
#   * Outputs a Markdown block at the end (delimited by MARKDOWN SUMMARY
#     markers) ready to paste into docs/benchmarks.md.
#
# Environment overrides (all optional):
#   LEADIN_SHOR_BENCH_ROUNDS            rounds per benchmark (default 3)
#   LEADIN_SHOR_BENCH_MIN_FREE_MB       refuse below this available RAM (2048)
#   LEADIN_SHOR_BENCH_MAX_LOAD1         refuse above this load1 (default 2*ncpu)
#   LEADIN_SHOR_BENCH_BUILD_TIMEOUT_S   watchdog per untimed build   (default 600)
#   LEADIN_SHOR_BENCH_CAPTURE_TIMEOUT_S watchdog per capture run     (default 120)
#   LEADIN_SHOR_BENCH_RAW_LEAN_TIMEOUT_S watchdog per raw lean run   (default 1200)
#   LEADIN_SHOR_BENCH_VERIFY_TIMEOUT_S  watchdog per verify run      (default 1800)
#   LEADIN_SHOR_BENCH_AUDIT_TIMEOUT_S   watchdog per audit run       (default 600)
#   LEADIN_SHOR_BENCH_ODIN_TIMEOUT_S    watchdog per Odin bench run  (default 120)
#   LEADIN_SHOR_BENCH_TMPPARENT         parent for the temp dir (see below)
#   LEADIN_SHOR_BENCH_THEOREMS          comma list for --theorems= (default: from receipt)
#   LEADIN_SHOR_BENCH_SPEC_MOD          --spec-mod value (default: first from receipt, or none)
#   LEADIN_BIN                          CLI binary (default ./build/leadin)
#
# No `set -e`: failures are checked explicitly so a failed run prints its
# captured log tail and aborts the suite fail-closed instead of producing a
# table of meaningless timings. `set -u` is kept. Bash 3.2 compatible
# (stock macOS /bin/bash): no associative arrays, no namerefs, no mapfile.

set -u

# --------------------------------------------------------------------------
# Configuration
# --------------------------------------------------------------------------

ROUNDS="${LEADIN_SHOR_BENCH_ROUNDS:-3}"
MIN_FREE_MB="${LEADIN_SHOR_BENCH_MIN_FREE_MB:-2048}"
MAX_LOAD1="${LEADIN_SHOR_BENCH_MAX_LOAD1:-}"
BUILD_TIMEOUT_S="${LEADIN_SHOR_BENCH_BUILD_TIMEOUT_S:-600}"
CAPTURE_TIMEOUT_S="${LEADIN_SHOR_BENCH_CAPTURE_TIMEOUT_S:-120}"
RAW_LEAN_TIMEOUT_S="${LEADIN_SHOR_BENCH_RAW_LEAN_TIMEOUT_S:-1200}"
VERIFY_TIMEOUT_S="${LEADIN_SHOR_BENCH_VERIFY_TIMEOUT_S:-1800}"
AUDIT_TIMEOUT_S="${LEADIN_SHOR_BENCH_AUDIT_TIMEOUT_S:-600}"
ODIN_BENCH_TIMEOUT_S="${LEADIN_SHOR_BENCH_ODIN_TIMEOUT_S:-120}"

LEADIN_BIN="${LEADIN_BIN:-./build/leadin}"
SHOR_RECEIPT="examples/quantum/shor_receipt.json"
SHOR_PROCS="gcd_u64,mod_pow,shor_extract_factor,cf_find_period,hadamard_pair,phase_s_gate,pauli_z_gate,cnot_quad,shor_oracle_basis"

# shellcheck disable=SC1007 # CDPATH= is the intentional empty-env idiom for cd
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(dirname -- "$SCRIPT_DIR")"
cd "$REPO_ROOT" || exit 1

# Benchmark temp dir: prefer the shared opencode temp root, else $TMPDIR.
DEFAULT_TMPROOT="/private/var/folders/yd/qy2_4vk13kq_b0dsnv_71wvr0000gn/T/opencode"
if [ -n "${LEADIN_SHOR_BENCH_TMPPARENT:-}" ]; then
	TMP_PARENT="$LEADIN_SHOR_BENCH_TMPPARENT"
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
SHOR_THEOREMS=""
SHOR_SPEC_MOD=""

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

# Theorem names from the checked-in receipt's audit.theorems[] (the proof
# module is authored independently of this script, so the receipt -- which
# `leadin audit` cryptographically binds to the proof -- is the source of
# truth for the --theorems list `leadin verify` must be handed).
receipt_theorems() {
	# shellcheck disable=SC2016 # $1/@names are perl's, not the shell's
	perl -0777 -ne 'my @names; while (/"name"\s*:\s*"(QuantumVerified\.ShorProof\.[^"]+)"/g) { push @names, $1 } print join(",", @names)' "$SHOR_RECEIPT"
}

# First audit.spec_modules entry from the receipt, empty if there is none.
receipt_first_spec_mod() {
	# shellcheck disable=SC2016 # $1 is perl's, not the shell's
	perl -0777 -ne 'if (/"spec_modules"\s*:\s*\[([^\]]*)\]/) { my $list = $1; if ($list =~ /"([^"]+)"/) { print $1 } }' "$SHOR_RECEIPT"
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

# A timed bench that exits 0 but printed the wrong marker is not a result.
check_marker() {
	local file="$1" marker="$2"
	if ! grep -Fq -- "$marker" "$file"; then
		printf 'FAILED: %s does not contain "%s" (fast-but-wrong runs never enter the table)\n' "$file" "$marker" >&2
		printf '%s\n' '--- stdout ---' >&2
		cat "$file" >&2
		exit 1
	fi
}

# --------------------------------------------------------------------------
# Preflight + gate snapshot (untimed; happens once, before any measurement)
# --------------------------------------------------------------------------

preflight() {
	local v
	case "$ROUNDS" in
		''|*[!0-9]*) die "LEADIN_SHOR_BENCH_ROUNDS must be a positive integer, got '$ROUNDS'" ;;
	esac
	if [ "$ROUNDS" -lt 1 ]; then
		die "LEADIN_SHOR_BENCH_ROUNDS must be >= 1, got '$ROUNDS'"
	fi
	case "$MIN_FREE_MB" in
		''|*[!0-9]*) die "LEADIN_SHOR_BENCH_MIN_FREE_MB must be a non-negative integer, got '$MIN_FREE_MB'" ;;
	esac

	require_command perl
	require_command awk
	require_command sort
	require_command tail
	require_command grep
	require_command odin
	require_command lake
	if [ ! -x "$LEADIN_BIN" ]; then
		die "$LEADIN_BIN is not executable -- build it first: odin build trusted/cli -vet -out:build/leadin"
	fi

	require_file lean-toolchain
	require_file benchmarks/quantum/shor_odin_bench.odin
	require_file examples/quantum/shor.odin
	require_file examples/quantum/QuantumVerified/ShorCaptured.lean
	require_file examples/quantum/QuantumVerified/ShorProof.lean
	require_file "$SHOR_RECEIPT"

	# The pure-kernel row is ZERO Mathlib by contract; fail closed here
	# rather than silently timing a Mathlib-importing proof.
	if grep -Eq '^import[[:space:]]+Mathlib' examples/quantum/QuantumVerified/ShorProof.lean; then
		die "examples/quantum/QuantumVerified/ShorProof.lean imports Mathlib -- the pure-kernel row must be ZERO Mathlib"
	fi

	# Theorem list + optional spec module for `leadin verify` (see header).
	if [ -n "${LEADIN_SHOR_BENCH_THEOREMS:-}" ]; then
		SHOR_THEOREMS="$LEADIN_SHOR_BENCH_THEOREMS"
	else
		SHOR_THEOREMS="$(receipt_theorems)"
	fi
	if [ -z "$SHOR_THEOREMS" ]; then
		die "no QuantumVerified.ShorProof theorems found in $SHOR_RECEIPT -- set LEADIN_SHOR_BENCH_THEOREMS=t1,t2,... explicitly"
	fi
	if [ -z "${LEADIN_SHOR_BENCH_SPEC_MOD+x}" ]; then
		SHOR_SPEC_MOD="$(receipt_first_spec_mod)"
	else
		SHOR_SPEC_MOD="$LEADIN_SHOR_BENCH_SPEC_MOD"
	fi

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

	printf '%s\n' '=== Shor speed showdown (AGENTS.md section 5) ==='
	printf '[gate] date(UTC)=%s macos=%s cpu=%s ncpu=%s\n' "$GATE_DATE" "$GATE_MACOS" "$GATE_CPU" "$GATE_NCPU"
	printf '[gate] total RAM=%sMB available(start)=%sMB load1(start)=%s (refuse if available <%sMB or load1 >%s)\n' "$GATE_TOTAL_MB" "$GATE_FREE_MB" "$GATE_LOAD1" "$MIN_FREE_MB" "${MAX_LOAD1:-$((GATE_NCPU * 2))}"
	printf '[gate] odin=%s\n' "$GATE_ODIN"
	printf '[gate] lean=%s toolchain=%s\n' "$GATE_LEAN" "$GATE_TOOLCHAIN"
	printf '[bench] repo=%s rounds=%s temp=%s logs=%s\n' "$REPO_ROOT" "$ROUNDS" "$BENCH_TMP" "$LOG_DIR"
	printf '[bench] verify theorems=%s spec-mod=%s\n' "$SHOR_THEOREMS" "${SHOR_SPEC_MOD:-<none>}"
	gate_check "preflight"
}

# Untimed setup (gated, watchdog-bounded fresh processes): build the Odin
# bench into the temp dir, then warm the Lake cache with QuantumVerified
# + leadin-audit. Setup is never reported as timing.
build_binaries() {
	local status
	printf '%s\n' '[build] NOT a measurement: odin build shor_odin_bench (-o:speed) into the temp dir'
	gate_check "build shor_odin_bench"
	perl -e 'alarm shift; exec @ARGV' "$BUILD_TIMEOUT_S" \
		odin build benchmarks/quantum/shor_odin_bench.odin -file -vet -o:speed \
		-out:"$ODIN_BENCH_BIN" >"$LOG_DIR/build_odin.out" 2>"$LOG_DIR/build_odin.err"
	status=$?
	if [ "$status" -ne 0 ] || [ ! -x "$ODIN_BENCH_BIN" ]; then
		printf 'FAILED: build shor_odin_bench (exit %s)\n' "$status" >&2
		tail -n 50 "$LOG_DIR/build_odin.out" >&2
		tail -n 50 "$LOG_DIR/build_odin.err" >&2
		exit 1
	fi
	printf '%s\n' '[build] NOT a measurement: lake build QuantumVerified leadin-audit (warm Lake cache)'
	gate_check "build QuantumVerified + warm cache"
	perl -e 'alarm shift; exec @ARGV' "$BUILD_TIMEOUT_S" \
		lake build QuantumVerified leadin-audit >"$LOG_DIR/build_lean.out" 2>"$LOG_DIR/build_lean.err"
	status=$?
	if [ "$status" -ne 0 ]; then
		printf 'FAILED: lake build QuantumVerified leadin-audit (exit %s)\n' "$status" >&2
		tail -n 50 "$LOG_DIR/build_lean.out" >&2
		tail -n 50 "$LOG_DIR/build_lean.err" >&2
		exit 1
	fi
	printf '%s\n' '[build] done'
}

# --------------------------------------------------------------------------
# Markdown summary (paste between the markers into docs/benchmarks.md)
# --------------------------------------------------------------------------
print_summary() {
	local i derived
	printf '%s\n' '===== MARKDOWN SUMMARY (copy below) ====='
	printf '## Shor speed showdown benchmarks\n\n'
	# shellcheck disable=SC2016 # backticks are literal markdown here
	printf '> Every number is a fresh process (one process, one measurement; no in-process loops), gated before each run on free memory + load average, under a per-command `perl` alarm watchdog. Differences <= the noise floor are not wins. Ratios are median(numerator) / median(denominator).\n\n'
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
	printf '\nNotes: the Odin bench imports the real `cf_find_period` / `shor_extract_factor` / `mod_pow` / gate procs from `examples/quantum/shor.odin`, runs the period-finding + extraction pipeline on N=15, 21, 35 (asserting factors 3|15, 7|21, 7|35) plus 100,000 verified pipeline/gate iterations per run, and asserts its checksum on stdout; the y values are the QFT peaks nearest k*Q/r for which the current `cf_find_period` returns the true period (the nominal y=4/11/171 triples return no period and are documented in the bench source). The pure-kernel row is `lake env lean -o <temp>.olean examples/quantum/QuantumVerified/ShorProof.lean` (ZERO Mathlib) against the warm Lake cache. `leadin capture` writes only into the temp dir. `leadin verify` is warm-cache: capture + preflight + Seatbelt-sandboxed `lake build` + Seatbelt-sandboxed `leadin-audit` + SHA-256 receipt into the temp dir. `leadin audit --receipts=examples/quantum/shor_receipt.json` is hash/preflight/receipt checking only (no Lake build, no kernel replay), so it is not directly comparable to the proof rows, and the Odin row measures 100,000 pipeline iterations rather than proof elaboration.\n'
	printf '%s\n' '===== END MARKDOWN SUMMARY ====='
}

# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

mkdir -p "$TMP_PARENT" || die "cannot create temp parent $TMP_PARENT"
BENCH_TMP="$(mktemp -d "$TMP_PARENT/leadin-shor-bench.XXXXXX")" || die "cannot create benchmark temp dir under $TMP_PARENT"
BIN_DIR="$BENCH_TMP/bin"
CAPTURE_DIR="$BENCH_TMP/capture"
RAW_DIR="$BENCH_TMP/raw-olean"
LOG_DIR="$BENCH_TMP/logs"
RECEIPT_DIR="$BENCH_TMP/verify-receipts"
mkdir -p "$BIN_DIR" "$CAPTURE_DIR" "$RAW_DIR" "$LOG_DIR" "$RECEIPT_DIR" || die "cannot create benchmark subdirs under $BENCH_TMP"
ODIN_BENCH_BIN="$BIN_DIR/shor_odin_bench"

preflight
build_binaries

# --- 0. A/B noise floor: two identical binaries, interleaved ---------------
printf '%s\n' '' '=== 0. A/B noise floor: shor_odin_bench (A vs B, identical) ==='
A_CSV=""
B_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "noise A r$r: shor_odin_bench" "$ODIN_BENCH_TIMEOUT_S" "noise_a_r$r" "$ODIN_BENCH_BIN"
	A_CSV="$(append_csv "$A_CSV" "$LAST_MS")"
	measure_one "noise B r$r: shor_odin_bench" "$ODIN_BENCH_TIMEOUT_S" "noise_b_r$r" "$ODIN_BENCH_BIN"
	B_CSV="$(append_csv "$B_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "noise floor A: shor_odin_bench" "$A_CSV"
NOISE_A_MEDIAN="$STAT_MEDIAN"
record_result "noise floor B: shor_odin_bench (identical to A)" "$B_CSV"
NOISE_B_MEDIAN="$STAT_MEDIAN"
if [ "$NOISE_A_MEDIAN" -ge "$NOISE_B_MEDIAN" ]; then
	NOISE_FLOOR_MS=$((NOISE_A_MEDIAN - NOISE_B_MEDIAN))
else
	NOISE_FLOOR_MS=$((NOISE_B_MEDIAN - NOISE_A_MEDIAN))
fi
printf '[noise] median A=%sms median B=%sms noise floor |A-B|=%sms (differences <= this are noise)\n' "$NOISE_A_MEDIAN" "$NOISE_B_MEDIAN" "$NOISE_FLOOR_MS"
DERIVED_LINES+=("Noise floor: |median A - median B| = ${NOISE_FLOOR_MS}ms from identical shor_odin_bench runs; treat any smaller difference as measurement noise")

# --- 1. leadin capture: shor.odin (9 procs -> Lean 4, temp out) -------------
printf '%s\n' '' '=== 1. leadin capture (Odin AST -> Lean 4, fresh process each) ==='
CAPTURE_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	rm -f "$CAPTURE_DIR/shor_captured.lean"
	measure_one "capture r$r: shor.odin (9 procs)" "$CAPTURE_TIMEOUT_S" "capture_shor_r$r" \
		"$LEADIN_BIN" capture examples/quantum/shor.odin \
		"--procs=$SHOR_PROCS" \
		--module=QuantumVerified.ShorCaptured \
		--out="$CAPTURE_DIR/shor_captured.lean"
	CAPTURE_CSV="$(append_csv "$CAPTURE_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "leadin capture: shor.odin (9 procs -> Lean 4, temp out)" "$CAPTURE_CSV"
if [ ! -s "$CAPTURE_DIR/shor_captured.lean" ]; then
	die "capture produced no output at $CAPTURE_DIR/shor_captured.lean"
fi
printf '[capture] output in %s\n' "$CAPTURE_DIR"

# --- 2+3. Pure-kernel elaboration vs. leadin verify (interleaved) ----------
printf '%s\n' '' '=== 2+3. Pure Lean 4 kernel elaboration vs. leadin verify: QuantumVerified.ShorProof ==='
RAW_CSV=""
VERIFY_CSV=""
RECEIPT_PATH="$RECEIPT_DIR/shor_receipt.json"
OLEAN_PATH="$RAW_DIR/QuantumVerified_ShorProof.olean"
r=1
while [ "$r" -le "$ROUNDS" ]; do
	rm -f "$OLEAN_PATH"
	measure_one "raw lean r$r: QuantumVerified/ShorProof.lean" "$RAW_LEAN_TIMEOUT_S" "raw_shorproof_r$r" \
		lake env lean -o "$OLEAN_PATH" examples/quantum/QuantumVerified/ShorProof.lean
	RAW_CSV="$(append_csv "$RAW_CSV" "$LAST_MS")"
	rm -f "$RECEIPT_PATH"
	if [ -n "$SHOR_SPEC_MOD" ]; then
		measure_one "leadin verify r$r: QuantumVerified.ShorProof" "$VERIFY_TIMEOUT_S" "verify_shorproof_r$r" \
			"$LEADIN_BIN" verify \
			--source=examples/quantum/shor.odin \
			"--procs=$SHOR_PROCS" \
			--captured-out=examples/quantum/QuantumVerified/ShorCaptured.lean \
			--captured-mod=QuantumVerified.ShorCaptured \
			--spec-mod="$SHOR_SPEC_MOD" \
			--proof-mod=QuantumVerified.ShorProof \
			"--theorems=$SHOR_THEOREMS" \
			"--receipt=$RECEIPT_PATH"
	else
		measure_one "leadin verify r$r: QuantumVerified.ShorProof" "$VERIFY_TIMEOUT_S" "verify_shorproof_r$r" \
			"$LEADIN_BIN" verify \
			--source=examples/quantum/shor.odin \
			"--procs=$SHOR_PROCS" \
			--captured-out=examples/quantum/QuantumVerified/ShorCaptured.lean \
			--captured-mod=QuantumVerified.ShorCaptured \
			--proof-mod=QuantumVerified.ShorProof \
			"--theorems=$SHOR_THEOREMS" \
			"--receipt=$RECEIPT_PATH"
	fi
	VERIFY_CSV="$(append_csv "$VERIFY_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "pure Lean 4 kernel (ZERO Mathlib): lake env lean -o <temp>.olean QuantumVerified/ShorProof.lean" "$RAW_CSV"
RAW_MEDIAN="$STAT_MEDIAN"
record_result "leadin verify: QuantumVerified.ShorProof" "$VERIFY_CSV"
VERIFY_MEDIAN="$STAT_MEDIAN"

# --- 4. Cryptographic re-verification: leadin audit on the receipt ----------
printf '%s\n' '' '=== 4. leadin audit --receipts=examples/quantum/shor_receipt.json ==='
AUDIT_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "audit r$r: leadin audit --receipts=shor_receipt.json" "$AUDIT_TIMEOUT_S" "audit_receipt_r$r" \
		"$LEADIN_BIN" audit --receipts=examples/quantum/shor_receipt.json
	AUDIT_CSV="$(append_csv "$AUDIT_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "leadin audit: --receipts=examples/quantum/shor_receipt.json" "$AUDIT_CSV"

# --- 5. Native Odin bench ----------------------------------------------------
printf '%s\n' '' '=== 5. Native Odin: shor_odin_bench (-o:speed, 100,000 iterations) ==='
ODIN_BENCH_CSV=""
r=1
while [ "$r" -le "$ROUNDS" ]; do
	measure_one "odin bench r$r: shor_odin_bench (100,000 iterations)" "$ODIN_BENCH_TIMEOUT_S" "odin_bench_r$r" "$ODIN_BENCH_BIN"
	ODIN_BENCH_CSV="$(append_csv "$ODIN_BENCH_CSV" "$LAST_MS")"
	r=$((r + 1))
done
record_result "native Odin bench (-o:speed): shor_odin_bench, 100,000 iterations" "$ODIN_BENCH_CSV"
ODIN_BENCH_MEDIAN="$STAT_MEDIAN"

# --- Assert every Odin bench run really factored N=15/21/35 -----------------
printf '%s\n' '' '=== Asserting Odin bench markers: factors=3|15,7|21,7|35 ==='
SHOR_MARKER="SHOR_ODIN_BENCH OK factors=3|15,7|21,7|35 iterations=100000 checksum=8271856"
r=1
while [ "$r" -le "$ROUNDS" ]; do
	check_marker "$LOG_DIR/noise_a_r$r.out" "$SHOR_MARKER"
	check_marker "$LOG_DIR/noise_b_r$r.out" "$SHOR_MARKER"
	check_marker "$LOG_DIR/odin_bench_r$r.out" "$SHOR_MARKER"
	r=$((r + 1))
done
printf '%s\n' '[assert] all Odin bench logs contain factors=3|15,7|21,7|35 iterations=100000 checksum=8271856'

# --- Derived ratios (medians) -------------------------------------------------
DERIVED_LINES+=("leadin verify / pure-kernel elaboration = $(ratio2 "$VERIFY_MEDIAN" "$RAW_MEDIAN")x (verify median ${VERIFY_MEDIAN}ms vs pure-kernel median ${RAW_MEDIAN}ms; same proof, so this is the capture+sandbox+audit+receipt overhead)")
DERIVED_LINES+=("pure-kernel elaboration / native Odin bench = $(ratio2 "$RAW_MEDIAN" "$ODIN_BENCH_MEDIAN")x (pure-kernel median ${RAW_MEDIAN}ms vs Odin bench median ${ODIN_BENCH_MEDIAN}ms; DIFFERENT work -- proof elaboration vs 100,000 pipeline iterations -- descriptive only, not a speedup claim)")

print_summary
