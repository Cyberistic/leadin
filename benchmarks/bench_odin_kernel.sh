#!/usr/bin/env bash
# bench_odin_kernel.sh -- Stage 14 Odin independent Lean 4 kernel benchmarks.
#
# Follows AGENTS.md section 5 ("A benchmark is one process, one measurement"):
#   * Every timed run is a FRESH OS process via perl wall-clock watchdog.
#   * Gate check (free RAM >= 2048 MiB, load1 <= 2*ncpu) before EACH run.
#   * Interleaved A/B noise-floor check first on identical binaries/inputs.
#   * 3 fresh-process rounds per configuration (min/median/max ms reported).
#   * Peak RSS measured via `/usr/bin/time -l` (macOS).
#
# Measures Stage0, ChaCha20, BB5 (47,176,870-step champion), Poseidon ZKP, and Shor across:
#   - ASCII `.export` (--jobs=1 vs --jobs=N)
#   - Binary `LDX1` `.ldx` (--jobs=1 vs --jobs=N)

set -u

ROUNDS="${LEADIN_KERNEL_BENCH_ROUNDS:-3}"
MIN_FREE_MB="${LEADIN_KERNEL_BENCH_MIN_FREE_MB:-2048}"
MAX_LOAD1="${LEADIN_KERNEL_BENCH_MAX_LOAD1:-}"
TIMEOUT_S="${LEADIN_KERNEL_BENCH_TIMEOUT_S:-120}"

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(dirname -- "$SCRIPT_DIR")"
cd "$REPO_ROOT" || exit 1

KERNEL_BIN="./build/odin-kernel"
EXPORTER_BIN=".lake/build/bin/leadin-export"
[ -x "$KERNEL_BIN" ] || { echo "missing $KERNEL_BIN" >&2; exit 1; }
[ -x "$EXPORTER_BIN" ] || { echo "missing $EXPORTER_BIN" >&2; exit 1; }

TMPDIR_BENCH="$(mktemp -d "${TMPDIR:-/tmp}/odin_kernel_bench.XXXXXX")"
LOG_DIR="$TMPDIR_BENCH/logs"
mkdir -p "$LOG_DIR"
trap 'rm -rf "$TMPDIR_BENCH"' EXIT

now_ms() {
	perl -MTime::HiRes=gettimeofday -e 'my ($s,$u)=gettimeofday; printf "%d\n", ($s*1000)+int($u/1000)'
}

cpu_count() {
	sysctl -n hw.ncpu 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1
}

available_memory_mb() {
	local page_size pages
	page_size="$(sysctl -n hw.pagesize 2>/dev/null)"
	pages="$(vm_stat 2>/dev/null | awk '/Pages free:/{f=$3} /Pages inactive:/{i=$3} /Pages speculative:/{s=$3} END{gsub(/\./,"",f); gsub(/\./,"",i); gsub(/\./,"",s); print f+i+s}')"
	awk -v p="$pages" -v sz="$page_size" 'BEGIN{printf "%d", (p*sz)/1048576}'
}

total_memory_mb() {
	local memsize
	memsize="$(sysctl -n hw.memsize 2>/dev/null)"
	awk -v m="$memsize" 'BEGIN{printf "%d", m/1048576}'
}

load_average_1() {
	sysctl -n vm.loadavg 2>/dev/null | awk '{print $2}'
}

gate_check() {
	local label="$1"
	local free_mb load1 ncpu max_load
	free_mb="$(available_memory_mb)" || exit 2
	load1="$(load_average_1)" || exit 2
	ncpu="$(cpu_count)"
	if [ -n "$MAX_LOAD1" ]; then
		max_load="$MAX_LOAD1"
	else
		max_load=$((ncpu * 2))
	fi
	if [ "$free_mb" -lt "$MIN_FREE_MB" ]; then
		printf 'REFUSING TO RUN %s: free=%sMB < %sMB\n' "$label" "$free_mb" "$MIN_FREE_MB" >&2
		exit 2
	fi
	if awk -v l="$load1" -v m="$max_load" 'BEGIN{exit !(l > m)}'; then
		printf 'REFUSING TO RUN %s: load1=%s > %s\n' "$label" "$load1" "$max_load" >&2
		exit 2
	fi
}

NCPU="$(cpu_count)"
JOBS="${LEADIN_KERNEL_BENCH_JOBS:-$NCPU}"

echo "=== System & Gate Info ==="
echo "Date (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "OS: $(sw_vers -productName) $(sw_vers -productVersion) ($(sw_vers -buildVersion))"
echo "CPU: $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m) ($NCPU cores)"
echo "RAM: total=$(total_memory_mb)MB, available=$(available_memory_mb)MB (gate >= ${MIN_FREE_MB}MB)"
echo "Load1: $(load_average_1) (gate <= $((NCPU * 2)))"
echo "Odin: $(odin version | head -n 1)"
echo "Lean: $(lean --version | head -n 1)"
echo "Rounds: $ROUNDS | Parallel jobs: $JOBS"

echo ""
echo "=== Untimed Export Setup ==="
gate_check "export_stage0"
lake env "$EXPORTER_BIN" --proof-mod=TinyQueryVerified.Stage0.Proof \
  --theorems=TinyQueryVerified.Stage0.Proof.tri_and_comm,TinyQueryVerified.Stage0.Proof.tri_or_comm,TinyQueryVerified.Stage0.Proof.tri_demorgan_and,TinyQueryVerified.Stage0.Proof.tri_not_not,TinyQueryVerified.Stage0.Proof.tri_and_assoc \
  --out="$TMPDIR_BENCH/stage0.export"
lake env "$EXPORTER_BIN" --proof-mod=TinyQueryVerified.Stage0.Proof \
  --theorems=TinyQueryVerified.Stage0.Proof.tri_and_comm,TinyQueryVerified.Stage0.Proof.tri_or_comm,TinyQueryVerified.Stage0.Proof.tri_demorgan_and,TinyQueryVerified.Stage0.Proof.tri_not_not,TinyQueryVerified.Stage0.Proof.tri_and_assoc \
  --out="$TMPDIR_BENCH/stage0.ldx"

gate_check "export_chacha"
lake env "$EXPORTER_BIN" --proof-mod=CryptoVerified.ChaCha20Proof \
  --theorems=CryptoVerified.ChaCha20Proof.quarter_round_no_ub,CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector \
  --out="$TMPDIR_BENCH/chacha.export"
lake env "$EXPORTER_BIN" --proof-mod=CryptoVerified.ChaCha20Proof \
  --theorems=CryptoVerified.ChaCha20Proof.quarter_round_no_ub,CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector \
  --out="$TMPDIR_BENCH/chacha.ldx"

gate_check "export_bb5"
lake env "$EXPORTER_BIN" --proof-mod=BB5Verified.ChampionProof \
  --theorems=BB5Verified.ChampionProof.bb5_trans_no_ub,BB5Verified.ChampionProof.halts_in_deterministic,BB5Verified.ChampionProof.macro_step_mod0,BB5Verified.ChampionProof.bb5_champion_halts_47176870 \
  --out="$TMPDIR_BENCH/bb5.export"
lake env "$EXPORTER_BIN" --proof-mod=BB5Verified.ChampionProof \
  --theorems=BB5Verified.ChampionProof.bb5_trans_no_ub,BB5Verified.ChampionProof.halts_in_deterministic,BB5Verified.ChampionProof.macro_step_mod0,BB5Verified.ChampionProof.bb5_champion_halts_47176870 \
  --out="$TMPDIR_BENCH/bb5.ldx"

gate_check "export_zkp"
lake env "$EXPORTER_BIN" --proof-mod=ZkpVerified.PoseidonProof \
  --theorems=ZkpVerified.PoseidonProof.bb_add_exact_and_canon,ZkpVerified.PoseidonProof.bb_sub_exact_and_canon,ZkpVerified.PoseidonProof.bb_mul_exact_and_canon,ZkpVerified.PoseidonProof.bb_add_comm_and_cancel,ZkpVerified.PoseidonProof.bb_mul_comm_and_distrib,ZkpVerified.PoseidonProof.bb_sbox7_exact_and_canon,ZkpVerified.PoseidonProof.poseidon_mds4_invertible,ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon \
  --out="$TMPDIR_BENCH/zkp.export"
lake env "$EXPORTER_BIN" --proof-mod=ZkpVerified.PoseidonProof \
  --theorems=ZkpVerified.PoseidonProof.bb_add_exact_and_canon,ZkpVerified.PoseidonProof.bb_sub_exact_and_canon,ZkpVerified.PoseidonProof.bb_mul_exact_and_canon,ZkpVerified.PoseidonProof.bb_add_comm_and_cancel,ZkpVerified.PoseidonProof.bb_mul_comm_and_distrib,ZkpVerified.PoseidonProof.bb_sbox7_exact_and_canon,ZkpVerified.PoseidonProof.poseidon_mds4_invertible,ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon \
  --out="$TMPDIR_BENCH/zkp.ldx"

gate_check "export_shor"
lake env "$EXPORTER_BIN" --proof-mod=QuantumVerified.ShorProof \
  --theorems=QuantumVerified.ShorProof.gcd_u64_eq_nat_gcd,QuantumVerified.ShorProof.gcd_u64_divides_both,QuantumVerified.ShorProof.mod_pow_exact,QuantumVerified.ShorProof.shor_extract_factor_sound,QuantumVerified.ShorProof.cf_find_period_sound,QuantumVerified.ShorProof.hadamard_unitary,QuantumVerified.ShorProof.phase_s_unitary_and_order4,QuantumVerified.ShorProof.cnot_unitary_and_involution,QuantumVerified.ShorProof.shor_oracle_reversible_involution,QuantumVerified.ShorProof.qft_period4_interference,QuantumVerified.ShorProof.shor_end_to_end_15_and_21 \
  --out="$TMPDIR_BENCH/shor.export"
lake env "$EXPORTER_BIN" --proof-mod=QuantumVerified.ShorProof \
  --theorems=QuantumVerified.ShorProof.gcd_u64_eq_nat_gcd,QuantumVerified.ShorProof.gcd_u64_divides_both,QuantumVerified.ShorProof.mod_pow_exact,QuantumVerified.ShorProof.shor_extract_factor_sound,QuantumVerified.ShorProof.cf_find_period_sound,QuantumVerified.ShorProof.hadamard_unitary,QuantumVerified.ShorProof.phase_s_unitary_and_order4,QuantumVerified.ShorProof.cnot_unitary_and_involution,QuantumVerified.ShorProof.shor_oracle_reversible_involution,QuantumVerified.ShorProof.qft_period4_interference,QuantumVerified.ShorProof.shor_end_to_end_15_and_21 \
  --out="$TMPDIR_BENCH/shor.ldx"

STAGE0_LINES=$(wc -l < "$TMPDIR_BENCH/stage0.export" | tr -d ' ')
CHACHA_LINES=$(wc -l < "$TMPDIR_BENCH/chacha.export" | tr -d ' ')
BB5_LINES=$(wc -l < "$TMPDIR_BENCH/bb5.export" | tr -d ' ')
ZKP_LINES=$(wc -l < "$TMPDIR_BENCH/zkp.export" | tr -d ' ')
SHOR_LINES=$(wc -l < "$TMPDIR_BENCH/shor.export" | tr -d ' ')
echo "Export sizes: Stage0=${STAGE0_LINES} lines / $(wc -c < "$TMPDIR_BENCH/stage0.ldx" | tr -d ' ')B LDX1; ChaCha20=${CHACHA_LINES} lines / $(wc -c < "$TMPDIR_BENCH/chacha.ldx" | tr -d ' ')B LDX1; BB5=${BB5_LINES} lines / $(wc -c < "$TMPDIR_BENCH/bb5.ldx" | tr -d ' ')B LDX1; ZKP=${ZKP_LINES} lines / $(wc -c < "$TMPDIR_BENCH/zkp.ldx" | tr -d ' ')B LDX1; Shor=${SHOR_LINES} lines / $(wc -c < "$TMPDIR_BENCH/shor.ldx" | tr -d ' ')B LDX1"

LAST_MS=0
measure_one() {
	local label="$1" log_stem="$2"
	shift 2
	gate_check "$label"
	local out_log="$LOG_DIR/$log_stem.out"
	local err_log="$LOG_DIR/$log_stem.err"
	local s e status
	s="$(now_ms)"
	perl -e 'alarm shift; exec @ARGV' "$TIMEOUT_S" "$@" >"$out_log" 2>"$err_log"
	status=$?
	e="$(now_ms)"
	LAST_MS=$((e - s))
	if [ "$status" -ne 0 ]; then
		echo "FAILED: $label (status=$status)" >&2
		cat "$out_log" "$err_log" >&2
		exit 1
	fi
	grep -q "ODIN-KERNEL OK:" "$out_log" || { echo "MISSING OK MARKER: $label" >&2; cat "$out_log" >&2; exit 1; }
}

measure_rss_mb() {
	local label="$1"
	shift 1
	gate_check "$label"
	local rss_bytes
	rss_bytes=$(/usr/bin/time -l "$@" 2>&1 >/dev/null | awk '/maximum resident set size/{print $1}')
	awk -v b="${rss_bytes:-0}" 'BEGIN{printf "%.1f", b/1048576}'
}

stats_csv() {
	perl -e '
		my @a = sort {$a <=> $b} split(",", $ARGV[0]);
		my $n = scalar @a;
		my $med = $a[int($n/2)];
		printf "%d %d %d\n", $a[0], $med, $a[$n-1];
	' "$1"
}

echo ""
echo "=== A/B Noise Floor (interleaved BB5 LDX1 --jobs=$JOBS) ==="
A_CSV=""
B_CSV=""
for r in $(seq 1 "$ROUNDS"); do
	measure_one "noise_A_r$r" "noise_A_$r" "$KERNEL_BIN" "$TMPDIR_BENCH/bb5.ldx" --check-thm=BB5Verified.ChampionProof.bb5_champion_halts_47176870 --jobs="$JOBS"
	A_CSV="${A_CSV:+$A_CSV,}$LAST_MS"
	measure_one "noise_B_r$r" "noise_B_$r" "$KERNEL_BIN" "$TMPDIR_BENCH/bb5.ldx" --check-thm=BB5Verified.ChampionProof.bb5_champion_halts_47176870 --jobs="$JOBS"
	B_CSV="${B_CSV:+$B_CSV,}$LAST_MS"
done
read -r A_MIN A_MED A_MAX <<< "$(stats_csv "$A_CSV")"
read -r B_MIN B_MED B_MAX <<< "$(stats_csv "$B_CSV")"
NOISE_DELTA=$(( A_MED > B_MED ? A_MED - B_MED : B_MED - A_MED ))
echo "Noise A: min=${A_MIN}ms median=${A_MED}ms max=${A_MAX}ms samples=[$A_CSV]"
echo "Noise B: min=${B_MIN}ms median=${B_MED}ms max=${B_MAX}ms samples=[$B_CSV] | |delta|=${NOISE_DELTA}ms"

echo ""
echo "=== Timed Kernel Replay Benchmarks ($ROUNDS rounds each) ==="
printf '| %-38s | %7s | %7s | %7s | %8s | %10s | %10s | %s |\n' \
  "Benchmark" "min(ms)" "med(ms)" "max(ms)" "RSS(MiB)" "decls/sec" "lines/sec" "samples"
printf '| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |\n'

run_bench() {
	local name="$1" file="$2" thm="$3" j="$4" lines="$5"
	local csv="" r rss decls
	for r in $(seq 1 "$ROUNDS"); do
		measure_one "${name}_r$r" "${name}_$r" "$KERNEL_BIN" "$file" --check-thm="$thm" --jobs="$j"
		csv="${csv:+$csv,}$LAST_MS"
	done
	decls=$(sed -n 's/.*ODIN-KERNEL OK: checked \([0-9][0-9]*\) decl(s).*/\1/p' "$LOG_DIR/${name}_1.out" | head -n 1)
	decls="${decls:-0}"
	rss="$(measure_rss_mb "${name}_rss" "$KERNEL_BIN" "$file" --check-thm="$thm" --jobs="$j")"
	read -r mn md mx <<< "$(stats_csv "$csv")"
	local dps lps
	dps=$(awk -v d="$decls" -v m="$md" 'BEGIN{if(m==0) print "inf"; else printf "%.0f", (d*1000.0)/m}')
	lps=$(awk -v l="$lines" -v m="$md" 'BEGIN{if(m==0) print "inf"; else printf "%.0f", (l*1000.0)/m}')
	printf '| %-38s | %7d | **%5d** | %7d | %8s | %10s | %10s | `%s` |\n' \
	  "$name" "$mn" "$md" "$mx" "$rss" "$dps" "$lps" "$csv"
}

run_bench "Stage0 ASCII (.export, --jobs=1)" "$TMPDIR_BENCH/stage0.export" "TinyQueryVerified.Stage0.Proof.tri_and_assoc" 1 "$STAGE0_LINES"
run_bench "Stage0 ASCII (.export, --jobs=$JOBS)" "$TMPDIR_BENCH/stage0.export" "TinyQueryVerified.Stage0.Proof.tri_and_assoc" "$JOBS" "$STAGE0_LINES"
run_bench "Stage0 LDX1 (.ldx, --jobs=1)" "$TMPDIR_BENCH/stage0.ldx" "TinyQueryVerified.Stage0.Proof.tri_and_assoc" 1 "$STAGE0_LINES"
run_bench "Stage0 LDX1 (.ldx, --jobs=$JOBS)" "$TMPDIR_BENCH/stage0.ldx" "TinyQueryVerified.Stage0.Proof.tri_and_assoc" "$JOBS" "$STAGE0_LINES"

run_bench "ChaCha20 ASCII (.export, --jobs=1)" "$TMPDIR_BENCH/chacha.export" "CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector" 1 "$CHACHA_LINES"
run_bench "ChaCha20 ASCII (.export, --jobs=$JOBS)" "$TMPDIR_BENCH/chacha.export" "CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector" "$JOBS" "$CHACHA_LINES"
run_bench "ChaCha20 LDX1 (.ldx, --jobs=1)" "$TMPDIR_BENCH/chacha.ldx" "CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector" 1 "$CHACHA_LINES"
run_bench "ChaCha20 LDX1 (.ldx, --jobs=$JOBS)" "$TMPDIR_BENCH/chacha.ldx" "CryptoVerified.ChaCha20Proof.quarter_round_rfc8439_vector" "$JOBS" "$CHACHA_LINES"

run_bench "BB5 47M ASCII (.export, --jobs=1)" "$TMPDIR_BENCH/bb5.export" "BB5Verified.ChampionProof.bb5_champion_halts_47176870" 1 "$BB5_LINES"
run_bench "BB5 47M ASCII (.export, --jobs=$JOBS)" "$TMPDIR_BENCH/bb5.export" "BB5Verified.ChampionProof.bb5_champion_halts_47176870" "$JOBS" "$BB5_LINES"
run_bench "BB5 47M LDX1 (.ldx, --jobs=1)" "$TMPDIR_BENCH/bb5.ldx" "BB5Verified.ChampionProof.bb5_champion_halts_47176870" 1 "$BB5_LINES"
run_bench "BB5 47M LDX1 (.ldx, --jobs=$JOBS)" "$TMPDIR_BENCH/bb5.ldx" "BB5Verified.ChampionProof.bb5_champion_halts_47176870" "$JOBS" "$BB5_LINES"

run_bench "Poseidon ZKP ASCII (.export, --jobs=1)" "$TMPDIR_BENCH/zkp.export" "ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon" 1 "$ZKP_LINES"
run_bench "Poseidon ZKP ASCII (.export, --jobs=$JOBS)" "$TMPDIR_BENCH/zkp.export" "ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon" "$JOBS" "$ZKP_LINES"
run_bench "Poseidon ZKP LDX1 (.ldx, --jobs=1)" "$TMPDIR_BENCH/zkp.ldx" "ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon" 1 "$ZKP_LINES"
run_bench "Poseidon ZKP LDX1 (.ldx, --jobs=$JOBS)" "$TMPDIR_BENCH/zkp.ldx" "ZkpVerified.PoseidonProof.poseidon_round4_no_ub_and_canon" "$JOBS" "$ZKP_LINES"

run_bench "Shor Quantum ASCII (.export, --jobs=1)" "$TMPDIR_BENCH/shor.export" "QuantumVerified.ShorProof.shor_end_to_end_15_and_21" 1 "$SHOR_LINES"
run_bench "Shor Quantum ASCII (.export, --jobs=$JOBS)" "$TMPDIR_BENCH/shor.export" "QuantumVerified.ShorProof.shor_end_to_end_15_and_21" "$JOBS" "$SHOR_LINES"
run_bench "Shor Quantum LDX1 (.ldx, --jobs=1)" "$TMPDIR_BENCH/shor.ldx" "QuantumVerified.ShorProof.shor_end_to_end_15_and_21" 1 "$SHOR_LINES"
run_bench "Shor Quantum LDX1 (.ldx, --jobs=$JOBS)" "$TMPDIR_BENCH/shor.ldx" "QuantumVerified.ShorProof.shor_end_to_end_15_and_21" "$JOBS" "$SHOR_LINES"

echo ""
echo "=== End Gate Info ==="
echo "RAM: available=$(available_memory_mb)MB | Load1: $(load_average_1)"
