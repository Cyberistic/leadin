package bb5_odin_sim

// Native Odin simulation of the Marxen & Buntrock (1989) BB(5) Champion:
//   1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA
// Halts from the all-zero tape in exactly 47,176,870 steps leaving 4,098 ones.
//
// The transition table is imported, never copied: `bb5.bb5_trans` is the
// exact proc from examples/bb5/bb5_champion.odin. This binary is the
// numerator of the speed showdown in benchmarks/bench_bb5_speed.sh:
// 47,176,870 steps on a fixed stack tape, Odin `-o:speed`.

import "core:fmt"
import "core:os"

import bb5 "../../examples/bb5"

main :: proc() {
	tape: [32768]bool
	head := 16384
	st := bb5.State.A
	steps := 0

	for st != .HALT {
		if head < 0 || head >= len(tape) {
			fmt.eprintf("ODIN_SIM FAIL head out of bounds: head=%d steps=%d\n", head, steps)
			os.exit(1)
		}
		tr := bb5.bb5_trans(st, tape[head])
		tape[head] = tr.write
		switch tr.dir {
		case .L:
			head -= 1
		case .R:
			head += 1
		}
		if head < 0 || head >= len(tape) {
			fmt.eprintf("ODIN_SIM FAIL head out of bounds: head=%d steps=%d\n", head, steps)
			os.exit(1)
		}
		st = tr.next
		steps += 1
	}

	ones := 0
	for cell in tape {
		if cell {
			ones += 1
		}
	}

	if steps != 47176870 || ones != 4098 {
		fmt.eprintf("ODIN_SIM FAIL steps=%d ones=%d\n", steps, ones)
		os.exit(1)
	}
	fmt.printf("ODIN_SIM OK steps=%d ones=%d\n", steps, ones)
}
