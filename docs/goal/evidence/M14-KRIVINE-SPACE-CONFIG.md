# M14-KRIVINE-SPACE-CONFIG

**Status:** DONE_STRONG

The space measure of the Krivine implementation and the memory measure of the space-bounded
machine model are now measured on the same object: the binary word of a collected state is a work
tape, and its length is what `Start/SpaceMachine.lean` counts.

## What is built (`Start/KrivineSpaceConfig.lean`)

`Krivine.Impl.spaceConfig w s` is the configuration of the offline machine model whose work tape
is `encStateBin w (gcState s)` — the state collected and written with fixed-width binary fields —
with both heads at the origin.

* `Krivine.Impl.spaceConfig_space` — its memory measure (`Complexity.Space.Config.space`) is the
  length of that word (at least one, the cell the head stands on).
* `Krivine.Impl.gcState_eq_of_spaceConfig_eq` — at a width the two states fit in, the
  configuration determines the collected state: nothing is lost by moving to the tape.
* `Krivine.Impl.space_le_spaceConfig_space` — the tape holds at least one bit per live cell.
* `Krivine.Impl.spaceConfig_space_le` — and at most `(4 + |stack| + 3 · space) · (w + 1)` bits.
* `Krivine.Impl.spaceConfig_space_le_widthOf` — at the width a collected state needs, that is
  `(4 + |stack| + 3 · space) · (Nat.size (|tab| + |stack| + space) + 1)`: the cell measure times
  the number of bits of an address.
* `Krivine.Impl.spaceConfig_space_le_of_budget` — the `O(S · log S)` shape: if the code table,
  the stack and the live data fit in a budget `S`, the tape holds at most
  `(4 * S + 4) * (Nat.size (3 * S) + 1)` bits.
* `Krivine.Impl.spaceConfig_space_le_gpeak`, `Krivine.Impl.spaceConfig_space_le_of_run_budget` —
  the same, along a whole run of the implementation that collects at every transition, in terms
  of the peak live data of that run.

## Boundary

This is the **memory** half of the bridge.  It does not build a machine of
`Start/SpaceMachine.lean` that performs Krivine transitions on the word, so it does not by itself
place the languages decided by λ-terms within a space bound in `Complexity.Space.DSPACE`.  That
simulation — and the converse one, a λ-term simulating a space-bounded machine — remain the open
tasks `M14-KRIVINE-SPACE-CLASS` and `M14-SPACE-REASONABLE`.

## Gates

```
lake build                        # Build completed successfully, 0 errors, 0 warnings
python3 scripts/check_sorry.py    # OK: no sorry/admit
python3 scripts/check_closure.py  # OK: all modules in the import closure and registered
python3 scripts/goal_state.py validate
```

## Big round 2, run 9

No Lean toolchain in this run's sandbox: the first missing lemma below is a statement only, not type-checked. See the board row M14-KRIVINE-SPACE-CLASS (W14). The bridge lemma `Krivine.Impl.exists_hstep_prog` (exact statement in the row) gives a single `Complexity.Space.Prog` for one `hstep` pass on `encStateBin w s`. The width `w` is kept in a unary header so that the program does not depend on it. The side condition bounds the tape by the header plus the larger of the two encodings plus O(w) scratch space.

## M14-KRIVINE-SPACE-CLASS progress (2026-12-17)

New module `Start/KrivineSpaceND.lean` (in the import closure and registered in
`Start/Capstones.lean`), compiled with `lake build Start.KrivineSpaceND` and the whole library
(`lake build --wfail`, 11154 jobs), no `sorry`, standard axioms only:

* `Krivine.Impl.StackND s := s.stack.Nodup` — the stack stores pairwise distinct addresses;
  `stackND_initState` holds for `initState`; `hstep_stackND` (a push stores the fresh address
  `s.heap.length`, which exceeds every valid stack pointer) and `gcState_stackND` (every stack
  pointer is live and `rankIn` is injective on live addresses) preserve it, hence
  `gstep_stackND` and `grun_stackND` along a collected run;
* `Krivine.Impl.stack_length_le_space` — a valid state with distinct stack entries has at most
  `space s` stack entries (all entries are live);
* `Krivine.Impl.stack_length_le_gpeak` — the stack of every state of a collected run has at most
  `gpeak tab n s` entries;
* `Krivine.Impl.spaceConfig_space_le_gpeak_nd` and `.spaceConfig_space_le_gpeak_init` — every
  state of a collected run is written on at most `(4 + 4·gpeak) · (width + 1)` bits, with **no
  separate hypothesis on the stack length** (the hypothesis `s₁.stack.length ≤ S` of
  `spaceConfig_space_le_of_run_budget` is discharged).

Still open (the exit criteria of `M14-KRIVINE-SPACE-CLASS`): the tape program of
`Complexity.Space.Prog` / `Complexity.Space.Machine` that performs one collected transition on
the binary encoding `encStateBin`, and the `DSPACE(s · log s)` statement for λ-terms decided
within a space bound.
