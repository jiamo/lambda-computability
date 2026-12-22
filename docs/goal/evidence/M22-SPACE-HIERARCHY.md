# M22-SPACE-HIERARCHY — progress (Lean v4.34, local toolchain, 2026-12-16)

Task: the deterministic space hierarchy theorem for the offline machine of
`Start/SpaceMachine.lean` (`DSPACE`).

## Done

New module `Start/TqbfOracleSpace.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`), compiled with `lake build Start.TqbfOracleSpace` and the whole
library (`lake build --wfail`, 11152 jobs):

* `Complexity.Space.inPSPACE_rel_tqbf_of_inNP` — for every language `L`,
  `InNP_rel TQBF L → InPSPACE_rel TQBF L`: the collapse `NP^TQBF = PSPACE` of
  `Start/BgsTqbf.lean` composed with `odspace_of_dspace` (`PSPACE ⊆ PSPACE^TQBF`);
* `Complexity.Space.inPSPACE_rel_tqbf_of_inP`, `inPSPACE_rel_tqbf_of_inP'` — the same for `P^TQBF`
  and `P ⊆ NP`;
* `Complexity.Space.tqbfLang_mem_odspace_tqbf` — `Qbf.tqbfLang ∈ PSPACE^TQBF`, through
  `Qbf.tqbf_pspace` (`Start/QbfEvalCob.lean`);
* `Complexity.Space.bgs_equal_tqbf_rel` — `P^TQBF = NP^TQBF = PSPACE` recorded together with
  `NP^TQBF ⊆ PSPACE^TQBF`;
* `Complexity.Space.odspace_emptyOracle_of_dspace` — `DSPACE s ⊆ ODSPACE emptyOracle s`.

## Not done (the task's two exit criteria)

The universal machine (`Complexity.Space.exists_universal`: a single
`Complexity.Space.Machine` simulating every machine given its binary code within a constant factor
of space) and the diagonal language / hierarchy theorem (`DSPACE g ⊊ DSPACE s` for space
constructible `g = o(s)`) are not proved.

## First missing lemma

The row's exit criterion 1 is the code of a machine
(`Complexity.Space.Machine.code : Machine → List Bool`) and a pairing
(`pairCode : List Bool → List Bool → List Bool`), with the universal machine `U` in
`Start/SpaceMachine.lean` that runs `M`'s transition table on a track of its work tape,
`U.Accepts (pairCode M.code x) ↔ M.Accepts x`, and
`U.SpaceBoundedOn (pairCode M.code x) (c * (s + Nat.log 2 (x.length + 1) + 1))` whenever
`M.SpaceBoundedOn x s`.  The route in the row (a `Complexity.Space.Prog` loop whose body
simulates one transition of `M` on tracks, then the diagonal language with a step counter of length
`O(s)` for loop detection) is still the plan; `Start/SpaceProgTracks.lean` and
`Start/LogspaceToSpaceTransition.lean` already provide the track layout and one-transition compiler
for the upstream machine model, which can be adapted.
