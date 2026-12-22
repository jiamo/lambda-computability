import Start.OracleSpace
import Start.BgsTqbf
import Start.ComplexityClasses
import Start.ThreeSat

/-!
# Oracle space machines with the `TQBF` oracle

`Start/BgsTqbf.lean` proves `P^TQBF = NP^TQBF = PSPACE` for the Cobham oracle terms of
`Start/OracleClasses.lean` and the unrelativized offline machine of `Start/SpaceMachine.lean`.
`Start/OracleSpace.lean` gives the oracle space machine `Complexity.Space.OMachine` and the class
`InPSPACE_rel A` of languages decided by a well-formed oracle machine in polynomial space (the
query tape counted towards the space bound).

* `Complexity.Space.tqbfOracle` — the oracle `TQBF`;
* `Complexity.Space.odspace_emptyOracle_of_dspace` — `DSPACE s ⊆ ODSPACE Complexity.CobQ.emptyOracle s`;
* `Complexity.Space.inPSPACE_rel_tqbf_of_inNP` — `NP^TQBF ⊆ PSPACE^TQBF`: the collapse
  `NP^TQBF = PSPACE` of `Start/BgsTqbf.lean` followed by `PSPACE ⊆ PSPACE^TQBF`;
* `Complexity.Space.inPSPACE_rel_tqbf_of_inP` — `P^TQBF ⊆ PSPACE^TQBF`;
* `Complexity.Space.inPSPACE_rel_tqbf_of_inNP'`, `inPSPACE_rel_tqbf_of_inP'` — every language
  in `NP`, respectively `P`, lies in `PSPACE^TQBF`;
* `Complexity.Space.tqbfLang_mem_odspace_tqbf` — `Qbf.tqbfLang` itself lies in `PSPACE^TQBF`;
* `Complexity.Space.bgs_equal_tqbf_rel` — `P^TQBF = NP^TQBF = PSPACE`, and every one of them is
  in `InPSPACE_rel TQBF`.
-/

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Complexity.Space

/-- The oracle `TQBF` of `Start/BgsTqbf.lean`. -/
noncomputable abbrev tqbfOracle : Oracle := Complexity.Space.Elim.tqbfOracle

/-- **`DSPACE s ⊆ ODSPACE Complexity.CobQ.emptyOracle s`**: a machine that never queries runs
the same with the empty oracle. -/
theorem odspace_emptyOracle_of_dspace {s : ℕ → ℕ} {L : Language} (h : DSPACE s L) :
    ODSPACE Complexity.CobQ.emptyOracle s L :=
  odspace_of_dspace Complexity.CobQ.emptyOracle h

/-- **`NP^TQBF ⊆ PSPACE^TQBF`**: the collapse `NP^TQBF = PSPACE` of `Start/BgsTqbf.lean`
followed by `PSPACE ⊆ PSPACE^TQBF` (`Start/OracleSpace.lean`). -/
theorem inPSPACE_rel_tqbf_of_inNP {L : Language} (h : Complexity.InNP_rel tqbfOracle L) :
    InPSPACE_rel tqbfOracle L :=
  inPSPACE_rel_of_pspace tqbfOracle ((Complexity.bgs_equal_tqbf L).2.mp h)

/-- **`P^TQBF ⊆ PSPACE^TQBF`**. -/
theorem inPSPACE_rel_tqbf_of_inP {L : Language} (h : Complexity.InP_rel tqbfOracle L) :
    InPSPACE_rel tqbfOracle L :=
  inPSPACE_rel_tqbf_of_inNP (Complexity.inNP_rel_of_inP_rel h)

/-- Every language in `NP` is in `PSPACE^TQBF`. -/
theorem inPSPACE_rel_tqbf_of_inNP' {L : Complexity.Language} (h : Complexity.InNP L) :
    InPSPACE_rel tqbfOracle L :=
  inPSPACE_rel_tqbf_of_inNP (Complexity.InNP.to_rel h tqbfOracle)

/-- Every language in `P` is in `PSPACE^TQBF`. -/
theorem inPSPACE_rel_tqbf_of_inP' {L : Complexity.Language} (h : Complexity.InP L) :
    InPSPACE_rel tqbfOracle L :=
  inPSPACE_rel_tqbf_of_inNP' (Complexity.inNP_of_inP h)

/-- **`Qbf.tqbfLang ∈ PSPACE^TQBF`**. -/
theorem tqbfLang_mem_odspace_tqbf : InPSPACE_rel tqbfOracle Qbf.tqbfLang :=
  inPSPACE_rel_of_pspace tqbfOracle Qbf.tqbf_pspace

/-- **`P^TQBF = NP^TQBF = PSPACE`**, with the oracle space class `PSPACE^TQBF` containing
them: `InP_rel TQBF ↔ NP^TQBF ↔ PSPACE` and every one of them is in `InPSPACE_rel TQBF`. -/
theorem bgs_equal_tqbf_rel (L : Complexity.Language) :
    (Complexity.InP_rel tqbfOracle L ↔ Complexity.InNP_rel tqbfOracle L) ∧
      (Complexity.InNP_rel tqbfOracle L ↔ PSPACE L) ∧
      (Complexity.InNP_rel tqbfOracle L → InPSPACE_rel tqbfOracle L) :=
  ⟨(Complexity.bgs_equal_tqbf L).1, (Complexity.bgs_equal_tqbf L).2, inPSPACE_rel_tqbf_of_inNP⟩

end Complexity.Space
