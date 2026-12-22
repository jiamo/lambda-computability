# M33: what openai/math and anthropics/formal-math offer this library (survey, 2026-12-22)

Sources read:

- **openai/math** at commit `25d68c071` (2026-12-20): 381 result families, 756 manuscripts.
  Lean is pinned at v4.34.1 with Mathlib `d13f23b7`.
- **anthropics/formal-math** at commit `6bb031d7e` (2026-12-02): six Lake projects, pinned at Lean
  v4.33.0-rc2 to v4.34.1.

Both repositories are Apache-2.0.  This library is pinned at Lean v4.34.0, Mathlib `v4.34.0`.

The sources were the family index (`CONTENTS.md`, `lean/formalization.yaml`, `lean/docs/NNN.md`)
and every comparator statement (`lean/ComparatorChallenges/*.lean`) whose solution module lies
under `Computability`, `Algorithms`, `Hierarchy`, `ModelTheory`, `SetTheory` or `Logic`.  For
formal-math: the root README and every project's `Challenge.lean`.  The candidate directories
were cloned with a sparse, shallow clone outside the repository.  Nothing was vendored except the
directories named under "Absorbed".

## Already absorbed (M26)

openai/math families 103 (Logspace), 112 (DepthThree), 133 (WeisfeilerLeman), 134 (StarHeight),
241 (DegreeRigidity), 245 (TypeSystem) and 376 (SolenoidalRecorder) were absorbed in M26 (commit
`adc7f1241`, Logspace from `3014888`).  None of these seven directories has changed upstream
since.  The commits touching `lean/OAI/Computability` after `adc7f1241` are:

- `301488868`: FourierTransform, SpaceSimulation, Logspace;
- `e07100d36`: VPVNP;
- `92b516ef8`: BorderVNP.

## Candidates and decision

Size is upstream's: files / lines of Lean.  "Imports" is what the directory needs outside itself.

| family / project | statement (upstream's) | size | imports | relation to this library | decision |
|---|---|---|---|---|---|
| openai 242 `NumberTheory/SingleFold` | `SingleFold.main`: every r.e. `S ⊆ ℕⁿ` (`n ≥ 1`, Mathlib's `REPred`) is `{a | ∃ w, P(a,w)=0}` for an integer polynomial `P` with a unique witness | 28 / 7598 | Mathlib only | recursion theory: MRDP and Hilbert's tenth problem; uses the same `REPred` | **absorbed**, row `M33-OAI-SINGLEFOLD`; bridge `Start/SingleFoldBridge.lean` |
| openai 137 `Computability/SpaceSimulation` | `Fifths.Single.capped`, `.unknown`: a one-writable-tape machine run for `T` steps is simulated in space `O(T^{2/5} log^C T)` | 49 / 8328 | Mathlib only | space-bounded computation (Savitch, `Complexity.Space`) | `M33-OAI-SPACESIM` (TODO_READY): the 49 modules compile unchanged here; the bridge is missing |
| openai 129 `Combinatorics/TwoWayAutomata` and `Combinatorics/Automata` | `TwoWayComplementation.complementation_lower_bound_finite` (2NFA complement needs `½·2^⌊(n−4)/127⌋ − 1` states); `OneWayLiveness.main_theorem` (2DFA for one-way liveness needs `2^⌊(h−2)/31⌋ ≤ 4(s+2)²`) | 42 / 8519 | Mathlib only (TwoWay imports Automata) | finite automata, next to generalized star height | **absorbed**, row `M33-OAI-TWOWAY`; bridge `Start/BridgeTwoWay.lean` |
| openai 243 `ModelTheory/Choiceless`, `Computability/WitnessedChoice` | `CPTSeparation.main`: an isomorphism-invariant polynomial-time query that choiceless polynomial time with counting cannot define; witnessed symmetric choice is strictly stronger | 53 / 44842 | Mathlib only | descriptive complexity (M22-FAGIN) | `M33-OAI-CHOICELESS` (TODO_READY, P2) |
| formal-math `eth/` (also openai 378 `Algorithms/SubexponentialSAT`) | `MainResults.ethIsFalse`: one deterministic TM counts the satisfying assignments of every k-CNF in `2^O(k² n log log n/√log n)` steps, refuting ETH | formal-math 1052 / 152420 (openai: 3977 / 710320) | Mathlib v4.33.1 | SAT, NP, the multi-tape model | `M33-AFM-ETH` (TODO_READY, P2): take formal-math's version, which is a fifth the size |
| formal-math `vp-vnp/` (also openai `Computability/VPVNP`) | `separation`: `VP ≠ VNP` over every field; `separationClosure`: VNP is not in the closure of VP | formal-math 324 / 72932 (openai: 3146 / 440723) | Mathlib `0df444a` | algebraic circuit complexity, next to `parity_not_AC0` | `M33-AFM-VPVNP` (TODO_READY, P2): take formal-math's version |
| openai `Computability/MultitapeWeakETH` | `main_of_weakETH`, `optimal_exponent_of_weakETH`: under a weak ETH, the optimal exponent of a multitape simulation is ½ | 284 / 25970 | Mathlib only | multi-tape machines; the hypothesis is conditional | `M33-OAI-MULTITAPE-WETH` (TODO_NEEDS_DESIGN, P3): first settle whether `WeakETH` survives `M33-AFM-ETH` |
| formal-math `3sum-apsp/` | 3SUM in `O(n^1.9992)`, APSP in `O(n^2.99942)` word-RAM steps | 434 / 102310 | Mathlib v4.33.1 | fine-grained complexity in a word-RAM model that this library does not have | `M33-AFM-3SUM` (TODO_NEEDS_DESIGN, P3) |
| openai `Hierarchy` (Valiant: `VF ⊂ VBP ⊂ VP ⊂ VNP`), `BorderVNP` | strict inclusions of Valiant's classes; border VNP | 9819 / 1021691; 5285 / 598295 | Mathlib | algebraic complexity | not now: about 20 times the size of all M26 absorptions together; revisit after `M33-AFM-VPVNP` |

Not relevant to this library (no computability, logic, λ-calculus, type theory or complexity
content of the kind the library studies), and not absorbed:

- openai: BinPacking, MaxCut, MinUncut, VertexCover, UniqueGames, PerfectCompleteness,
  Superstring, Scheduling, MeanPayoff, RandomMean, RationalHitting, MatchingCount, LoopMatching,
  DirectedFeedback, DeterministicSum, FourierTransform, FourierCircuit, IntegerMultiplication,
  NearSquareRoot (approximation algorithms and arithmetic algorithms);
- openai: QuantumFactoring and InformationTheory/* (quantum);
- openai: SetTheory/PartitionPrinciple, PartitionConsistency, ModelTheory/Categoricity and
  AbstractElementary (set and model theory outside computability);
- openai: GeneralizedCircuits (upstream marks the PCP statement as a goal, not proved);
- formal-math: `zeta23/`, `lattices/`, `isp-hilbert-spaces/` (analytic number theory, quantum
  lattice algorithms, operator theory).

## Absorbed in this round

### `M33-OAI-SINGLEFOLD` (family 242)

The 28 files of `lean/OAI/NumberTheory/SingleFold` became `Start/SingleFold<Name>.lean`.  The
procedure is that of `NOTICE`:

- the `OAI` namespace is dropped;
- the imports are renamed;
- each file gets an attribution header.

The conversion script is `../church-turing-scratch/absorb_oai.py`, outside the repository.

This library's bridge, `Start/SingleFoldBridge.lean`, proves:

- `Lambda.Diophantine.rePred_singleFold`: every r.e. predicate on ℕ is single-fold Diophantine;
- `Lambda.Diophantine.rePred_diophantine`: MRDP as a corollary;
- `Lambda.Diophantine.hasNormalForm_diophantine`: β-normalization of λ-terms is single-fold
  Diophantine in the code of the term;
- `Lambda.Diophantine.hilbert_tenth`: Hilbert's tenth problem, as one polynomial whose solvability
  in its parameter is not computable, with at most one solution for every parameter.

The proof of `hilbert_tenth` uses `Lambda.rePred_codeHasNormalForm` and
`Lambda.not_computablePred_codeHasNormalForm`.

### `M33-OAI-TWOWAY` (family 129)

The 16 files of `lean/OAI/Combinatorics/Automata` became `Start/OneWayLiveness<Name>.lean`, and
the 26 files of `lean/OAI/Combinatorics/TwoWayAutomata` became `Start/TwoWay<Name>.lean` (its
imports of `Automata` were mapped as well).  No proof needed a change.  The terminal theorems:

- `OneWayLiveness.main_theorem`;
- `TwoWayComplementation.complementation_lower_bound_finite`;
- `TwoWayComplementation.explicit_family_main`;
- `TwoWayComplementation.no_polynomial_determinization`: no polynomial state bound, uniform in the
  alphabet, determinizes two-way nondeterministic automata.

This library's bridge, `Start/BridgeTwoWay.lean`:

- `OneWayLiveness.owlDFA` is a one-way DFA whose states are the relations `BRel (Fin h)`;
- `owl_isRegular`: `OWL h` is regular in Mathlib's sense;
- `owl_height_le_three`: by the absorbed `GeneralizedStarHeight.main`, its generalized star height
  is at most 3;
- `owl_regular_but_two_way_expensive`: the regular language `OWL h` still needs exponentially
  many states on a two-way deterministic machine.

### `M33-OAI-SPACESIM` (family 137): compiled, not yet bridged

The 49 files of `lean/OAI/Computability/SpaceSimulation` were converted to `Start/TwoFifths*.lean`
with the same script.  `lake build Start.TwoFifthsMain` passed with no proof changed.  The modules
were then taken out of `Start/` (copy in `../church-turing-scratch/twofifths-absorbed`), because
`check_unification.py --strict` admits no unbridged component.

The missing construction is named on the row: a step-for-step simulation of
`Fifths.TM Bool Empty Bool` by a host `FiniteMultiTapeMachine`, in the style of
`Solenoidal.Machine.toHost`.

## Gates (this round)

Commands run, with results:

- per-module `lake build Start.SingleFoldMain` (8951 jobs) and `lake build Start.SingleFoldBridge`;
- `lake build Start.BridgeTwoWay Start.TwoFifthsMain`: all 90 upstream modules built, and the
  bridge built after two fixes of my own;
- `check_closure.py`: 2312 modules, all in the closure and all registered;
- `check_sorry.py` (2313 modules), `check_unification.py --strict` (one component of 2310
  modules), `check_manifest.py`, `goal_state.py validate`;
- the full `lake build --wfail` before the commit.
