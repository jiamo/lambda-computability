# M34: this library as the outside check of the pcc proof checker

Written 2027-01-01. Nothing in this file is a Lean result of this repository. It records what
was proved in another system on that day, how it corresponds to theorems here, and which Lean
work it opens.

## The two systems

`pcc` (a separate repository) contains a proof checker, `pcc/proof`, whose definitions and
proofs are Python source. Its kernel's core rules are stated as data of the checker itself in
`pcc/proof/rules_*.py` and proved there. That core is a pure type system with

- sorts `ℕ`, axioms `l : l + 1`, products at `max i j`,
- λ-abstractions that carry their domain,
- a conversion rule through cumulativity (`Fits`): common reduct, `Sort n ≤ Sort m` for
  `n ≤ m`, and Π types with convertible domains and fitting codomains.

Without cumulativity this is `MLTT.mlttPTS` of `Start/MLTTPTS.lean`.

| pcc (`pcc/proof`) | here |
| --- | --- |
| `rules_reduction.confluence` | `Reduces.confluent` (absorbed PTS development) |
| `rules_typing.typed_pars` (subject reduction) | PTS subject reduction |
| `rules_consistent.nothing_proves_all`, per number of universes | `MLTT.mlttPTS_consistent` (`Start/MLTTPTS.lean`), for all universes, without cumulativity; `MLTT.consistency` (`Start/MLTTConsequences.lean`), for MLTT |
| `rules_typing.Typed`, `Valid`, `At`; `rules_fits.Fits` | `MLTT.Cumulative.Typed Fits`, `Valid Fits`, `At`, `Fits` (`Start/MLTTPTSCumulative.lean`) |
| `rules_normal.fits_into` | `MLTT.Cumulative.fits_into` |
| `rules_normal.typed_halts`, `halts_so_high`, per number of universes | `MLTT.Cumulative.typed_wn`, for all universes; without cumulativity `MLTT.PTSNormal.mlttPTS_weaklyNormalizing` (`Start/MLTTPTSNormal.lean`) |
| `rules_canonical.canonical`, `closed_function`, `nothing_proves_falsity` | `MLTT.canonicity`, `MLTT.consistency` (`Start/MLTTConsequences.lean`), for MLTT with ℕ |
| `rules_decide.decide`, `check` | `coc_decidableTyping` (`Start/CoCInfer.lean`), `typeCheck_decidable` (`Start/MLTTCheckDecide.lean`), for other systems |

## What was proved in pcc on 2027-01-01

The three results are checked by pcc's kernel and again by its second, independent checker
(`python -m pcc.proof export`, then `python -m pcc.proof.recheck`).

1. Commit `9ced9938d4`, `pcc/proof/rules_normal.py`: every typed term and its type reduce to a
   β-normal term, in any valid context (`typed_halts`), for derivations that speak of at most
   `n` universes, for each `n` (`ground`, `taller`, `halts_so_high`). It is weak normalization.
   Strong normalization is not proved there.
2. Commit `a3b5c7cc9c`, `pcc/proof/rules_decide.py`: for terms that halt, convertibility and
   cumulativity are decidable (`alike_decided`, `fits_decided`). Given a proof that typed terms
   halt, which may decline with a reason, `decide` returns the least type of a term or a proof
   that it has none, and `check` decides a given type. With the proof of item 1 for `n`
   universes the only reason to decline is a derivation that speaks of more than `n`.
   Run as a program beside pcc's kernel on 12,006 small terms and 400 larger ones, with six
   universes: same verdicts, same types, nothing declined (`tests/proof/test_decide.py`).
3. Commit `aa690e9ed9`, `pcc/proof/rules_canonical.py`: no closed typed term is neutral; a closed
   typed term reduces to a universe, a function type or a function, a closed term of a function
   type to a function, a closed type to a universe or a function type; and falsity has no proof,
   by normal forms and subject reduction (a second route beside `rules_consistent`). The pcc core
   has no data types, so this is the Π-and-universe part of `MLTT.canonicity` only.

Gates run in pcc: the checker on `rules_normal.py`, `rules_decide.py` and `rules_canonical.py`
(731 declarations in 12 modules), the recheck of the exported certificate (899 declarations),
`pytest tests/proof/test_normal.py` (8 passed), `tests/proof/test_decide.py` (11 passed) and
`tests/proof/test_canonical.py` (6 passed). pcc's full test suite was not run.

## How the annotation problem is solved

`M30-UNIFY-PTS-ANNOT` was open because the erasure into MLTT does not see the domain written in
a λ. The pcc proof does not erase. It reads a type `a` as a set of terms `P` by a relation
`Means low a P`, closed under conversion of `a`:

- a neutral type: the terms that reduce to a neutral term;
- `Sort i`, for `i` below the current level: `low i`;
- `Π d b`, where `d` is read as `D` and `b[m]` as `B m` for `m ∈ D`:
  `{t | Halts t ∧ ∀ m ∈ D, B m (t m)}`.

The conjunct `Halts t` is the point. It is provable for `λx:A. b` because

- `A` is a type, so it is a member of a universe, and members of a universe halt;
- `b` halts because `b[x]` is a member of `B x` at a variable `x`, a variable is a member of
  every readable type, and renaming reflects halting (`halts_body`).

Three facts are proved together with the reading: members halt (`member_halts`), terms that
reduce to a neutral term are members (`neutral_in`), and a readable type halts (`means_halts`).
The fundamental lemma is `belongs`. Contexts are handled by substituting each variable for
itself, shifted (`filled_up`).

## Why Lean can say more

pcc has no impredicative universe. `low` for `n + 1` universes lives one universe above `low`
for `n`, so pcc proves the theorem for each `n` separately, and no single pcc proof covers all
`n`; for consistency this is Gödel's second theorem, and normalization implies consistency.

In Lean the predicates are `Prop`-valued. `Means` is an inductive proposition and `low` is
defined for all levels by recursion on the level. The same argument then gives
`SystemWeaklyNormalizing mlttPTS` in one theorem, hence `AnnotationWN`, and with
`PureTypeSystem.weak_implies_strong` strong normalization.

This was done on 2027-01-01 in `Start/MLTTPTSNormal.lean`
(`MLTT.PTSNormal.mlttPTS_weaklyNormalizing`, `mlttPTS_stronglyNormalizing`, `annotationWN`);
the details are in `docs/goal/evidence/M30-MLTT.md`. `mlttPTS` has no cumulativity, so it is
the pcc system without the rule `Sort n ≤ Sort m`; the system with that rule is in
`Start/MLTTPTSCumulative.lean` (last section of this file).

This is also why a Lean proof is worth having even though pcc checks its own: a checker that
proves itself correct gives no assurance if the checker is wrong, and a statement for all
universes is out of its reach. Lean is a different kernel and a stronger logic.

## Open, as board rows

- `M30-UNIFY-PTS-ANNOT`: done on 2027-01-01 (`Start/MLTTPTSNormal.lean`).
- `M34-PCC-ANCHOR-CUMULATIVE`: done on 2027-01-01 (`Start/MLTTPTSCumulative.lean`), section
  below.
- `M34-PCC-ANCHOR-DECIDE`: decidability of inference and checking for it, unconditionally.

Open in pcc, not tracked here: strong normalization; a bound on the universes a derivation
needs in terms of the term alone; the rules the proved core leaves out (η, inductive families,
case trees, level parameters, numerals); a proof that `kernel.py` implements the proved rules.

## 2027-01-01 — the cumulative system in Lean (`M34-PCC-ANCHOR-CUMULATIVE`)

`Start/MLTTPTSCumulative.lean`, namespace `MLTT.Cumulative`.

The rules are written after `pcc/proof/rules_typing.py` and `rules_fits.py`, one constructor for
one constructor:

| pcc | Lean |
| --- | --- |
| `Here`, `There` | `At.here`, `At.there` |
| `OfVar`, `OfSort`, `OfProd`, `OfLam`, `OfApp`, `Convert` | `Typed.var`, `sort`, `prod`, `lam`, `app`, `convert` |
| `Empty_`, `More` | `Valid.nil`, `Valid.more` |
| `Same`, `Grow`, `Follow` | `Fits.same`, `grow`, `follow` |
| `Alike` (`Meet`) | `Alike` (`Relation.Join Reduces`) |
| `Pars` (closure of `Par`) | `Reduces`; `pars_iff_reduces` relates it to the closure of `Parallel`, whose rules are those of `Par` |
| `larger`, `Small n m` | `max`, `n ≤ m` |

`Typed` takes the relation of the conversion rule as a parameter, so that the system without
cumulativity is the same inductive type at another relation.

Results:

* **`typed_alike_iff`**: in a valid context, `Typed Alike Γ M A ↔ HasType mlttPTS Γ M A`.
  `valid_alike_iff` is the same for contexts. One direction needs renaming for `Typed`
  (`Typed.rename`) and the inversion of a product (`Typed.pi_inv`), because the PTS has a
  weakening rule and its abstraction rule carries the typing of the product.
* **`HasType.cumulative`**: derivations of `mlttPTS` are derivations of the cumulative system.
  The converse fails: `typed_sort_zero_two` and `not_hasType_sort_zero_two` (through the
  absorbed `HasType.type_unique_of_functional`).
* **`fits_into`**: if `a` fits `c`, then under every substitution every member of `a` is a member
  of `c`, whatever the levels of the two readings. The `Grow` case is `U_mono`; the `Follow`
  case uses the induction hypothesis at the substitution extended by the argument.
* `fundamental`: the fundamental lemma for `Typed Fits`. The abstraction rule of pcc carries
  typings of the domain and of the codomain, so the reading of the product is built from them
  (`means_pi`) instead of being taken from a typing of the product.
* **`typed_wn`**, **`cumulative_weaklyNormalizing`**: every term typed in a valid context, and
  its type, have normal forms.

What this does and does not give pcc:

* pcc proves `typed_halts` for each number of universes separately. The Lean theorem has no such
  bound. It is the statement that pcc's `Norm[Empty]` hypothesis in `rules_decide.py` asks for.
* The correspondence between the Python definitions and the Lean ones is by reading them side by
  side. No tool checks it.
* Strong normalization is not claimed for the cumulative system: `weak_implies_strong` is about
  pure type systems.

Local checks on 2027-01-01 (single files against the existing oleans, with the options of
`lakefile.toml`; the olean of `Start.MLTTPTSNormal` was written to a scratch directory):

* `Start/MLTTPTSCumulative.lean`: exit 0, no output.
* `#print axioms`: `typed_wn` and `cumulative_weaklyNormalizing` depend on `propext`,
  `Classical.choice`, `Quot.sound`; `typed_alike_iff` and `not_hasType_sort_zero_two` on
  `propext`, `Quot.sound`.
* The `#check` lines added to `Start/Capstones.lean` were checked in a scratch copy of the
  module.

`lake build --wfail` was not run locally; it is left to CI. CI was green for the previous commit
(`068dd06`, `Start/MLTTPTSNormal.lean`).

## 2027-01-01 — data in the proved core (`M34-PCC-DATA`), and a first performance theorem for the collector

pcc `f4701306e3` added the type of numbers, zero and successor to the proved core rules, and
`7cd800a194` the recursion `Rec(motive, zero, step, number)` with its two reductions.  Every
earlier theorem is checked for the larger language, and a closed term of the type of numbers
reduces to a numeral also when it is computed by recursion.

Run in pcc on the final code, on the user's Mac:

* `python -m pcc.proof check` on the eleven `rules_*.py` modules and `gc_pacing_cost.py`:
  exit 0, 1201 declarations in 22 modules.  Export and `pcc.proof.recheck`: exit 0, 1393
  declarations rechecked.
* `tests/proof/test_rules.py` 34 passed, `test_decide.py` 20, `test_canonical.py` 13,
  `test_normal.py` 11, `test_consistent.py` 6, `test_gc_pacing_cost.py` 15.  Each file ran in
  its own process under a time and memory limit.
* Not run: the rest of pcc's suite, the native checker, CI (both commits carry `[skip ci]`).

Found on the way (`M34-PCC-CHECKER-COST`): the proved checker is exponential where types
compute, so it cannot yet check pcc's own libraries.

pcc `172fc019d1` proves in `pcc/proof/gc_pacing_cost.py` that the automatic full collections of
a run meet at most `5 T + 3 C` objects for `T` tracked objects and `C` collections
(`M34-PCC-GC-PACING`).  It is a count of objects from the runtime's rule, with one premise (a
full collection examines what was tracked when it began).  It is no measurement and changes no
runtime source.  What it settles: the number of full visits is CPython's, so the measured gap
(3.6 times CPython on five million objects, two thirds of it in automatic collection) is the cost
of a visit.  Measuring that needs a runtime built from the current source, which the user's Mac
does not allow at present (`M34-PCC-GC-MEASURE`, blocked); speed and pauses are
`M34-PCC-GC-SPEED` and `M34-PCC-GC-PAUSE`.

Correction and a measurement, pcc `53e90c38a8`: the model of the counters in the test ran with a
first threshold of 700, and the runtime's is 2000 as CPython's.  With it five million live objects
are met 3.53 times each by ten full collections.  CPython 3.15.3 on the same program, on the
user's Mac: ten full collections, 18,336,179 candidates (within the bound, 4% above the model),
1.18 to 1.29 s in all and 0.41 to 0.45 s with collection disabled.  CPython itself spends two
thirds of this program in automatic collection, so that share, measured for pcc, does not single
out pcc's collector; pcc must be measured with collection disabled as well.  The user's statement
of 2027-01-01 that the two sides were never measured on the same basis stands until pcc's half of
the table exists (`M34-PCC-GC-MEASURE`).  The user also named a known gap: cycles that pass
through C objects are not collected (`M34-PCC-GC-CEXT-CYCLES`).

2027-01-01, after the user's word "直接优化 别构建了。等我再其他地方构建": pcc `f54b18700f` changes one
function of the runtime, `_young_log_allocate`, so that the young log's limit follows the tracked
population, and binds `pcc/proof/gc_incremental_cost.py` to the new source
(`full_log_pays_for_census`, `young_log_follows_population`, `finite_complete_young_log`).  Run:
the check of the proof module, the 39 proof tests whose extractors read
`freestanding_gc_tracking.py`, and the front end's translation of the changed module to IR.  Not
run: any build of the runtime, any native test, any benchmark.  Read before choosing this change
and left alone: moving the release of a dead group out of the stop (the stop is what lets
`_collect` skip `__del__` dispatch), a young collection in pieces, and the quarter of the pacing
rule, each of which is pinned by several proof extractors and by native gates that could not be
run.  The hot paths that were read (`py_gc_track`, the young sieve, `_gc_maybe_auto_collect`) show
no work that CPython's collector does not also do; where the time goes is for
`M34-PCC-GC-MEASURE` (`benchmarks/python/gc_same_basis.py`).

Correction of `M34-PCC-GC-PACING`: the first version of `gc_pacing_cost.py` named as a premise
that a full collection examines only what was tracked when it began.  pcc `2d0541dc67`, by
another contributor with a native run on Linux, showed that the incremental build also admits
objects tracked after its start, and added `gc_admission_age.py` for the count of admissions.
The theorems of `gc_pacing_cost.py` stand as statements about the populations read when a full
collection becomes due; the module and the row say so now (pcc `5ec29c3c6b`).  What I told the
user on 2027-01-01, that the full collections meet at most `5 T + 3 C` objects, was therefore
too strong for pcc's own collector; for CPython's, which the measurement was of, it is what
was counted.

2027-01-01, `M34-PCC-CHECKER-COST`: pcc `675a580a29` adds `pcc/proof/rules_quick.py`.  The design
taken is the third of the row's candidates: an inference that answers with the type and a proof
that the derivation exists, without building it.  `type_of` mirrors `infer` step by step on types
alone; `erased` is proved by induction on the term, one lemma for each step of `infer`, each by
cases on the stuck call with the induction hypothesis bound before the `match` so that the
checker generalizes it with the goal.  The profile that led there: at two levels `decide` spends
5.4 of 6.3 seconds in `typed_halts`, called 22 times, once for each type it meets, and the
unary comparisons of heights and levels inside it (`same_number`, `larger`, `small_then`) are the
largest single items.  The quick checker is the program to run; `infer` and `decide` stay as the
statements.  Open, as row `M34-PCC-QUICK-COMPLETE`: that enough rounds exist whenever `decide`
answers with a type.

2027-01-01, `M34-PCC-CORPUS`: pcc `3898227266` adds `lambda_normalization`,
`weak_head_examples` and `abstract_lob` to the Python edition (58 declarations, with their map
entries).  The first two went through as they stand in Agda apart from the idioms already known
(a derivation does not store its terms; a refutation that needs a `match` is a named function).
`abstract_lob` did not: with the sentences as a field of the record, as in Agda, every theorem
was accepted, and the example whose sentences are the types was then refused with `Type1` where
`Type` is required.  The levels `s` and `t` that each theorem declared had not been fixed by any
argument and had been set to zero without a report, so what was checked was Loeb's theorem for
systems in the lowest universe.  The port has the sentences and the theorems as parameters of the
record.  This is a finding about what a checked statement means, not about the logic; it is row
`M34-PCC-LEVEL-UNUSED`.  `parallel_normalization` of the first module is the shape of lemma (1)
of `M34-PCC-QUICK-COMPLETE`, one level down (untyped terms, `develop_iter` for `settle`).

2027-01-01, `M34-PCC-LEVEL-UNUSED`: pcc `d68ff25770` refuses a function or an alias whose
declared level does not occur in its statement.  The first version of `abstract_lob` is now
refused at its first theorem instead of being accepted for the lowest universe.  No module of the
library or of the edition declared such a level; one example of `test_levels.py` did and was
rewritten.  A sweep of the whole library in one session was stopped after 300 of 839 modules
(it needs more than ten minutes; two modules ran out of stack in the long session and pass from
the command line); the check that counts is the one of all files that declare a level.  What
stays open is that the level of a family cannot be written: row `M34-PCC-FAMILY-LEVELS`.

2027-01-01, `M34-PCC-DECIDE-TOTAL`, first stage: pcc `138598f888` adds `pcc/proof/rules_total.py`.
The row is not done.  What the stage settles is the shape of the proof.  A bound on the height of
derivations cannot be followed by "each step adds at most one universe", because `type_sort` of a
universe is the next universe and `decide` applies `type_sort` to what reduction made of an
earlier `type_sort`.  Read case by case, `decide` asks for the type of a type of a universe, a
product or the type of numbers only for its own answers, never for an output of `type_sort`; so
the invariant "the answer and the type of its type are within `n`" is kept, and the input needs
three universes above each `Sort(k)` it mentions.  The lemmas for renaming and substitution went
through at the first check; the three that bind a hypothesis and then match on a stuck call were
refused: the name was not generalized with the goal.  Why is not established.  In
`rules_quick.py` the same way of writing was accepted, and there every such lemma returns an
equation; `elaborate.py` chooses how case distinctions are elaborated by whether the result is an
equation or `Empty` (`_proves`, `self.lifting`), which is the first thing to read.  `M34-PCC-ETA` was not started in this round.

## 2027-01-01 — the tower decision answers (`M34-PCC-DECIDE-TOTAL`)

pcc `37f6ed14cf` checks the three previously refused lemmas. The cause was
`Elaborator.let`, before lifting. A local equation denotes a variable, but the
name of an inhabitant of `LamWithin` or `SortWithin` denotes the computed call.
`generalize` copies the context variable without changing the call denoted by
that name. All three original failures reproduced. Matching the hypothesis
first and the computed parts second in the same match checks all three.
No elaborator or kernel rule changed.

In `8582ea8dd3` the recursive premises of `typed_par` are evaluated before
matching the targets. Otherwise lifting the recursive calls exceeded the
termination checker's call path limit and the plain definition stayed stuck.
`par_within` and `pars_within` prove preservation, including contraction,
conversion and recursion. In `bec1319c96`, inversion at a universe and the
height lemmas for a typing and a valid context prove that the tower
normalizer answers on those inputs.

In `873abace74`, `pcc/proof/rules_decide_total.py` takes the maximum of 2,
the height of the given context derivation and k + 3 for every Sort(k) in
the term. For every tower at or above this bound, `total` excludes Declined
for the actual decision and `below_tower` yields Dec of Found. A positive
answer satisfies Within and Room, hence also SortWithin by sort_within.
This is a sufficient bound. The tower is still supplied at each height.
The result concerns the proved core, without claiming equivalence to kernel.py.

On macOS arm64 with the checkout's CPython 3.15.3, `pcc.proof check` on
`rules_decide_total.py` and `rules_canonical.py` checked 968 declarations
in 14 modules, including the changed typing and reduction bounds. Export and
`pcc.proof.recheck` checked 1,191 declarations. Guarded pytest passed
`test_rules.py` (34), `test_rules_total.py` (4), `test_decide.py` (20) and
`test_rules_decide_total.py` (11). These include rejection of a one-level
shorter invariant, towers built from the input and a refusal below the
context height. The rebase added unrelated GC proofs. No full suite, native
checker, runtime build, CI or local lake build ran.

## 2027-01-01 — function eta and explicit levels, design

For `M34-PCC-ETA` choose equality indexed by the common type. Preserve the
beta and number relation Par and its normalization proofs as the computational
part. At a known product compare the two functions after weakening and
applying to the innermost variable in the extended context. At a neutral
head compare arguments at their domain types, instantiating the remaining
telescope along the spine. This matters even for Q f where Q is neutral.
Cumulative fitting still compares product domains by conversion and results
by fitting. A bare eta step on annotated terms loses the domain. For example
a lambda over numbers applying the shifted identity on Sort(0) to the bound
variable can contract to that identity or compute to the identity on numbers.
The first obligation is recorded as `M34-PCC-ETA-EXPANSION`. The comparison
and model integration are still open. The old separating test stays in force.

For `M34-PCC-FAMILY-LEVELS` choose a complete prefix of levels at saturated
uses. The extra arity makes the form unambiguous even with natural number
indices. Preserve inference for omitted levels and existing partial
applications. Constructor calls use the same order inside their brackets.
The kernel and the certificate already carry levels on constants.

## 2027-01-01 — quick inference reaches every positive decision (`M34-PCC-QUICK-COMPLETE`)

pcc `741ccb4d1e` proves that `settle` reaches the normal form by the length
of any parallel run to it, for every larger budget as well. On normal forms
`does_fit` is true exactly for Fits. In `a0cdbc777b`, `complete` in
`pcc/proof/rules_quick_complete.py` combines these bounds along the actual
decision, for any normalizer. If the answer is Has, the result is eventually
the exact same least type. If it is HasNone, soundness rules out a type at
every budget. The unrestricted theorem leaves Declined open. The combined
`tower_complete` at the input bound proves that case empty too. Doubling
alone cannot detect a negative answer in finite time.

On macOS arm64 under CPython 3.15.3, check and export covered 1,019
declarations in 15 modules. The independent checker accepted 1,253.
Guarded pytest passed `test_rules_quick_complete.py` (8) and
`test_rules_quick.py` (21), including a recursion computing a type, doubled
budgets beside the decision, evaluation of the witness and rejection of
a zero-cost step. No full suite, native checker, runtime build, CI or local
lake build ran.

## 2027-01-01 — expansion and family levels

In pcc `53659c5d24`, `rules_eta.py` proves that observing a function at a
fresh variable has the dependent codomain and that eta expansion has the
original product type. Expansion commutes with renaming and substitution.
Agreement of the observations by beta implies agreement at any argument.
The annotation conflict above is a checked parallel step with distinct
normal endpoints. Check covered 876 declarations, recheck 1,082, and
`test_rules_eta.py` passed 3 tests. These lemmas close only
`M34-PCC-ETA-EXPANSION`. Neither the full equality nor the change of Fits
is claimed. The next decision is tracked by `M34-PCC-ETA-COMPARE`.

`M34-PCC-FAMILY-LEVELS` is complete in pcc `308955c8f2`. An extra prefix
of levels at full arity is checked for data, aliases and constructor
applications. An unfinished family can only name its own levels. Omitting
the prefix preserves inference and the refusal of unused declared levels.
The carrier example runs at 0 and 1. The Python edition of AbstractLob
again keeps Sen and Thm as fields. The 19 declarations check with the
example system at levels (1, 0), including the negative proof control in
the tests. The standalone export rechecked 74 declarations.

Guarded pytest on macOS arm64 with CPython 3.15.3 passed `test_levels.py`
(58), `test_church_turing.py` (30), `test_families.py` (18), `test_records.py`
(24), `test_implicit.py` (11) and `test_elaborate.py` (42). With the final
elaborator, combined check and export of quick completeness, eta expansion,
canonicity and AbstractLob included all the new decision proofs (1,100
declarations in 18 modules). The independent recheck accepted 1,344.
The rebase added unrelated GC proofs. No full suite, native checker,
runtime build, CI or local lake build ran.

## 2027-01-01 — typed comparison at a single product (`M34-PCC-ETA-COMPARE`)

pcc `6679893b27` proves reflexivity on typed functions, symmetry, transitivity,
renaming and substitution for AtProduct. The typing of the product gives the
domain typing for extending the context. In the same tower, both fresh
applications halt and their common reduct is decidable. `at_height` takes
the maximum height of the given context and the two derivations.

On macOS arm64 under CPython 3.15.3, check and export of `rules_eta_compare.py`
covered 916 declarations in 14 modules, recheck accepted 1,132. Guarded
`test_rules_eta_compare.py` passed 4 tests including the two arguments of Q
in the separating example, a dependent result and distinct functions.
The final application in that example still needs conversion under Q.
No full suite, runtime build, native check, CI or local lake build ran.

## 2027-01-01 — successive function results (`M34-PCC-ETA-RESULTS`)

pcc `df3dbe3a22`, `rules_eta_results.py`, checks AtType at a common type.
Its normal form determines how many fresh applications to make. The two
observations are then compared for beta equality. Each new variable and
each result fit in the original tower. Normal form uniqueness gives the
negative case for every possible witness. Renaming and substitution
preserve agreement when the new type has a normal form, including when
the substitution exposes another product. This relation has no structural
comparison below a neutral head.

On macOS arm64 under CPython 3.15.3, check and export covered 928 declarations
in 14 modules. Independent recheck accepted 1,146. The first test run used
a helper requiring the one-step comparison to agree with the kernel even
on a two-step example. The corrected test observes its No directly and
requires both the full comparison and the kernel to say Yes. The complete
guarded rerun of `test_rules_eta_results.py` passed 4 tests, including a
type that reduces to a product and distinct projections. No full suite,
runtime build, native checker, CI or local lake build ran.

## 2027-01-01 — comparing family indices and the pending conversion (`M34-PCC-ETA-INDEX`)

pcc `c2142dbdb7`, `rules_eta_index.py`. The family has a given typing
at a product ending in a universe. `indices` decides IndexAgreement
and `endpoints` gives the typings of both family applications. In the
original context the index comparison on f and its expansion agrees
with the running kernel on the two types. The distinct index control
gives No. `transport` transfers membership in the model while the head
stays neutral. That reading alone cannot distinguish indices.

There are two checked obstructions. `old_fitting_fails` refutes the old
Fits judgment between the expanded and unexpanded applications for
variable head and argument and normal annotation. `before_replacement`,
`replacement_typed` and `replacement_computes` show that substituting
a well-typed constant function into a neutral application destroys its
neutrality. Therefore the current membership proof does not apply to
general Filled substitutions. That missing theorem has its own row,
`M34-PCC-ETA-TRANSPORT`. The old conversion and its separating test
are unchanged. No claim of full function eta, record eta, or equivalence
of the executable kernel with the proved core is made.

Final combined check and export in the pcc checkout on macOS arm64,
CPython 3.15.3, ran on `rules_eta_index.py`, `rules_eta_compare.py`,
`rules_quick_complete.py`, `rules_canonical.py` and the edition's
`abstract_lob.py`. The closure includes all changed rule modules.
Check accepted 1,148 declarations in 21 modules. Independent recheck
accepted 1,401. Guarded `test_rules_eta_index.py` passed 4 tests.
Across the stages above 16 focused pytest files passed 296 tests
in their successful runs. The full suite, full library sweep, native
checker, runtime build, GC gates, bootstrap, CI and full local lake build
were not run. All pcc changes carry `[skip ci]`.

## 2027-01-01 — design for transport through a computing family

Start at pcc `c2142dbdb7`. Use a second relation on copies with a fixed
lambda annotation. Preserve product domains. This permits a diamond for
beta and eta without an annotation conflict, while retaining the existing
computational relation for typing and normalization. For transport compare
the two readings of the substituted types by inverting the observable
heads of this second relation. Substitution of an arbitrary head, including
a lambda, must be covered. Neither a premise that it remains neutral nor an
assumption that it respects equality suffices. The two prerequisites are
`M34-PCC-ETA-DIAMOND` and `M34-PCC-ETA-ERASURE`.

## 2027-01-01 — parallel computation for comparison (`M34-PCC-ETA-DIAMOND`)

pcc `1687a947a4` adds `rules_extensional.py`. Beta and eta contract
lambdas with the same fixed annotation on the comparison copy. Product
domains have their own rules. Simultaneous substitution preserves a step.
Two substitutions that agree on the source still agree on the target,
so eta freshness is preserved at an overlap. Both orders of the beta
and eta overlap and both number reductions are included in the diamond.
Strip gives confluence of arbitrary finite paths.

On macOS arm64 via CPython 3.15.3, check and export accepted 163 declarations
in three modules. Recheck accepted 166. All five guarded tests of
`test_rules_extensional.py` passed, including a rejected capture and
executing the joins in both directions. No runtime build, native tests,
full suite, CI or local lake build ran. Embedding the original rules and
connecting conversion to inference remain separate obligations.

## 2027-01-01 — general transport through computing families

pcc `8b127a1a8a` (`rules_erasure.py`) proves that erasure commutes with
substitution and takes the original computation into the confluent
comparison. It reflects equality at a fresh argument, separates blocked
heads from products, universes and numbers, and inverts products. Check and
export covered 275 declarations, independent recheck 289, and three tests
passed.

In pcc `5396498854`, `rules_eta_transport.py` discharges all fresh arguments
of Seen. Comparison equality is substitutive even under a computing head.
`ext_meaning` transfers a member between arbitrary interpretations of two
such types. For products it uses domain equality backwards and result
equality after substituting the argument. `transport` gets the target
interpretation from its typing, Within and Filled. It requires no neutrality
or equality-respecting premise on the substituted function. This suffices
without constructing a second tower for pairs of substitutions.

On macOS arm64 CPython 3.15.3, check and export covered 1,059 declarations
in 18 modules. Independent recheck accepted 1,291. Five tests passed
including transfer of zero after substituting a constant and a family
computing from the index. That family returns Num at zero and a product at
a successor. The negative control removes the relation between readings.
No native checks, runtime build, full suite, CI or local lake build ran.
Integration of the proved equality into inference is still pending.

## 2027-01-01 — typed head recovery and decidable comparison

In pcc `e906938a2d` (`M34-PCC-ETA-LIFT`), `lift_path` recovers ordinary
parallel computation on the original typed syntax followed by pure
shortening. A type cannot end in a lambda, so universe, number and product
heads are exposed by actual computation. The product retains its original
annotations. Check and export accepted 424 declarations across eight
modules. Recheck accepted 472. Three tests passed.

In pcc `79442facbc` (`M34-PCC-ETA-SHORT`), `short_path` certifies the
executable comparison copy. Freshness is tested by dropping and shifting
back. A normal input gives a stable output, so confluence rules out
equality between distinct outputs. `ext_decided` provides either the
evidence or the refutation. Check and export including the existing
decision accepted 1,006 declarations across 16 modules. Independent
recheck accepted 1,225. All 23 tests in `test_rules_short_normal.py` and
`test_decide.py` passed, including capture, nested shortening and a
distinct function index. Both runs used macOS arm64 CPython 3.15.3,
without native tests, runtime build, full suite, CI or a local lake build.
The original fitting and inference integration is tracked separately.

## 2027-01-01 — function eta in core inference and the original regression

pcc `b59716f7cf` closes `M34-PCC-ETA-CONVERSION`. `Fits` accepts comparison
equality and requires it for product domains. Universe growth follows the
result. `infer`, `decide` and `type_of` compare shortened forms. Ordinary
computation still preserves annotations. When a comparison entails a
computational head, the decision recovers it from typing and a valid
context. For example, raw number fitting gives `Ext` and the recovery
theorem gives actual reduction to Num for well-formed types. This
distinction matters because an untyped eta wrapper can hide a head.

`ext_meaning` now lives in `rules_normal.py` and supports both membership
transport and conversion in the normalization proof. The consistency
model has the corresponding `ext_reading`. The joint certificate includes
renaming, substitution, preservation, least typing, normalization,
consistency, canonicity, total decision below the input tower and quick
completeness. The earlier beta-only obstruction is still checked by
`beta_fitting_fails`. The new proofs `expanded_fits` and
`apply_at_expansion` derive the new fitting and the dependent result of
the general application.

In pcc `5fe0e7b0b8` (`M34-PCC-ETA-APPLICATION`), `rules_eta_application.py`
proves validity of both original and control contexts. With the same
five declarations and input `App(Var(0), Var(1))` as the former divergence
test, `application` proves typing at `Var(4)` and `inferred` proves the
answer of `infer`. The control changes the index from the expansion to
the identity. `different_index` proves that inference returns nothing.
No development is required for these inputs. Replacing the claimed
expansion by the identity makes the proof fail.

The former divergence test in `tests/proof/test_rules.py` now checks
that both the running kernel and the proved checker return `Var(4)`.
Both reject the control. The same inputs exercised `decide` at its
computed bound and `type_of` with the fuel provided by `tower_complete`.
Separate tests compare eta-equivalent domains with equal, increasing
and decreasing result universes. Only the last is refused. This closes
`M34-PCC-ETA` for functions in these core rules. Agreement with the
running kernel on these examples is tested. There is no source-level
equivalence claim for the whole kernel or proof of record eta here.

### Verification

On macOS arm64 with CPython 3.15.3 from the pcc checkout, the following
commands used pcc's own checker and standalone rechecker. Both pytest
provisioning flags were set to 1, `PCC_NO_AUTO_PCC1` and
`PCC_TEST_NO_NATIVE_PROVISIONING`.

- `python -m pcc.proof check` and `python -m pcc.proof export` on
  `rules_quick_complete.py`, `rules_canonical.py` and
  `rules_eta_transport.py` in `pcc/proof/` accepted 1,330 declarations in
  26 modules. `python -m pcc.proof.recheck` accepted 1,585.
- The same three commands on `rules_eta_application.py` accepted 724
  declarations across 14 modules and rechecked 837.
- Guarded pytest with `-x` passed all 157 tests in 16 files, verified by
  individual node reports. Under `tests/proof/` the files were
  `test_rules.py`, `test_canonical.py`, `test_consistent.py`,
  `test_decide.py`, `test_normal.py`, `test_rules_decide_total.py`,
  `test_rules_total.py`, `test_rules_quick.py`,
  `test_rules_quick_complete.py`, `test_rules_short_normal.py`,
  `test_rules_eta.py`, `test_rules_eta_compare.py`,
  `test_rules_eta_results.py`, `test_rules_eta_index.py`,
  `test_rules_eta_lift.py` and `test_rules_eta_transport.py`.
  All five tests in `test_rules_eta_application.py` passed separately.
- `git diff --check` passed. The task board was validated and the
  current state regenerated. No Lean proof dependency, local lake build,
  runtime build, native tests, full suite, bootstrap, CI run or GC work
  was part of this check.

## 2027-01-01 — record eta design

At pcc `9b452ea508`, `machine.py` compares a saturated constructor
against a neutral by comparing its arguments after the parameters with
the neutral's projections, in order. `kernel.py` marks a family only
when it stands alone, has no indices, has one nonrecursive constructor
and at least one field. Field types may depend on preceding fields.
The standalone rechecker has its own implementation.

The proved core has no record declaration, constructor or projection
syntax. Treating them as ordinary opaque constants is a useful baseline
and cannot justify a record equation. First compare a neutral variable
with its reconstruction at a one-field record and run the ordinary
function control. Then prove the field traversal and use it in the
running comparison. Keep the recognizer and parameter instantiation at
the signature boundary. Model an instance by its ordered fields under a
fixed declaration, with projections on neutrals and constructor arguments
on built values. Represent a dependent use by binding its field telescope
in the core. Prove that rebuilding preserves every field and its dependent
use, and exercise actual type inference. No eta rule for arbitrary pairs
of functions is admissible.

`M34-PCC-RECORD-GAP`, `-SCAN`, `-FIELDS` and `-ETA` track these gates.
This entry records source inspection and design. No record experiment,
proof check, native build, GC work or lake build was run for this entry.

## 2027-01-01 — the record witness and the running traversal

In pcc `914c1d2014` (`M34-PCC-RECORD-GAP`), one free variable
`r : Box`, one constructor `box` and one field `x : Nat` suffice.
With zero fields there is no record rule. With a constructor in place
of the variable, projection computation would hide the need for eta.
The kernel accepts both orders of `r` versus `box(r.x)`. In the existing
core grammar the closest opaque presentation has a type R and ordinary
functions get and box. Both sides type check. Their distinct short forms
give a checked refutation of Ext. The kernel also rejects that opaque
presentation. The missing ingredient is the record structure.
`rules_record_gap.py` checked and exported 1,026 declarations over
18 modules and rechecked 1,226. Both focused tests passed.

In pcc `3080fd896b` (`M34-PCC-RECORD-SCAN`), the live `Machine.record_of`
uses the proved saturation check. The constructor/neutral branch calls
the proved `scan`. It accepts exactly when argument p+i of the constructor
agrees with projection i for every i below the field count. Both directions
are proved for an arbitrary comparison callback and parameter count.
Signature recognition, value projection and recursive conversion remain
the machine's inputs to this theorem. The certificate rechecker remains
independent. `rules_record_scan.py` checked and exported 152 declarations
over five modules and rechecked 156. All 32 tests in
`test_rules_record_scan.py`, `test_records.py` and
`test_rules_record_gap.py` passed, including both directions with a
parameter, incomplete applications, wrong offsets, swapped fields and
an iterative 4,096-field test.

The host was macOS arm64 CPython 3.15.3 with both provisioning guards
enabled. No runtime build, native tests, full suite, CI, GC work or
lake build ran. The field interpretation and its use in core inference
are separate gates.

## 2027-01-01 — dependent records and the comparison decision

For `M34-PCC-RECORD-FIELDS`, pcc `c4c92c68fa` adds `rules_record.py`
and `rules_record_check.py`. The instance has a nonempty telescope in
declaration order and typed projection bodies under the subject binder.
A subject supplies its projections by substitution and a constructor
supplies its arguments. The type of the next argument is instantiated
with the preceding ones. Projection after construction and reconstruction
are checked. A use under the field binders is instantiated with a proof
of typing in the original core context. A type field followed by a value
of that type exercises the dependencies. Ten tests passed. Check and export
accepted 827 declarations across 16 modules. Recheck accepted 984.

pcc `0261930db7` proves the equivalence of pointwise field conversion
and conversion under every dependent use at that instance. The forward
direction applies substituted abstractions to related fields and uses
ordinary beta. Selecting the variables gives the reverse direction.
`convert` transports a typing derivation to the other family instance.
Three tests passed. Check and export of `rules_record_equal.py` accepted
897 declarations across 17 modules, recheck 1,046.

pcc `51a2cc4634` (`M34-PCC-RECORD-DECIDE`) computes the height from
the context and the derivations of the fields. Given a tower at that
height or above, `decide` returns evidence of agreement or a refutation
using the proved scan and core comparison on normal forms. The observed
rows have already dropped parameters. The original Box comparison now
agrees with the kernel in both orders. Replacing its field by zero fails
on both sides. Further tests cover dependent fields, swaps and duplicates,
and beta and function eta inside a field. All five passed. Check and export
of `rules_record_decide.py` accepted 1,137 declarations in 23 modules,
independent recheck 1,342.

These guarded host runs on macOS arm64 CPython 3.15.3 used no runtime
build, native tests, full suite, CI, GC work or local lake build. A bounded
attempt to check a declaration can run out of fuel. The subsequent equality
decision on checked values requires no fuel. Equality here concerns the
record at its fixed instance and makes no equation between arbitrary opaque
functions on its carrier.

## 2027-01-01 — record eta in an indexed application

pcc `438df50c94` closes `M34-PCC-RECORD-ETA`. In the live kernel,
r has the one-field type Box, Q is an arbitrary family over Box,
q has type Q r and g expects Q (box(r.x)) and returns Nat.
The unchanged input `App(Var(0), Var(1))` is accepted. Substituting zero
for the projected field causes rejection. Using only opaque functions
also yields rejection. The tests use the kernel's own declaration and
Field syntax, including a sort check for each binding.

The proved representation specializes the record first. The body under
the field binder is Q (box x). A subject supplies its projection for x
and a constructor supplies its explicit argument. `apply_equal` works
for an arbitrary field telescope and preserves the result instantiated
at the actual argument. `infer_call` checks the declaration, both values,
the family and the result before calling ordinary `rules_check.infer`.
`rules_record_application.py` proves both contexts valid, the typing
at Num, and the positive and negative answers of both entry points at
zero fuel. The tests also exercise `decide` at the computed height,
`type_of`, a result depending on q and a family ignoring a malformed
index. All five application tests passed.

The theorem is about records at a fixed instance and their interpretation
by ordered field binders. The core grammar still has no general inductive
declaration compiler. The live machine uses the proved saturation and
field traversal with its own signature flag and recursive equality.
Agreement of these presentations is exercised on concrete terms.
No equivalence proof for the entire Python kernel is claimed.

### Final checks on macOS arm64, CPython 3.15.3

- From the pcc checkout, `python -m pcc.proof check` and
  `python -m pcc.proof export` on `rules_record_application.py`,
  `rules_record_decide.py`, `rules_quick_complete.py` and
  `rules_canonical.py` under `pcc/proof/` checked 1,498 declarations
  across 32 modules. This includes all seven record proof modules,
  the earlier inference, normalization, consistency and decision results.
  The independent `python -m pcc.proof.recheck` accepted 1,760 declarations.
- Guarded host pytest with `-x`, `PCC_NO_AUTO_PCC1=1` and
  `PCC_TEST_NO_NATIVE_PROVISIONING=1` passed 258 distinct selected cases.
  The seven files `test_records.py`, `test_rules_record_gap.py`,
  `test_rules_record_scan.py`, `test_rules_record_check.py`,
  `test_rules_record_equal.py`, `test_rules_record_decide.py` and
  `test_rules_record_application.py` account for 55. Another 158 are in
  `test_kernel.py`, `test_levels.py`, `test_rules.py` and
  `test_rules_eta_application.py`. The remaining 45 are all 42 tests of
  `test_elaborate.py`, the rechecker independence test and both selected
  export tests in `test_recheck.py` for record application and decision.
- An extra run that named the entire `test_recheck.py` file expanded to
  unrelated library proofs. Its process group reached 3,321 MB and the
  3,300 MB guard stopped it after 102 passing tests. The node report
  confirms the 42 elaboration tests and independence test had completed.
  The count above excludes the 59 unrelated export cases, including
  existing collector proofs. The outstanding targeted tests were run
  separately and passed. The entire library export sweep was not resumed.
- `git diff --check` passed. The board was validated and the current
  state regenerated. There was no runtime build, native test run,
  bootstrap, full suite, CI run or local lake build. No GC file, runtime
  source or GC task was changed by this work. The proofs use pcc alone.

## 2027-01-01 — from fixed record instances to declarations

Design at pcc `f1ca2973c4`. The existing instance checker verifies a
carrier and a supplied list of projection bodies. These inputs do not
say whether a declaration was recursive or part of a mutual group.
First isolate that difference with one field. Use a type-valued first
field and a second field of that type to isolate dependency.

Split the running decision at the kernel's existing signature boundary.
The kernel supplies checked constructor shapes, level instances and the
occurrence of the family in normalized binder domains. Prove the record
eligibility test and run that implementation in the kernel. For projection,
open all parameters and then exactly the fields preceding the requested
position. Prove the traversal independently of how a closure is evaluated
and use it in the live kernel. Retain the separate certificate checker.

In the proved calculus, check a parameter telescope and a field telescope
over it. Instantiate fields by simultaneous substitution. Model a fresh
record by the bound variables of the opened telescope, deriving their
typing from that context. Connect the type computed by the traversal
to those typings, then derive reconstruction and use under dependent
binders for the declaration. These gates are tracked by
`M34-PCC-RECORD-DECL-GAP`, `-ELIGIBLE`, `-PREFIX`, `-PROJECTION`
and `-DECLARATION`. Only source inspection and board validation have
been performed for this design. No proof, runtime, GC or lake build ran.

## 2027-01-01 — qualification and dependent projection in the kernel

pcc `2838e667cc` isolates a one-field recursive constructor
`roll : R -> R`. An identity reader on R passes the previous view
checker. The new witness proves that result and that an empty view
never passes. Both the kernel and the independent reader withhold
record status from the recursive declaration. A projection is rejected.
For a genuine record with fields A and x of type A, the kernel and
reader accept x at the type obtained by projecting A. The two tests in
`test_rules_record_decl_gap.py` passed. Check and export accepted 893
declarations in 18 modules and recheck accepted 1,050.

In pcc `554b9f1285`, the running kernel calls `rules_record_eligible.py`.
The proof establishes the equivalence between the decision and one family,
zero indices, one constructor, at least one field and no occurrence of
the family among the normalized binder domains. The constructor result is
excluded. The kernel supplies the checked counts and occurrence information
from its existing quotation and name traversal. Nine tests passed including
a nested occurrence, an occurrence under Pi, one removed by beta, and
rejected changes to the eligibility test. Check and export covered 167
declarations in six modules and recheck 171.

In pcc `c69d5f4254`, `Kernel._field_type` calls the generic traversal
from `rules_record_prefix.py` on the constructor at the subject's levels.
The proof gives an ordered trace, uniqueness and independence from the
current and later projections. The previous kernel evaluated all fields
before slicing. The new implementation requests only the earlier ones.
The test records the actual field accesses at each of four positions in
a family with two parameters and an explicit universe level. The exported
projection functions passed independent checking. All five tests passed.
Check and export accepted 153 declarations in five modules, recheck 155.

These runs used host CPython 3.15.3 on macOS arm64 and guarded pytest.
The syntactic typing theorem for the traversal and general declaration
instantiation remain separate. No native tests, runtime build, full suite,
GC work, CI or lake build ran.

## 2027-01-01 — projection typing without supplied readers

In pcc `6d285299ec`, the same prefix traversal acts on the remaining
binders and a substitution. Its result agrees with sequential dependent
field typing. Every in-range position selects a typed field and every
out-of-range position returns nothing on well-formed inputs. Three tests
passed including an unreduced dependent codomain. Check and export covered
972 declarations over 21 modules and recheck accepted 1,119.

In pcc `ca72076d5f`, `rules_record_open.py` recovers parameters and
observations from any interpretation of the whole declaration. With the
identity substitution these are fresh variables. No projection function
or typing for a reader is assumed. For the telescope A, x of type A the
checker derives the type of the second variable from the first. Rebuilding
the substitution agrees on every term, including under more binders.
Three tests passed. Check and export accepted 992 declarations across
22 modules, independent recheck 1,139.

These checks used macOS arm64 and CPython 3.15.3 without native validation,
runtime or lake builds, GC work, full suite or CI. Two follow-up gates
track the occurrence test on core terms and specialization of the
field context at actual arguments. Their results feed the declaration
checker.

## 2027-01-01 — specialization and general declaration admission

pcc `d0a27be15b` specializes each successive field domain under an extra
binder. The substitution yields a valid context and retains all actual
arguments, including their free variables, in order. The projections
are fresh and independent of the instantiating substitution. Three tests
passed. Check and export covered 1,010 declarations over 23 modules,
independent recheck 1,158.

In pcc `72e15e8c01`, the constructor's family variable has index i under
the first i binders. Replacing that variable alone by a closed term
is a test for occurrence. Its absence is proved equivalent to invariance
under any two substitutions that agree away from the family position.
The test runs on actual normal forms from the typed telescope. Confluence
shows a different normalization witness cannot change the answer. The
same qualification program as the live kernel consumes the resulting
facts. Eleven tests passed including references below binders, shadowing
and the recursive one-field witness. Check and export covered 1,247
declarations over 29 modules, independent recheck 1,456.

pcc `86f398359d` builds the family header from its declared parameters
at the given level. It checks the field universe bound and computes the
height for declaration eligibility. Applying an admitted declaration
checks the actual arguments and carrier, and derives projection and
typed reconstruction for arbitrary consumers in the open context.
The four projection types agreed with the kernel and independent reader
for two choices of the family argument. Six tests passed. Check and
export covered 1,275 declarations over 31 modules, recheck 1,504.

The runs above used macOS arm64 CPython 3.15.3, no native tests, GC work,
runtime build, full suite, CI or lake build. The next check applies
this result to explicit constructor values in the open context.

The scope of `M34-PCC-RECORD-DECLARATION` is qualification and projection
typing at a chosen level instance. Ordinary inductive header and strict
positivity checks remain the responsibility of the running kernel.
`M34-PCC-RECORD-VALUES` records the constructor comparison separately.

## 2027-01-01 — constructor values at a general record declaration

pcc `d0afa20ad0` (`M34-PCC-RECORD-VALUES`) connects an admitted family
application to its fresh record and to explicit constructor values in
the same context. The declaration provides the fresh observations.
The constructor checker verifies each argument at the domain determined
by the parameters and preceding arguments. Reassembling all projections
recovers any checked row. `rules_record_values.decide` returns agreement
or a refutation at the height computed for the two rows.

At the four-field, two-parameter family, both the native record syntax
of the running kernel and the proved interpretation accept reconstruction.
Swapping or duplicating same-typed fields or replacing the second field
by zero leaves a well-typed constructor but comparison fails. Missing,
extra or dependently mistyped fields fail constructor checking. Replacing
the type field by Num makes the final projection a number.

### Checks for the declaration series

On macOS arm64 CPython 3.15.3, `python -m pcc.proof check` and
`python -m pcc.proof export` on `pcc/proof/rules_record_values.py`,
`pcc/proof/rules_record_application.py` and
`pcc/proof/rules_record_decl_gap.py` covered 1,394 declarations across
36 modules. `python -m pcc.proof.recheck` accepted 1,626 declarations
without importing the kernel implementation.

Guarded pytest with `-x`, `PCC_NO_AUTO_PCC1=1` and
`PCC_TEST_NO_NATIVE_PROVISIONING=1` passed 260 distinct cases.
The nine new files under `tests/proof/` account for 49 cases in
`test_rules_record_decl_gap.py` (2), `test_rules_record_eligible.py` (9),
`test_rules_record_prefix.py` (5), `test_rules_record_projection.py` (3),
`test_rules_record_open.py` (3), `test_rules_record_specialize.py` (3),
`test_rules_record_occurrence.py` (11), `test_rules_record_declaration.py`
(6) and `test_rules_record_values.py` (7).
The regression report confirms 211 passes in `test_records.py`,
`test_kernel.py`, `test_levels.py`, `test_elaborate.py`,
`test_rules_record_scan.py`, `test_rules_record_check.py`,
`test_rules_record_decide.py`, `test_rules_record_application.py` and
the single independence test `test_the_second_checker_shares_no_code`
in `test_recheck.py`. The library-wide export parametrization was not run.

The proofs cover declaration qualification, the ordered traversal and
typed interpretation at a chosen level instance. The live kernel still
supplies checked inductive headers, positivity, symbolic level
instantiation, normalized occurrence facts and closure operations.
The independent reader and the kernel were compared on actual
declarations. No theorem equating all Python source to the core model
is claimed. `git diff --check` and task-board validation passed. No GC
work, runtime build, native executable test, bootstrap, full suite, CI
or local lake build ran. The proofs use pcc alone.

## 2027-01-01 — strict positivity of inductive declarations, design

At pcc `60cbad7124`, the record procedure requires absence of the family
in every normalized field domain. An inductive declaration may use the
family as a result. `rules_positive.py` already interprets strictly positive
descriptions by shapes and positions. It does not decide from kernel
observations whether a constructor meets the syntactic rule.

Use one constructor with a single recursive field as the smallest
separating candidate. Change the field to a function taking a member
of the family for the rejection control. Test both against the existing
kernel before integrating the new decision. Keep record eligibility
unchanged. An eligible record is only one special kind of declaration.

For each target, expose type heads and binder domains from the live
machine. Leave normalization, freshness, occurrence queries, conversion
and signature lookup at that boundary. Prove the structural decisions
on these observations, including recursive parameter equality, index
restrictions, higher-order parameters of older families and the rule
for a whole mutually defined group. Route actual constructor checks and
positive parameter inference through those programs. Keep the independent
certificate reader separate. Also derive the simple direct and function
cases from the proved core syntax with its own normalization.

The five `M34-PCC-INDUCTIVE-*` rows track this phase. General inductive
admission also needs universe, header and result typing. This design
targets the strict positivity part. Only source inspection and board
validation have run for this entry. No runtime, GC, CI or lake build ran.

## 2027-01-01 — From a record counterexample to group positivity

* `M34-PCC-INDUCTIVE-GAP` · pcc `381ad8603b`. Before changing the
  declaration checker, `test_rules_inductive_gap.py` compared the same
  two typed inputs at `60cbad7124`. Both failed record admission.
  `Kernel.add_data` accepted `roll : D → D` and rejected
  `bad : (D → D) → D`, with full rollback and successful certificate
  replay for the accepted declaration. This isolates a coverage gap
  between record and inductive admission. The independent checker agrees
  with the kernel. `rules_inductive_gap.py` proves both exclusions.
* `M34-PCC-INDUCTIVE-STRICT` · pcc `89b6129e9b`. For each normalized
  field view, `rules_strict.sound` and `complete` relate a Boolean
  computation to pointwise conditions on domains, heads, every parameter
  and every index. A nested argument needs permission at that position,
  target-free kind domains, a final sort and a strict result. The tests
  include removing the uniform-parameter test and checking that the
  proof no longer passes.
* `M34-PCC-INDUCTIVE-PARAMETERS` · pcc `3891b9f10a`.
  `rules_strict_group.decide` and `infer` decide the constructor group
  and shared parameter judgments over these observations. A single
  sibling, result index or later header binder can defeat a permission,
  including a header with no constructors.

On macOS arm64, host CPython 3.15.3, the three targeted pytest files
passed 1, 23 and 5 tests respectively. For each corresponding module,
`python -m pcc.proof check`, `export` and `python -m pcc.proof.recheck`
passed (checked/rechecked declaration counts 1250/1459, 190/187 and
208/208). Board validation and rendering ran. Kernel integration and
the derivation from typed core inputs have their own rows. No native
build, GC work, full suite, CI or lake build ran here.

## 2027-01-01 — Live strict positivity and direct core design

`M34-PCC-INDUCTIVE-KERNEL` · pcc `084efa0725`. Constructor checking
feeds normalized field scopes and result indices to
`rules_strict_group.constructor`. Parameter inference traverses those
same scopes for all siblings through `rules_strict_group.parameter`.
The machine still opens binders, computes occurrences and conversion,
and looks up earlier permissions. The error path describes a failed
decision. It cannot admit anything. The separate reader is unchanged.

The initial contrast passes after integration. Deliberately forcing a
false refusal in the checked program produced the expected disagreement
with independent replay. Seven integration cases include rollback,
sibling index restrictions, higher-order slots, negative occurrences,
a disappearing occurrence and a hand-written negative certificate.
The guarded host regression run passed all 254 collected nodes across
`test_kernel`, `test_kernel_strict`, `test_families`, `test_levels`,
`test_elaborate`, `test_records`, `test_positive`,
`test_rules_record_declaration`, `test_rules_record_values`,
`test_rules_inductive_gap`, `test_rules_strict`, `test_rules_strict_group`
and `test_recheck::test_the_second_checker_shares_no_code`.
Joint check and export of `rules_strict_group`, `rules_positive` and
`rules_inductive_gap` checked 1351 declarations in 33 modules. The
independent reader rechecked 1556. Host CPython 3.15.3 on macOS arm64,
with native provisioning disabled. No full suite, native, GC, CI or
lake build ran.

The core part will handle a family at its declared parameters under
arbitrary field and function binders. Two additional rows isolate
uniform reference conversion and lifting from one telescope to a list.
These use a common unindexed family header. Indexed and mutually
defined machine inputs already exercise the structural decisions, but
their extraction from typed syntax and the semantic interpretation of
all accepted fields remain outside this core fragment.

Board validation and rendering were rerun with the new dependencies.

## 2027-01-01 — Typed recursive fields and a list of constructors

All three results below use pcc itself. No external proof system is
needed for the declarations, their certificates or replay.

* `M34-PCC-INDUCTIVE-REFERENCES` · pcc `b6bb9678c5`.
  `rules_inductive_ref.reference(p, j)` puts the family under p parameters
  and j newer binders. The actual arguments must agree with the original
  ones up to core conversion, including function eta. `field` and
  `accepts_field` connect the structural test with substitution independence
  in every domain and conversion to the uniform reference at the head.
  The three focused tests passed, including argument order and eta.
  Check and export covered 1287 declarations, replay 1490.
* `M34-PCC-INDUCTIVE-CORE` · pcc `de7d3bfc9c`.
  `rules_inductive.admit` starts from the same typed candidate as the
  record witness. At the computed height, `normalize` produces field
  views. `witness` and `any_run` use uniqueness of normal forms to relate
  them to existence of a positive normal form for each raw field.
  The original two non-records now give opposite inductive decisions.
  Six focused tests passed, including reduction, changed parameters and
  the running kernel's answer on eta-expanded parameters. Check and
  export covered 1346 declarations, replay 1574.
* `M34-PCC-INDUCTIVE-CONSTRUCTORS` · pcc `fe59060442`.
  `rules_inductive_family.form` checks one unindexed header and all
  field lists in its scope. It takes fuel, so a failed formation attempt
  does not prove ill-typing. Once formed, `decide` returns evidence or a
  refutation for the entire list at the maximum field height. The result
  of each constructor is implicitly the family at its own parameters.
  Six focused tests passed, including the empty family, a nullary case,
  a three-constructor tree and a negative field at each position. The
  checked `bad_second` claim covers any tail after a bad second constructor.

The three new test files `test_rules_inductive_ref.py`,
`test_rules_inductive.py` and `test_rules_inductive_family.py` add
15 distinct passes to the preceding 254, for 269 total. Commands ran
on macOS arm64 with the checkout's CPython 3.15.3. Pytest used
`PCC_NO_AUTO_PCC1=1 PCC_TEST_NO_NATIVE_PROVISIONING=1`, fail-fast and a
guarded process group. To reproduce the final certificate from pcc:

```sh
cert="$(mktemp -d)/inductive-family.cert"
set -- pcc/proof/rules_inductive_family.py pcc/proof/rules_inductive_gap.py pcc/proof/rules_positive.py
.venv/bin/python -m pcc.proof check "$@"
.venv/bin/python -m pcc.proof export "$cert" "$@"
.venv/bin/python -m pcc.proof.recheck "$cert"
```

Here `cert` is a fresh output path outside the repository. The joint run
checked 1420 declarations in 38 modules and independently rechecked 1652.
The local `inductive-family.cert` ends in `end 1652` and has SHA-256
`1292ab0b5f305a8d45b910b50a4ad632cbe36d0ed9ecef2628de33f7aeeb5746`.
The final rebase brought in unrelated GC files at `76af63a899` without
changing any tested source. Board validation, rendering and diff checks
ran. No full test suite, native or runtime build, GC work, bootstrap,
CI or lake build ran.

The structural decisions are proved on observations and used for general
declarations in the running kernel. The two new open rows separate deriving
all those observations from typed syntax (`EXTRACTION`) and interpreting
accepted syntax in `rules_positive.Field` (`INTERPRETATION`). Neither
is claimed by this result.

## 2027-01-01 — Extraction design before implementation

Use the existing de Bruijn core. Declare common parameters once. Each
family has its own dependent index telescope and result universe. One
group introduces all its family variables before any constructor fields.
Give every constructor an owner, a field telescope and an explicit
result term. A previous declaration supplies permissions only through
checked admission. Never take a positivity flag or a normalized view
from the caller.

First compare the unindexed decision with the original kernel on a
recursive field at index zero and on a sibling in a result index.
Then recover applications in source order, normalize with reduction
and normality evidence, and use conversion for uniform parameters.
Check fields and results in their actual binder scopes. For earlier
families instantiate the kind with preceding arguments and apply a
higher-order argument to fresh variables under products. Use the
structural decisions already executed by the live kernel. An exhausted
search or failed formation cannot serve as a positivity refutation.
Cross-check with the unmodified kernel and the independent certificate
reader. This design targets the core syntax at a chosen universe
instance. Semantic interpretation remains a separate row.

Only repository inspection and board checks have run for this entry.
No full suite, runtime, native, GC or lake build ran.

## 2027-01-01 — Indexed witnesses, applications and scopes

On pcc `fe59060442` the old direct criterion rejected the field
`D zero` of `roll : D zero → D zero`. The original live kernel
accepted this declaration. Conversely a field-only check has an empty
input for `bad : B A`, where `A` and `B : Type → Type 1` belong to
the same group and `A : Type`. Both kernels reject the occurrence in
the index. Only the first example is an admissible declaration. These
are limitations of the earlier representation.

* `INDUCTIVE-INDEX-GAP`, pcc `0dab706ab3`. Two original contrasts
  passed. The old exclusions and the result occurrence are checked
  in `rules_index_gap` (1350 checked, 1578 independently rechecked).
* `INDUCTIVE-SPINE`, pcc `0dfcd6d2e3`. `rules_spine.run` supplies
  reduction and normality evidence. `split` recovers a bare head and
  normal arguments with an exact reconstruction equation. `reference`
  and `allowed` relate the member test to conversion with the original
  parameters and independence of each index. Three tests passed,
  1319 declarations checked and 1553 rechecked.
* `INDUCTIVE-SIGNATURE`, pcc `6e88c83d7c`. `rules_mutual.prepare`
  checks a nonempty group, shifted family kinds, dependent indices,
  common parameters and every field and result at its owner's universe.
  A successful result exposes a reduction to the owner's application
  with the exact arity and uniform parameters. Positivity is tested
  afterwards. Sixteen tests passed, 1354 declarations checked and
  1618 rechecked.

Each module passed check, export and independent certificate replay on
macOS arm64, host CPython 3.15.3. Tests used fail-fast with both native
provisioning guards. The board was validated and rendered. No full suite,
GC, native code, runtime, CI or lake build ran. Nested observations and
the checked history of older permissions are the next two rows.

## 2027-01-01 — Extraction from raw indexed and mutual groups

`M34-PCC-INDUCTIVE-EXTRACTION` is complete for its stated correspondence
from typed core declarations to the structural inputs. The public entry
point `rules_extraction.extract(depth, fuel, previous, group)` accepts
only search limits and raw syntax. It starts at the empty signature.
No normalized term, callback, field view, parameter flag or typing proof
is supplied by the caller.

### Checked derivations

* `M34-PCC-INDUCTIVE-OBSERVATIONS`, pcc `921ff8f8a5`.
  `rules_observe.Reading` is indexed by the original field, scope and
  particular view. It retains the path and normal form. The head slot
  distinguishes local variables, siblings and earlier families. Reading
  an earlier family requires typed lookup. Each argument substitutes
  into the remaining kind before the next slot. Opening a higher-order
  argument shifts the argument and target and applies fresh variables.
  Omitting a substitution breaks the proof. The host import initially
  tried to evaluate a projection on a type variable. Moving the shape
  equality into constructor evidence fixed it. All five tests passed
  on the corrected source. Check and export covered 1400 declarations,
  independent replay 1673.
* `M34-PCC-INDUCTIVE-GROUP-INPUT`, pcc `5c19e7d755` and `5c9f9bb7a8`.
  `rules_group_input.Derived` pairs every constructor with its fields
  in binder order and the checked result at its declared owner. Result
  indices start after the parameter prefix, under all fields. Tables
  for all names and parameter positions include normalized later header
  domains. `permission` and `enabled` relate each stored bit to the
  group rule in both directions. The five table tests passed, 1507
  declarations checked and 1810 rechecked. `rules_extraction.History`
  permits an extension only with typed syntax, derived inputs, a proof
  of group positivity and exact equations for the new scope and library.
  A mutant assigning every earlier parameter permission fails to check.
* `rules_extraction_examples` proves five closed computations by
  reflexivity at `5c9f9bb7a8`. The indexed roll and the mutually
  recursive even/odd declarations succeed. A sibling in a result index
  is refused. After replay of the same higher-order family, a positive
  body succeeds and a negative one is refused. No hand-built views are
  used. Both original contrasts now agree with the running kernel.

### Checks and scope

The six focused pytest files for `rules_index_gap`, `rules_spine`,
`rules_mutual`, `rules_observe`, `rules_group_input` and
`rules_extraction` passed 2, 3, 16, 5, 5 and 23 tests. The last file
translates the same raw declarations into live terms, checks rollback
and compares admitted permissions with independent replay. The final
closed mutual term was also compared to the runtime parity input.
The additional guarded regression set passed 188 of 188 collected
nodes across `test_families`, `test_kernel_strict`, `test_kernel`,
`test_levels`, `test_rules_inductive_gap`, `test_rules_inductive_ref`,
`test_rules_inductive`, `test_rules_inductive_family`,
`test_rules_strict`, `test_rules_strict_group` and
`test_recheck::test_the_second_checker_shares_no_code`.
Total 242 distinct tests on macOS arm64 with CPython 3.15.3,
`PCC_NO_AUTO_PCC1=1`, `PCC_TEST_NO_NATIVE_PROVISIONING=1` and fail-fast.
Incoming changes on rebase did not change the tested checker or its
proof dependencies.

```sh
cert="$(mktemp -d)/indexed-full.cert"
set -- pcc/proof/rules_extraction_examples.py pcc/proof/rules_index_gap.py
.venv/bin/python -m pcc.proof check "$@"
.venv/bin/python -m pcc.proof export "$cert" "$@"
.venv/bin/python -m pcc.proof.recheck "$cert"
```

Check and export covered 1538 declarations in 43 modules. Independent
replay checked 1850. The local certificate ends in `end 1850`, SHA-256
`3de98a16b9b97c2f544a87f2a590cdb091df3881d8cdb55c2c32732bdadb76ed`.
Board validation, rendering and diff checks ran. No full suite, CI,
native or runtime build, GC work, bootstrap or lake build ran.

The claim concerns the core syntax at a chosen universe instance.
`Just` contains a decision on proved inputs. `Nothing` may indicate
insufficient depth, insufficient reduction fuel, failed formation or
an unavailable history. It does not establish negative occurrence.
Sufficient bounds and formal simulation of the full live observation
path are separately tracked as `EXTRACTION-TOTAL` and `MACHINE`.
The unmodified live kernel still uses the structural decisions with
its own evaluator. `INTERPRETATION` remains open for the semantic
construction of positive descriptions and induction.

## 2027-01-01 — Plan for interpretation, bounds and simulation

Use a term model. In a valid extension of a checked signature, index
construction evidence by the actual type and value. An introduction
selects a constructor of the right member, supplies its parameters and
fields, and returns its specialized result. Across the whole signature
an earlier application is a recursive obligation at its own specialized
type. Function arguments are opened at typed terms. This keeps
dependencies on earlier values expressible without putting recursive
evidence to the left of an arrow. Reuse the checked positive family for
construction, matching and induction.

For search, distinguish a proof of termination of an individual reading
from bounds for the entire raw input. For simulation distinguish local
primitive contracts from equality of decisions. Include negative tests
for the proposed bridges. The three existing rows retain their original
exit criteria. This entry records design and board validation only.
No runtime, GC, CI or lake build ran.

The three parent rows are in progress.

## 2027-01-01 — Interpretation in a model of typed terms

* pcc `3465eb98af`, `INDUCTIVE-INSTANCE`. A site in a replayed
  history determines the group and the newer binders. `admitted`
  retrieves the checked declaration. `instantiated` proves substitution
  through the actual parameters and dependent fields, including
  weakening across newer groups and local variables. `result_type` and
  `instance_head` prove the substituted result is a type and reduces
  to its original member at the substituted arguments. Three tests
  passed. Check and export covered 1552 declarations, replay 1872.
* pcc `d0d25c253b`, `INDUCTIVE-FIELD-MODEL` and
  `INDUCTIVE-INTERPRETATION`. The chosen semantics is a term model in
  a valid extension of an accepted signature. At a legal instance the
  constructor symbol must have the corresponding polymorphic type.
  `constructed` derives the actual application type. `description`
  builds one positive family for the entire history. `Then` stores
  realizations, `With` visits each field at its dependent type, and
  `Under` requests the result at each typed argument. An earlier
  family reached under an application reenters the same tree at its
  specialized type and value. Each recursive argument requires its
  construction evidence. There is no assumption that every open term
  already has such a tree.
* `constructor`, `cases`, `tag`, `compute`, `reconstruct`,
  `induction` and `induction_step` are checked uniformly in the
  model and instance. `rules_field_example` replays a declaration
  from scratch and computes both the successor tag and depth one by
  reflexivity. Check and export of the example covered 1726 declarations
  in 46 modules, independent replay 2054. The five model tests passed.

These results give the requested interpretation at legal term instances.
They do not assert a model in all set-theoretic universes or completeness
of the machine. Both test files ran under the guarded CPython 3.15.3
runner on macOS arm64. Board validation and rendering ran. No native,
GC, runtime, full suite, CI or lake build ran.

## 2027-01-01 — Machine simulation at the observation boundary

* pcc `05df01feca`. `rules_locations` relates injectively numbered
  signature entries and neutral levels to de Bruijn indices. The
  address survives fresh extension. The scan over both sorts of address
  agrees with substitution independence for all core terms. Given
  normal quotations with reduction paths, `read_body` relates evaluation
  in an extended environment to substitution for the binder. Three
  tests compared actual levels, names and closure opening. Check and
  export covered 1697 declarations, independent replay 2019.
* pcc `4b0b50e98f`. `rules_simulation` proves strict verdict equality
  through product flattening and nested arguments. Two-way coverage
  allows repeated shared domains and different constructor orders.
  Three tests passed including a mutation of the domain offset.
  Check and export covered 242 declarations, independent replay 236.
* pcc `097a722f44`. For an actual `Judgment`, `simulation` yields
  equality of the group acceptance bit and every valid permission
  bit. `quoted_hit` reduces paired occurrence checks to normalization
  evidence. The eight integration tests captured the machine's
  constructor views and permission inputs on the same raw declarations,
  including a telescope with two binders, reordered siblings, repeated
  domains and a dependent higher-order parameter. The first instrument
  counted core calls as well. Limiting capture to the live declaration
  corrected that measurement. Check and export covered 1869 declarations
  in 49 modules, independent replay 2227.

`INDUCTIVE-SIMULATION` and `INDUCTIVE-MACHINE` concern corresponding
runs on the shared core. The assumptions are an injective naming and
owner correspondence, the same declared arities and index positions,
evaluation/quotation respecting reduction and binder opening, and
primitive conversion respecting core conversion, including earlier
permissions when entering a nested application. The relation on tables
requires both directions of coverage and corresponding head and slot
observations. It assumes no field or group outcome. This conditional simulation
leaves CPython and the implementation of the external primitives outside
the proof. Native and runtime builds, full suite, GC, CI and
lake build were not run. Focused tests used guarded CPython 3.15.3 on
macOS arm64. Board validation and rendering ran.

## 2027-01-01 — Typed search plan

Keep raw formation separate. The quantified input to the bounds row
is an already formed declaration and its approved history. Reuse them
directly so a later search cannot fail by attempting formation again.
As in the core type checker, a tower is needed at a finite calculated
height. A dependent sequence can ask for different heights at different
nodes. Build the sequence by well-founded recursion, then bound its
two resources and prove stability of its actual executable evaluator.
The existing raw convenience function still has its separate formation
limit. The targets are a typed normalization schedule, typed spine
descent and whole-group composition. Board checks ran for this entry.

## 2027-01-01 — Adequate budgets for well-formed groups

`M34-PCC-INDUCTIVE-EXTRACTION-TOTAL` is discharged by the typed route
on an approved history and a formed raw group. Inputs are the existing
`State[gs]` and `Typed[state.ctx, group]`. No input reading, arity
oracle, permissiveness bit or predeclared termination bound is needed.

| Supporting row | pcc | Claims checked in pcc | Check / replay |
| --- | --- | --- | --- |
| LIMITS | `141000776e` | The actual reduction search returns the same path and normality certificate at all sufficient limits. Applications to fresh variables remain typed. | 1827 / 2186 |
| LIMITS | `3eba151bd4` | Entering an occupied slot decreases cost strictly. Opening its argument under any number of fresh binders preserves the cost of its normal form. | 1712 / 2034 |
| REQUESTS | `36695af9f2` | `bounds` computes sufficient limits for a dependent request tree, with an equation for all larger budgets. Any two sufficient certificates give equal results. | 1708 / 2029 |
| SPINE-TYPING | `63a2f51630` | Replay preserves all older parameter binders through signature extensions, weakening and specialization. | 1581 / 1894 |
| SPINE-TYPING | `a5cb94d7b4` | The least type of each application prefix gives the actual argument type and prevents undersupply at a sort. Construct a finite plan for every typed domain. | 1923 / 2299 |
| TYPED-GROUP | `5dbb67bd75` | Schedule all fields and later header domains for every name and parameter. The computed limits stabilize the whole judgment and therefore its verdict. Closed indexed computation and correspondence checked jointly. | 2041 / 2412 |
| REQUESTS | `4da8d23da8` | `terminates` gives accessibility for the budget computation. `progress` proves that the tower at the requested height gives a finished answer or a strict subtree. | 1949 / 2325 |

The host driver `inspection.inspect_formed` builds the requested
finite universe towers using `ground` and `taller`. The checked
`advance` selects the next subtree. Each request chooses its own
height. The driver passes the tower to the checked step. The host
orchestration is tested. The proof concerns its specified transitions
on legal inputs.

`inspection.inspect_raw(formation_fuel, previous, group)` replays
previous groups and calls the typed route. A failed initial formation
attempt or invalid history yields `Nothing`. A negative positivity
decision is preserved in `Just(budget)`. The numeric arguments to
`rules_typed_group.inspect` count typed requests and developments per
request. They are specific to that evaluator. The old raw depth-first
entry point has a separate budget convention. The result does not bound
formation from ill-typed input, machine time or Python stack usage.

The checked example computes a single request and zero developments
for `ROLL`. The mutual parity example takes eight requests. The
sibling in a result index takes none and is rejected. Tests include a
positive reduction budget, exactly sufficient limits, larger limits,
one missing request or development, negative siblings, changed
dependent kinds, and admission against the original live checker.
The documented Python example was also executed successfully.

### Combined verification on pcc main at `4da8d23da8`

```sh
cert="$(mktemp -d)/inductive-final.cert"
.venv/bin/python -m pcc.proof export "$cert" \
  pcc/proof/rules_plan_progress.py pcc/proof/rules_budget_example.py \
  pcc/proof/rules_field_example.py pcc/proof/rules_correspondence.py
.venv/bin/python -m pcc.proof.recheck "$cert"
```

The final export checked 2159 declarations in 62 modules. The separate
reader rechecked 2538 declarations. The certificate ends with
`end 2538` and the local SHA-256 is
`ae908d4e734218241ea09f3791e64026c74f2ba22f29be19db69d6131d171f8a`.

The guarded host runs passed 140 distinct tests on macOS arm64, CPython
3.15.3. Pytest used `-x`, `PCC_NO_AUTO_PCC1=1` and
`PCC_TEST_NO_NATIVE_PROVISIONING=1`. The 50-node and 89-node logs
have 111 distinct nodes together. They cover `test_rules_run_total`,
`test_rules_spine`, `test_rules_mutual`, `test_rules_extraction`,
`test_rules_observe`, `test_rules_typed_group`, `test_rules_schedule`,
`test_rules_typed_reading`, `test_rules_group_input`, `test_kernel_strict`,
`test_families` and `test_recheck::test_the_second_checker_shares_no_code`.
The other 29 are the instance, field model, location, simulation,
correspondence, opening depth, kind prefix and progress tests. The 16
instance, model and correspondence tests were repeated at the final
revision after the shared reader changed. Repeated nodes count once.

The task board was validated and rendered. All three parent rows and
their supporting claims now have empty boundaries. The existing live
evaluator and the untyped host driver remain outside the proof language.
No full suite, native run, runtime build, bootstrap, GC action, CI or
lake build was performed for this work.

## 2027-01-01 — Design and reproductions for raw input and primitive results

At pcc `4da8d23da8` a nullary constructor returning its family D
succeeds at zero fuel. Replacing its result with (λX : Sort 0. X) D
makes `inspect_raw(0, Nil(), g)` return Nothing although
`Kernel.add_families` accepts. Recursion on two successors with
constant motive Sort 0 and an identity step still fails at three
developments and succeeds at four. These are search misses.
The machine quotes zero as NatLit(0). A literal syntactic comparison
against Const("zero") fails even on this closed term. Decoding the
numeral restores agreement. No semantic discrepancy was observed here.

Use one syntax-derived tower request per term. Recover both normal
forms and least typing from the decision proof. Compose these requests
as a finite tree through changing dependent contexts and retain typed
inspection after formation. For primitive evaluation, use the same
proof to produce normal forms, validate independent quotations and
decide conversion. Keep live output untrusted and test incorrect
observations separately. The scope is the shared de Bruijn language
and its named signature embedding. CPython, general case trees and
foreign extensions are outside this claim. This entry records the
design and direct host probes only. No new certificate yet.

## 2027-01-02 — Raw formation reaches a decision

* pcc `710bcec7bf`, `rules_raw_query`. At the calculated tower
  height, a reply either rules out every typing or retains the least
  type, its derivation and both normal forms. Each of the two universe
  questions returns Dec. Three tests passed. Check and export covered
  1161 declarations in 21 modules and independent replay 1410.
* pcc `cc4c12e194`, `rules_raw_result`. Inversion of a bare head
  under application and uniqueness of normal forms make a wrong
  owner, arity or parameter a refutation of *every* result witness.
  Two tests passed. Check and export covered 1371 declarations in 35
  modules and independent replay 1634.
* pcc `5dc2bceaf9`, `rules_raw_formation` and `inspection`.
  Accessibility and progress at the requested finite tower heights
  lead to leaves of type Dec[Typed[ctx, g]]. Each negative premise
  carries its projection out of the full goal. Parameters, indices,
  lifted signatures, fields, and the result in its final scope are
  addressed. The driver replays the prefix in dependency order via
  register and uses the earlier proved bounds only *after* formation.
  The live beta and two-successor examples now succeed through
  inspect_auto, including as previous declarations. Negative structural
  decisions remain visible. Eighteen tests passed. Check and export
  covered 1571 declarations in 40 modules and independent replay 1879.

These gates ran locally on macOS arm64 with CPython 3.15.3 using the
pcc proof checker. The previous numeric API remains available as a
bounded experiment. The new route requires no supplied search limits.
No bound on host resources, full suite, CI, runtime build, full lake
build, GC checks or release packaging is claimed.

## 2027-01-02 — From assumptions on live primitives to checked observations

* pcc `174a5c4fbb`, `rules_machine`. The operational steps cover the
  nine term constructors. Closure application extends the saved
  environment. Opening at a fresh level shifts it first. Evaluation
  produces a reduction of the substituted source. Confluence with
  the computed normal form completes forcing and subject reduction
  types the result. No readback path or conversion oracle is an input
  to execute. Three tests passed. Check and export covered 1736
  declarations in 43 modules and independent recheck 2062.
* pcc `2d54b4e1a7`, `rules_machine_quote`. The quotation language
  records levels and slots separately. Its encoding compresses closed
  successor chains. Decoding is a left inverse, and a scope check
  rules out truncated subtraction at invalid levels. Scanning the
  image agrees with substitution independence. Three tests passed.
  Check and export covered 1729 declarations in 42 modules and
  independent recheck 2035.
* pcc `e5549b8bb7`, `rules_machine_certificate`. A report is
  decidable from raw syntax and an untrusted quote. A successful one
  recovers the typed source, scope, reduction, normality and typed
  target. The occurrence and conversion bridges compare with any
  independently normalized core inputs. Both lies about conversion
  are refutable. Three tests passed. Check and export covered 1788
  declarations in 46 modules and independent recheck 2116.
* pcc `c6e63a305c`, `rules_live_request`, `live_inspection` and
  `inspection`. The optional live driver consumes the certified
  machine image in both continuations. Both moves provably descend.
  It checks occurrence and argument-to-local conversion against the
  actual machine including eta. The named boundary uses a supplied
  injective table of declared family names. During raw inspection
  pending family slots are represented by open variables. Invalid
  machine reports raise Disagreement separately from declaration
  failure. Nineteen tests passed, including mutated live callbacks.
  Check and export covered 2090 declarations in 62 modules and
  independent recheck 2475.

The trusted input to the old table simulation has changed for this
checked route. The uninstrumented Python evaluator is still external.
The semantic checks concern each submitted observation. They neither
establish that Python always produces a report nor verify unrelated
definitions, metas, compiler code or all kernel declarations. Signature
alignment and coverage of corresponding tables remain the explicit
structural premises of that simulation. The independent inspector has
no dependency on a live evaluator. Local host checks only. No runtime
build, GC work, full test suite or full lake build. The next row
records closed diagnostic computations in the proof language itself.

The primitive and live observation rows cover the operations and
acceptance conditions above. Both required verification gates passed
on these precise claims. The concrete example row remains open.

## 2027-01-02 — Closed computations and combined replay

pcc `main` at `dc3c4ef9bb`. The two applications of `advance` in
`rules_raw_examples.py` supply the two requested towers of height
three, one for the header and one for the result. Both declarations
compute to successful formation by reflexivity. The old zero- and
three-fuel attempts respectively compute to Nothing. The same file
computes acceptance for the live compact zero and refusal for a
changed digit. Both example tests passed. The public example in
`docs/research/agda-class-proof-checker-exploration.md` also ran
successfully. The public entry is `inspection.inspect_auto(previous,
group)` or `inspect_auto(previous, group, live=kernel)` for comparison.

Combined verification on macOS arm64 with CPython 3.15.3, in the
pcc checkout, using the local pcc checker and the independent reader.

```sh
set -- pcc/proof/rules_raw_examples.py pcc/proof/rules_live_request.py \
       pcc/proof/rules_correspondence.py pcc/proof/rules_field_example.py
cert="$(mktemp -d)/core-inspection-final.cert"
.venv/bin/python -m pcc.proof check "$@"
.venv/bin/python -m pcc.proof export "$cert" "$@"
.venv/bin/python -m pcc.proof.recheck "$cert"
```

Check and export each covered **2286 declarations in 70 modules**.
Independent replay covered **2676 declarations**. The local
`church-turing-scratch/total/core-inspection-final.cert` has 2063356
bytes and SHA-256
`f03253dc8d7347514e9312ed6b30d1a9fbfb9e1727b6ce74dd0a0b8d20c9cc96`.
The serialized file contains the recovery, correct and changed digit,
certificate, descent, raw termination and table simulation theorems.
An initial command wrapper failed before launching the combined check.
The direct command above completed successfully.

**201 targeted tests passed** with
`PCC_NO_AUTO_PCC1=1 PCC_TEST_NO_NATIVE_PROVISIONING=1` and pytest
`-x`. Per-commit runs covered 53 tests in eight new files for raw
query, result, formation, machine, machine quote, machine certificate,
live request and closed examples. The separate regression run covered
148 tests at `c6e63a305c` before the closed examples and documentation
commit. Its recorded node IDs cover kernel, typed group, plan progress,
correspondence, locations, extraction, mutual, decide total, spine,
schedule and the second checker's import independence. No pending
or failed nodes. The board validated and the generated summary was
refreshed. No GC changes or tests, native runtime build, bootstrap,
full pytest run, CI, full lake build or release archive. The proof
does not use Lean. The repository hook performed its offline gates.
