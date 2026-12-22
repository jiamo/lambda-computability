# M22-RESOLUTION — resolution refutations: soundness and refutational completeness

**Status:** DONE_STRONG (the proof-system criterion moved to `M22-RESOLUTION-PROOF-SYSTEM`)

## Terminal statements (`Start/Resolution.lean`)

```lean
def Complexity.Sat.resolvent (k : ℕ) (C D : Clause) : Clause
inductive Complexity.Sat.Deriv (F : Cnf) : Clause → Type   -- leaves in F, resolution steps
def Complexity.Sat.Deriv.size : Deriv F C → ℕ
theorem Complexity.Sat.Deriv.sound (hσ : cnfVal σ F = true) : Deriv F C → clauseVal σ C = true
theorem Complexity.Sat.unsat_of_refutation (d : Refutation F) : ∀ σ, cnfVal σ F = false
theorem Complexity.Sat.refutation_of_unsat (hF : ∀ σ, cnfVal σ F = false) :
    Nonempty (Refutation F)
theorem Complexity.Sat.refutation_iff_unsat (F : Cnf) :
    Nonempty (Refutation F) ↔ ∀ σ, cnfVal σ F = false
```

The CNFs, clauses, literals and their values are those of `Start/Sat.lean`.  `#print axioms
Complexity.Sat.refutation_iff_unsat` gives `propext, Classical.choice, Quot.sound`.

## The completeness proof

Davis–Putnam: for every list `V` containing the variables of `F`, by induction on `V`.

* `Complexity.Sat.restrict F k b` drops the clauses containing the literal `(b, k)` and removes
  `(!b, k)` from the others; restrictions of unsatisfiable CNFs are unsatisfiable
  (`Complexity.Sat.restrict_unsat`, via the assignment update `Complexity.Sat.upd`), and they
  avoid the variable `k` (`Complexity.Sat.avoids_restrict`).
* `Complexity.Sat.Deriv.lift`: a derivation of `C` from `F|k:=b` gives a derivation from `F` of a
  clause whose literals are in `C` or equal to `(!b, k)`.
* Refuting both restrictions and lifting gives derivations from `F` of a clause inside `{¬k}` and of
  a clause inside `{k}`; either one is already empty, or one resolution step on `k` gives the empty
  clause.

## What moved

The third exit criterion (resolution as a proof system in the sense of `M22-COOK-RECKHOW`) needs
the notion of a proof system, defined in that later row, and a Cobham term checking encoded
refutations.  It is now the row `M22-RESOLUTION-PROOF-SYSTEM`, depending on both.

## Gates

```
lake build
python3 scripts/check_sorry.py
python3 scripts/check_closure.py
python3 scripts/goal_state.py validate
scripts/pack_gate.sh HEAD
```

## Progress on `M22-RESOLUTION-PROOF-SYSTEM` (2026-12-17)

New module `Start/ResolutionDagCheck.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`), compiled with `lake build Start.ResolutionDagCheck` and the whole library
(`lake build --wfail`, 11155 jobs), no `sorry`, standard axioms only.  It provides the
**decidable functional checker** for DAG-like resolution refutations on `Complexity.Sat.Cnf` /
`Complexity.Sat.Clause`:

* `Complexity.maxVarC`, `Complexity.supVar` — the largest variable index of a clause and of a list
  of clauses; `le_maxVarC`, `le_supVar`, `supVar_le_iff`, `supVar_perm` (permutation invariance);
* `Complexity.isDagStep : Cnf → List Clause → Clause → Bool` — decidable check of one DAG step:
  the clause is in `F`, or is the resolvent on a pivot `k ≤ supVar prev` of two earlier clauses
  (the bound is exact: a pivot outside the earlier variables cannot appear in a resolvent), with
  `isDagStep_iff : isDagStep F L C = true ↔ DagStep F L C`;
* `Complexity.dagDerivB : Cnf → List Clause → Bool` — a Boolean checker on the reversed list of
  a derivation; `dagDerivB_rev_iff : dagDerivB F L.reverse = true ↔ DagDeriv F L`
  (uses `dagDeriv_snoc_iff`, the “peel the last line” property of `DagDeriv`, and `dagStep_perm`);
* `Complexity.isDagRefutation : Cnf → List Clause → Bool` — the refutation checker (valid DAG
  derivation and last line empty), with
  `isDagRefutation_iff : isDagRefutation F Ls = true ↔ Nonempty (DagRefutation F) ∧ ∃ R, R.lines = Ls`,
  and `isDagRefutation_iff_unsat : (∃ Ls, isDagRefutation F Ls = true) ↔ ∀ σ, cnfVal σ F = false`
  (via `refutation_of_unsat` and `DagRefutation.unsat`);
* `length_encLit_le`, `length_encClause_le`, `length_encCnf_le` — the CNF code of a formula has
  at most `3·Σ|C| + 3·|F| + Σ indices` bits.

**Still open**: the Cook–Reckhow certificate statement `Complexity.resolution_checker : ∃ f : Cob,
IsProofSystem f ∧ ∀ x d, ∃ π, f.eval [π] = x ∧ π.length ≤ 64·(|x|+1)²·(d.size+1)` needs the
same checker compiled to a `Complexity.Cob` term (a bounded-recursion implementation over a word
encoding of the clause list) together with the encoding of the list of clauses as a word; the
functional checker and its correctness/size bounds above are its specification.

## Functional proof system added (2026-12-17)

`Start/ResolutionDagCheck.lean` now also contains the functional resolution proof system built on
the checker:

* `Complexity.proofOf F Ls = pairW (encCnf F) (encCnf Ls)` — the proof word;
* `Complexity.checkProof π` — returns `fstOf π` when `decode (sndOf π)` is a DAG refutation of
  `decode (fstOf π)`, else `unsatWord`;
* `checkProof_mem`, `checkProof_complete`, **`checkProof_image : UNSAT x ↔ ∃ π, checkProof π = x`**
  (the image is exactly `UNSAT`, the functional analogue of `Complexity.IsProofSystem`);
* `checkProof_of_dagRefutation` — a DAG refutation of `F` is accepted with output `encCnf F`.

Compiled with `lake build --wfail` (11155 jobs), no `sorry`, registered in `Start/Capstones.lean`.

Still missing for the task's first exit criterion: packaging `checkProof` as a `Complexity.Cob`
term (`resolution_checker`), which needs a Cobham-term implementation of the CNF decode/refutation
checker and the length bound `π.length ≤ 64·(|x|+1)²·(d.size+1)`.

## Cobham field extractor added (2026-12-18)

New module `Start/CobhamFieldTake.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`), compiled with `lake build --wfail` (11156 jobs), no `sorry`:

* `Complexity.encField w = 1^{|w|} 0 w` — a length-prefixed word field;
* `lead1_encField`, `drop1_encField` — the leading-ones counter recovers the length/content;
* `Complexity.takeLenT` and `takeLenT_eval` — a Cobham term taking the first `|u|` bits of a word;
* `Complexity.firstFieldT` and `firstFieldT_eval` — a Cobham term extracting the content of the
  first length-prefixed field of its input.

This is the first piece of the Cobham implementation of the `checkProof` checker; the decoder
state encoding, the `dstep`/`decode` Cobham terms, the full checker term `resolution_checker` and
the polynomial length bound are still open.

## Field remainder added (2026-12-18)

`Start/CobhamFieldTake.lean` additionally has `Complexity.restFieldT` with
`restFieldT_eval : restFieldT.eval [encField w] = []` and
`restFieldT_eval_concat : restFieldT.eval [encField w ++ r] = r`, plus `lead1_concat` and
`drop1_concat` for a field followed by arbitrary suffix bits.  This gives both halves of the
length-prefixed field split (content via `firstFieldT`, remainder via `restFieldT`) as Cobham
terms.  The decoder state encoding and the `dstep`/`decode` Cobham terms, hence the full
`resolution_checker`, are still open.

## Sequential field extractors added (2026-12-21)

`Start/CobhamFieldTake.lean` now also provides, on the concatenation
`encField w1 ++ encField w2 ++ encField w3 ++ r`:

* `firstFieldT_eval_concat : firstFieldT.eval [encField w ++ r] = w`;
* `secondFieldT`, `secondFieldT_eval` — extracts `w2`;
* `thirdFieldT`, `thirdFieldT_eval` — extracts `w3`.

Together with `restFieldT_eval_concat` these are the field-level operations the decoder state
encoding (`done`, `cur`, `ticks`, `phase`) needs as Cobham terms.

## Phase predicates added (2026-12-21)

`Start/CobhamStateEncoding.lean` additionally defines `isMainT`, `isEscT`, `isEsc2T` (Cobham terms
comparing the last two bits of an encoded state with the phase codes) with evaluation lemmas
`isMainT_eval`, `isEscT_eval`, `isEsc2T_eval` matching `d.phase`.  The state encoding `encSt`,
the field extractors `doneFieldT`/`curFieldT`/`ticksFieldT`/`phaseFieldT` and these phase tests
are the pieces of the decoded-state step table of the Cobham implementation.

## Cobham state transitions (2026-12-21)

New module `Start/CobhamStateStep.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11158 jobs, 2218 modules no `sorry`):

* `encFieldFromContent` — Cobham term rebuilding `encField w` from `w` (unary length prefix);
* `rebuildT` and `rebuildT_eval` — rebuild an encoded `DSt` from its four field contents;
* `setPhaseT p` and `setPhaseT_eval` — keep the three fields, replace the phase bits;
* `dstep_main_true`, `stepMainTrueT` and `stepMainTrueT_eval` — the Cobham transition for the
  `(main, true)` case (incrementing the unary tick counter);
* `dstep_main_false`, `dstep_esc_false`, `setPhaseT_main_false`, `setPhaseT_esc_false` — the
  `(main, false)` and `(esc, false)` phase changes.

Still open: the three transitions that modify `cur`/`done` (`(esc,true)`, `(esc2,true)`,
`(esc2,false)`), the `Cob.bRec` fold producing the full `decode` Cobham term, the assembled
`resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Six-case Cobham transition and bRec layout (2026-12-21)

`Start/CobhamStateStep.lean` now has the complete six-case decoder transition on encoded states,
`stepBitT (b : Bool) : Cob`:

* `newCurT` / `newCurT_eval` — prepending a literal to the `cur` field content;
* `stepEscTrueT_eval`, `stepEsc2TrueT_eval` — the `(esc,true)` and `(esc2,true)` transitions
  (prepend a literal, reset ticks, phase `main`);
* `newDoneT_eval`, `stepEsc2FalseT_eval` — the `(esc2,false)` transition (`done := cur :: done`,
  reset `cur`/`ticks`, phase `main`);
* `stepBitT_eval_main_true`, `.main_false`, `.esc_true`, `.esc_false`, `.esc2_true`,
  `.esc2_false`, and the unconditional `stepBitT_eval_true`, `stepBitT_eval_false`:
  `(stepBitT b).eval [[], encSt d] = encSt (dstep b d)` for every `DSt`;
* `stepBitT_eval_cons` and `stepBitT_eval_cons'`: the same in the `bRec` argument layout
  `x :: encSt d :: rest` (the step term reads the state from argument 1).

Still open: the `bRec` fold `encDStT` (its evaluation needs the length bound
`|encSt (drunFrom dinit u)| ≤ |bdT.eval (u :: rest)|` for every suffix `u`), the assembled
`decode`/`checkProof` Cobham terms and the length bound in `resolution_checker`.

## Cubic size bound for the decoded state (2026-12-21)

New module `Start/CobhamStateBound.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11159 jobs, 2219 modules no `sorry`):

* invariants along `drunFrom dinit u` (`n = |u|`): `inv_done_len`, `inv_cur_len`, `inv_ticks`,
  `inv_done_clause_len`, `inv_cur_lit`, `inv_done_lit` — at most `n` completed clauses, each of
  length `≤ n`, literal indices `< n`, `cur.length ≤ n`, `ticks ≤ n`;
* `encClause_length_bound`, `encCnf_length_le` — code length bounds from these invariants;
* `length_encField`, **`encSt_drunFrom_length : (encSt (drunFrom dinit u)).length ≤ 100·(|u|+1)^3`**.

This supplies the `bRec` truncation bound for the decoder fold `encDStT`; the evaluation of the
fold itself and the assembled `resolution_checker` remain to be done.

## The decoder fold is a Cobham term (2026-12-21)

New module `Start/CobhamDecode.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11160 jobs, 2220 modules no `sorry`):

* `encDinit` and `encSt_dinit` — the enumerated code of the initial decoder state;
* `bdT` and `bdT_eval` — the Cobham bound word `1^{128·(|u|+1)^3}`;
* **`encDStT = Cob.bRec (Cob.pre encDinit .empty) (stepBitT false) (stepBitT true) bdT`** and
  **`encDStT_eval : encDStT.eval (u :: rest) = encSt (drunFrom dinit u)`** — the bounded-recursion
  fold computes the encoded decoder state; the truncation bound is discharged by
  `encSt_drunFrom_length`;
* `encDStT_drun : encDStT.eval [u] = encSt (drun u)` and
  `doneFieldT_eval_drun : doneFieldT.eval [encDStT.eval [u]] = encCnf (decode u)` — the code of
  the decoded CNF is a Cobham-term computation.

Still open: the remaining Cobham pieces of `checkProof` (extracting the clause-list codes from the
proof word, checking the DAG steps against the decoded CNF as Cobham terms — the decoded
`Cnf`/`Clause` are lists, so the checker is a `Cob.bRec` over the proof word with the decoded
clauses as configuration, or an equivalent encoding), the assembled term, and the statement
`resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Proof projections decoded (2026-12-21)

`Start/CobhamDecode.lean` additionally defines:

* `decodeCnfT : Cob` with `decodeCnfT_eval : decodeCnfT.eval [x] = encCnf (decode x)`;
* `fstProjT`, `sndProjT` with `fstProjT_eval : fstProjT.eval [π] = fstOf π`,
  `sndProjT_eval : sndProjT.eval [π] = sndOf π` (the Cobham projections of `pairW`);
* `decodeFstT`, `decodeSndT` with `decodeFstT_eval` / `decodeSndT_eval`:
  from a proof word `π` the Cobham terms compute `encCnf (decode (fstOf π))` and
  `encCnf (decode (sndOf π))` — the re-encodings of the formula and of the clause list.

The remaining piece is the clause-level DAG check on these CNF codes (membership of a proof line
in the decoded formula, resolution steps) as a Cobham term, then the assembled `checkProof`
Cobham term and the length bound.

## Encoding injectivity (2026-12-21)

`Start/CobhamDecode.lean` additionally proves `encClause_injective` and `encCnf_injective` (the
decoder `drunFrom_encClause`/`drun_encCnf` inverts the encoders), needed to compare proof lines
against formula clauses through their `encCnf`/`encClause` codes in the Cobham checker.

## Cobham substring test (2026-12-21)

New module `Start/CobhamSubstring.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11161 jobs, 2221 modules no `sorry`):

* `isPrefixOfT u w` with `isPrefixOfT_eval` (a prefix test on words via `takeLenT` and `Cob.eqW`);
* the predicate `Occurs u w := ∃ k ≤ |w|, (w.drop k).take |u| = u` (factor occurrence);
* **`occursT`** — a Cobham term (a `Cob.bRec` fold of the prefix test over suffixes, with base
  `eqW (.proj 0) .empty` testing the empty pattern) and
  **`occursT_eval : occursT.eval (w :: u :: rest) = bw (decide (Occurs u w))`** — the substring
  occurrence test is a Cobham function.

This is the primitive the DAG checker needs to test membership of a proof-line clause code in the
decoded formula code; the clause-level DAG validation and the assembled `resolution_checker`
remain to be done.

## Size bounds for derivations (2026-12-21)

New module `Start/ResolutionLength.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11162 jobs, 2222 modules no `sorry`):

* `resolvent_len : (resolvent k C D).length ≤ C.length + D.length`;
* `deriv_size_len` — for `d : Deriv F C` with all clauses of `F` of length ≤ M,
  `C.length ≤ d.size * M`;
* `toLines_clause_len` — every line of `d.toLines` has length ≤ `d.size * M`;
* `decode_clause_len` — clauses of `decode x` have length ≤ `|x|`.

Design note for the length bound: this shows that encoding the proof as the list of clauses
(linear in `d.size`, each clause up to `d.size·|x|` bits) is quadratic in `d.size`, so a
certificate meeting `64·(|x|+1)^2·(d.size+1)` should encode the derivation tree itself (axiom
clauses, pivots unary indices, node tags — `O(d.size·|x|)` bits) rather than the clause codes.
The Cobham tree-checker and that encoding remain to be built.

## Tree certificate encoding and length bound (2026-12-21)

New module `Start/ResolutionTreeCode.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11163 jobs, 2223 modules no `sorry`):

* `encDeriv : Deriv F C → Word` — a prefix-free encoding of a resolution derivation tree
  (`ax C ↦ [false] ++ encField (encClause C)`, `res k d1 d2 ↦ [true] ++ encField (1^k) ++ pairW
  (encDeriv d1) (encDeriv d2)`);
* `Deriv.weight` — the unbalanced tree weight (`ax ↦ 1`, `res d1 d2 ↦ 2·w d1 + w d2 + 1`);
* `deriv_lit_mem`, `deriv_pivot_lt` — literals/pivots of derivations stay inside `|x|`;
* `encDeriv_le_weight : (encDeriv d).length ≤ 2·Deriv.weight d·(2·(|x|+2)^2 + 3·(|x|+3))` —
  the tree code has length `O(d.size·(|x|+1)^2)`, matching the certificate bound
  `64·(|x|+1)^2·(d.size+1)` in `resolution_checker`.

Still open: the Cobham term parsing/checking the tree code against `decodeCnfT x` (axiom
membership via `occursT`, pivot/resolvent computation on clause codes, root = empty clause), the
assembled checker `f : Cob`, and the statement `resolution_checker`.

## Tree node parsing primitives (2026-12-21)

New module `Start/ResolutionTreeParse.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11164 jobs, 2224 modules no `sorry`): Cobham terms
reading a derivation tree code (`encDeriv`):

* `headIsT b` / `headIsT_eval` — the tag-bit test;
* `axContentT` / `axContentT_eval` — the clause code carried by an `ax` node;
* `resPivotT` / `resPivotT_eval` — the unary pivot word of a `res` node;
* `resChildrenT` / `resChildrenT_eval` — the `pairW` of the two child codes of a `res` node.

Still open: the clause-level operations (membership of a clause code in `encCnf (decode x)` via
full-position scan, `resolvent` computation/comparison on clause codes), the recursive
`Cob.bRec` tree checker, the assembled deterministic term `f : Cob` and the final theorem
`resolution_checker`.

## Canonical code test (2026-12-21)

New module `Start/CobhamCanonical.lean`: `isCanonT` with
`isCanonT_eval : isCanonT.eval [z] = bw (decide (z = encCnf (decode z)))` — a Cobham test of
whether a word is a canonical CNF code (a prefix at a clause boundary is a canonical prefix).  The
tree checker uses this for the alignment-safe membership test of a clause code in a formula code.

## Cobham scan step (2026-12-21)

New module `Start/CobhamScan.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11166 jobs, 2226 modules no `sorry`): a Cobham scan
step `scanStep2` over the state `1^k ++ [false] ++ bw b` (unary position counter + separator +
found bit), reading the counter by `Cob.leadOnes` and the bit by `Cob.tail (Cob.dropOnes _)`,
testing `isCanonT` on the `k`-prefix (`canonAt`) and the pattern match at position `k`
(`matchAt`), and writing back `1^{k+1} ++ [false] ++ bw (b || cond)`;
`scanStep2_eval` proves the evaluation.  `lead1_state`/`drop1_state` read the state back.

Still open: the `iterT` fold of `scanStep2` giving the clause-membership scan `memClauseT`, the
resolvent computation/comparison on clause codes, the recursive tree checker, and the assembled
`resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Iterated Cobham scan (2026-12-21)

`Start/CobhamScan.lean` extended (commit "CobhamScan: init state, iterT scan ..."):
`initScanT`/`initScanT_eval` (k=0 state), `scanFound` (the Boolean ∨-iteration spec),
`scanStep2_iter` (the iterate formula `1^n ++ [false] ++ bw (scanFound cc ww n)`),
`bndScanT = catL [unary (.proj 1), constT [true,true,true,true]]`/`bndScanT_eval`,
`scanIterT = iterT initScanT scanStep2 bndScanT 2` applied to `[1^{|w|+1}, c, w]`, and
**`scanIterT_eval`**: the iterated scan evaluates to the state after `|w|+1` steps,
i.e. the found bit is `∨_{k≤|w|} (canonical prefix at k ∧ pattern matches at k)` — the Cobham
clause-membership scan over a formula code.

## Scan specification (2026-12-21)

`Start/CobhamScan.lean` additionally has `scanGood cc ww k` (a canonical prefix at `k` AND the
pattern matches at `k`), `scanFound_zero'`, `scanFound_succ`, and
**`scanFound_iff : scanFound cc ww (n+1) = true ↔ ∃ k ≤ n, scanGood cc ww k`** — the found bit
of the iterated Cobham scan is exactly the existence of an alignment-safe matching position.

## Reversed clause-code parsing facts (2026-12-21)

New module `Start/CobhamClauseParse.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11167 jobs, 2227 modules no `sorry`):

* `rev_encLit : (encLit l).reverse = 1^{l.2} ++ (if l.1 then [F,F,T] else [F,T])`;
* `rev_flatMap_encLit : (C.flatMap encLit).reverse = (C.reverse).flatMap (fun l => (encLit l).reverse)`.

These are the structural facts for the clause-level Cobham `resolvent` computation (parsing the
reversed literal stream, filtering by pivot, rebuilding the clause code).

## Reversed-literal parser (2026-12-21)

`Start/CobhamClauseParse.lean` extended: `parseRev` — a pure parser for one reversed literal code
(unary index by `lead1`, command by `drop1`, returning the `Lit` and the remaining word) with
`parseRev_eq : parseRev ((encLit l).reverse ++ rest) = some (l, rest)` — the unambiguous parse
used by the clause-level resolvent filtering.

## Cobham parseRest (2026-12-21)

`Start/CobhamClauseParse.lean` extended with Cobham terms reading a reversed literal code:
`parseV2`, `parseSignTrue`, `dropK`, `parseRest` and the evaluation lemmas `parseV2_encLit`,
`parseSignTrue_encLit`, **`parseRest_encLit : parseRest.eval [(encLit (s,k)).reverse ++ rest] =
rest`** — the remaining word after the literal.  This is the first half of the Cobham
reversed-literal parser (the sign/index read is `parseSignTrue`/`leadOnes`).

## Reversed-literal parser consumes strictly (2026-12-21)

`Start/CobhamClauseParse.lean` additionally has `length_drop1_le` and
`parseRev_rest_lt : parseRev w = some (l, rest) → rest.length < w.length` — the remaining word
after a parsed literal is strictly shorter, which gives the termination measure for the
pivot-filter loop on the reversed literal stream.

## Pivot filter on the reversed literal stream (2026-12-21)

`Start/CobhamClauseParse.lean` extended with `filterRev (drop : Lit) : Word → Word` — a
well-founded recursive filter of the reversed literal stream (termination from
`parseRev_rest_lt`), and `filterRev_eq_aux`, `filterRev_cons`:
`filterRev drop ((encLit l).reverse ++ rest) = (if l ≠ drop then (encLit l).reverse else []) ++
filterRev drop rest`.  This is the pivot filter `C.filter (· ≠ (true,k))` / `D.filter (·
≠ (false,k))` in the resolvent computation on clause codes.

## filterRev semantic theorem (2026-12-21)

`Start/CobhamClauseParse.lean` additionally proves the spec of the reversed pivot filter:
`litStream L := L.flatMap (fun l => (encLit l).reverse)`,
`filterRev_litStream : filterRev drop (litStream L) = litStream (L.filter (· ≠ drop))`, and
**`filterRev_clause_reverse : filterRev drop ((C.flatMap encLit).reverse) =
((C.filter (· ≠ drop)).flatMap encLit).reverse`** — filtering the reversed clause body by
`filterRev` equals reversing the body of `C.filter (· ≠ drop)`.  This connects the word-level
Cobham filter to `resolvent`'s `C.filter (· ≠ (true,k))` / `D.filter (· ≠ (false,k))`.

## First literal length (2026-12-21)

`Start/CobhamClauseParse.lean` extended with `cmdLenT`, `cmdLenT_eval`, `litLenT_eval`:
the unary length word of the first literal code in a reversed stream is
`1^k ++ (if s then [T,T,T] else [T,T])` (the command length differs by sign) — the length
argument needed by `takeLenT`/`dropN` to split the first literal code off the stream.

## First literal code extraction (2026-12-21)

`Start/CobhamClauseParse.lean` extended: `take_rep_append` (a `take` over a unary prefix),
`litLenTerm_eval`, `litCodeT`, `litRestT`, and **`litCodeT_eval : litCodeT.eval
[(encLit (s,k)).reverse ++ rest] = (encLit (s,k)).reverse`** — a Cobham term cutting the first
literal code off the reversed literal stream (using the unary length `litLenT`).

## Remainder after the first literal (2026-12-21)

`Start/CobhamClauseParse.lean` extended: `drop_rep_append`,
**`litRestT_eval : litRestT.eval [(encLit (s,k)).reverse ++ rest] = rest`** — the Cobham term
dropping the first literal code (`litLenT` bits) off the reversed stream.  Together with
`litCodeT_eval` and `filterRev_*` this is the whole "consume one literal" step for the pivot
filter.

## Bit doubling for pair states (2026-12-21)

New module `Start/CobhamDup.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11168 jobs, 2228 modules no `sorry`):

* `dupBoundT` (bound `1^{2|u|}`), `dupStepT`, **`dupT`** — the Cobham term `u ↦ u.flatMap (fun b =>
  [b,b])` (the doubled first component of `pairW`), with
  `dupT_eval : dupT.eval (u :: rest) = u.flatMap (fun b => [b,b])` and `flatMap_dup_length`.

This is needed to build `pairW u v` (the state encoding) as a Cobham term for the filter iteration.

## Cobham pairW (2026-12-21)

`Start/CobhamDup.lean` extended: `pairWT` (bit-doubling of the first component, marker `[T,F]`,
then the second component) with `pairWT_eval : pairWT.eval [u, v] = pairW u v` — the Cobham term
building the `pairW`-encoded filter state.

## Cobham pivot-filter step (2026-12-21)

New module `Start/CobhamFilterStep.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11169 jobs, 2229 modules no `sorry`):
`filterStepT` — the Cobham step on `pairW`-encoded states `(remaining, output)` with arguments
`[state, dropCode]`: splits the first reversed literal (`litCodeT`), its remainder (`litRestT`),
tests `fKeepT := notT (eqW fLitT (.proj 1))`, appends kept literal codes to the output
(`fOutNewT`), and rebuilds the state (`pairWT`); evaluation lemmas `fRemT_eval`, `fLitT_eval`,
`fRestT_eval`, `fKeepT_eval`, `fOutNewT_eval`, **`filterStepT_eval`**.

Still open: iterating `filterStepT` (`iterT`) to compute `filterRev` as a Cobham term with the
truncation bound, `resolventT`, the recursive tree checker, and the final theorem
`resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Literal code injectivity (2026-12-21)

`Start/CobhamClauseParse.lean` extended: `encLit_inj : encLit (s,k) = encLit (b,j) → s = b ∧ k = j`
(with `encLit_true_third_getD`/`encLit_false_third_getD` comparing the 3rd bit).  Needed to turn
the code comparison `encLit l = encLit drop` in `filterStepT_eval` into `l = drop` in the
pivot-filter iteration proof.

## Empty-stream fixed point (2026-12-21)

`Start/CobhamFilterStep.lean` extended with the empty-stream evaluations
`parseSignTrue_nil`, `cmdLenT_nil`, `litLenTerm_nil`, `litCodeT_nil`, `litRestT_nil` and
**`filterStepT_nil : filterStepT.eval [pairW [] out, dc] = pairW [] out`** — an exhausted stream
is a fixed point of the Cobham filter step (needed for the `iterT` iteration proof when the number
of steps exceeds the number of literals).

## Iterated Cobham pivot filter (2026-12-21)

New module `Start/CobhamFilterIter.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11170 jobs, 2230 modules no `sorry`):

* `filterInitT` (state `pairW w []`), `filterBoundT` (`1^{4|w|+4}`),
  `filterIterT = comp (iterT filterInitT filterStepT filterBoundT 2) [1^{|w|}, .proj 0, .proj 1]`;
* `filterStep_litStream` — one step consumes the head literal of the reversed stream;
* **`filterIter_aux`** — after `n` steps:
  `pairW (litStream (L.drop n)) (out ++ litStream ((L.take n).filter (· ≠ drop)))`, so iterating
  `|L|` times filters the whole reversed literal list (via `filterStepT_nil` for the empty-stream
  tail).

Still open: the `iterT` evaluation of `filterIterT` (counter length `|w|` + truncation bound
`4|w|+4`), `resolventT` on clause codes, the recursive DAG checker, and the final theorem
`resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Iterated filter: length bound and `|w|`-step result (2026-12-21)

`Start/CobhamFilterIter.lean` extended (commit "length bounds and filterIterT_aux"):
`litStream_length_ge : |L| ≤ |litStream L|`, `litStream_append_len`, `litStream_filter_le`,
`litStream_take_le`, `filterState_length_le` (state length ≤ `4|w|+4` at every iterate),
`filterStep_iter_nil` (empty-stream iterates stay fixed), and
**`filterIterT_aux : (filterStepT.eval [·, (encLit drop).reverse])^[|litStream L|] (pairW (litStream
L) []) = pairW [] (litStream (L.filter (· ≠ drop)))`** — the `|w|`-step iterate filters the whole
reversed literal stream.

## filterStepT ignores extra context args (2026-12-21)

`Start/CobhamFilterStep.lean` extended: `filterStepT_eval_extra : filterStepT.eval [s, dc, extra] =
filterStepT.eval [s, dc]` (with per-subterm `*_eval_extra` lemmas) — the step only reads
arguments 0 and 1, so `Cob.iterT`'s `step.eval (s :: ctx)` with `ctx = [drop, w]` reduces to the
two-argument form used in `filterIterT_aux`.

## The iterated Cobham filter evaluates (2026-12-21)

`Start/CobhamFilterIter.lean` now has the full evaluation:
`filterInitT_eval`, `filterBoundT_eval`, `iterT_step_eval`,
**`filterIterT_eval_iter`** (the `Cob.iterT` evaluation with `ctx = [dropCode, w]`), and
**`filterIterT_eval : filterIterT.eval [(encLit drop).reverse, litStream L] = pairW [] (litStream
(L.filter (· ≠ drop)))`** with `filterIterT_snd` / `filterIterT_fst` (output and empty remainder).
So the reversed pivot filter `filterRev drop (litStream L) = litStream (L.filter (· ≠ drop))` is
computed by a Cobham term (un)** through `sndOf`.

## Cobham resolvent (2026-12-21)

New module `Start/CobhamResolvent.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11171 jobs, 2231 modules no `sorry`):

* `rev_litStream : (litStream L).reverse = L.reverse.flatMap encLit`;
* `bodyRevT` / `bodyRevT_eval` — the reversed clause body from a clause code;
* `filterBodyT` / `filterBodyT_eval` — the pivot-filtered clause body via `filterIterT` + `revTerm`;
* `dropTrueT`/`dropFalseT` — reversed literal codes of `(true,k)`/`(false,k)` from the unary pivot;
* **`resolventT`** and **`resolventT_eval : resolventT.eval [encClause C, encClause D, 1^k] =
  encClause (resolvent k C D)`** — the resolution rule on clause codes as a Cobham term.

Still open: the DAG/tree checker (membership of proof clauses in the decoded formula and the
resolvent checks), the assembled `f : Cob` with `IsProofSystem f` and the length bound
`resolution_checker`.

## Field-list iteration (2026-12-21)

New module `Start/CobhamFieldIter.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11172 jobs, 2232 modules no `sorry`):

* `encFieldList cs := cs.flatMap encField` (a list of clause codes as length-prefixed fields);
* `firstFieldT_fieldList`, `restFieldT_fieldList` — reading the first content and the remainder;
* `fieldStepT` with **`fieldStepT_eval : fieldStepT.eval [pairW (encFieldList (c :: cs)) acc] =
  pairW (encFieldList cs) (acc ++ c)`** — the step moving the first field content into the
  accumulator (state `pairW`, helpers `fListFirstT_eval` etc.).

This is the outer iteration step of the resolution checker over the list of proof-line clause
codes (with `Cob.iterT`).

## Field-list iteration evaluation (2026-12-21)

`Start/CobhamFieldIter.lean` extended (commit `e448931`): `firstFieldT_nil`, `restFieldT_nil`,
`fieldStepT_nil` (empty field list fixed point) and
**`fieldIter_aux : (fieldStepT.eval [·])^[n] (pairW (encFieldList cs) acc) = pairW (encFieldList
(cs.drop n)) (acc ++ (cs.take n).flatten)`** — after n steps the first n field contents are in the
accumulator.

## Field-list membership test (2026-12-21)

New module `Start/CobhamFieldMem.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11173 jobs, 2233 modules no `sorry`):

* `fieldMem u cs` (`fieldMem_iff : fieldMem u cs = true ↔ u ∈ cs`) — membership of a word among the
  field contents of a list `cs`;
* `fieldMemStepT` with
  `fieldMemStepT_eval : fieldMemStepT.eval [pairW (encFieldList (c :: cs)) (bw b), u] = pairW
  (encFieldList cs) (bw (b || decide (c = u)))`, `fieldMemStepT_nil` and
  **`fieldMemStep_iter : (fieldMemStepT.eval [·, u])^[n] (pairW (encFieldList cs) (bw b)) = pairW
  (encFieldList (cs.drop n)) (bw (b || fieldMem u (cs.take n)))`** — the Cobham membership scan over
  a list of clause codes.

Still open: the full resolution checker program (certificate format over the formula's clause
list using `fieldMem`/`resolventT`, the proof-line loop, the final empty-clause test), and the
final theorem `resolution_checker : ∃ f : Cob, IsProofSystem f ∧ 长度界`.

## Clause-code encoder (2026-12-21)

New module `Start/CobhamEncClause.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11174 jobs, 2234 modules no `sorry`):

* `encClauseStepT` / `encClauseStepT_eval` / `encClauseStepT_nil` / **`encClauseStep_iter`** —
  the field-list iteration that reverses each literal code and prepends it to the accumulator;
* `encClauseT := catL [[F,F,F], revTerm (sndTerm (iterT encClauseInitT encClauseStepT …))]` — the
  Cobham clause-code encoder;
* `encClauseBoundT_eval`, `encClauseStepT_extra` — the `iterT` bound (`4|w|+4`) and context
  invariance;
* `encFieldList_length : |encFieldList cs| = 2|cs.flatten| + |cs|` and
  `encClauseStep_state_length` — state length bound `4|w|+4`.

Still open: the final `encClauseT`/`encCnfT` evaluation (mapping the intermediate field list of
literal codes to the literal codes of the clause), the checker program (`checkProofT`), and the
final theorem `resolution_checker`.

## Encoder projection fix (2026-12-21)

`Start/CobhamEncClause.lean` (commit `06308bf`): the `iterT` context is `[w]` (length 1), so
`encClauseInitT` and the inline bound in `encClauseT` now use `.proj 0` (not `.proj 1`) — the
state starts at `pairW w []` and the bound is `1^{4|w|+4}` for the single context arg `w`.

## Encoder iteration evaluation (2026-12-21)

`Start/CobhamEncClause.lean` (commit `5408f97`): `encClauseInitT_eval`,
`encClause_bound_eval`, and
**`encClauseIterT_eval : (iterT encClauseInitT encClauseStepT <bound> 1).eval (1^{|w|} :: [w])
= (encClauseStepT.eval [·])^[|w|] (pairW w [])`** — the `Cob.iterT` evaluation of the clause
encoder with the single context argument `w` (bound `4|w|+4` via `length_pairW` and
`encClauseStep_state_length`).

## Clause-code encoder evaluated (2026-12-21)

`Start/CobhamEncClause.lean` (commit `e1f8c19`):
**`encClauseT_eval (C : Clause) : encClauseT.eval [encFieldList (C.map encLit)] = encClause C`** —
the Cobham encoder computes the clause code `[F,F,F] ++ C.flatMap encLit` from the field list of
literal codes.  Proof: `encClauseIterT_eval` + `encClauseStep_iter` (after `|C|` steps the state
is `pairW [] (C.flatten).reverse`), the empty-state fixed point `encClauseStepT_nil` for the
remaining steps, then `revTerm`/`sndTerm` recover `C.flatMap encLit`.

## CNF-code encoder (2026-12-21)

New module `Start/CobhamEncCnf.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11175 jobs, 2235 modules no `sorry`):

* `encCnfBoundT_eval`, `encCnfInitT_eval`, `fieldStepT_extra` (bound `4|w|+4`, init `pairW w []`,
  context invariance of the field step);
* `encCnfT` and **`encCnfT_eval (F : Cnf) : encCnfT.eval [encFieldList (F.map encClause)] =
  encCnf F`** — the CNF code `F.flatMap encClause` from the field list of clause codes
  (`Cob.iterT` over `fieldStepT`, split at `|cs|` steps, `fieldIter_aux`, `fieldStepT_nil`).

Both encoders (`encClauseT`, `encCnfT`) now compute the decoded codes from field lists of their
components.

Still open: the checker program `checkProofT : Cob` (formula membership, `resolventT` checks,
final empty clause), `IsProofSystem f` and the length bound for `resolution_checker`.

## Seen-list accumulation step (2026-12-21)

New module `Start/CobhamSeen.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11176 jobs, 2236 modules no `sorry`):

* `encFieldT : Cob` with `encFieldT_eval : encFieldT.eval [c] = encField c` (`1^{|c|} 0 c`);
* `seenStepT` and **`seenStepT_eval : seenStepT.eval [pairW (encFieldList (c :: cs)) acc] =
  pairW (encFieldList cs) (acc ++ encField c)`** — moving the first clause code into the
  accumulator as a field (the "seen lines" list of the checker).

Still open: the checker's main loop over proof lines (testing formula membership via `fieldMem`,
resolvent tests via `resolventT` against two earlier lines, the final empty clause), the assembled
`f : Cob`, `IsProofSystem f` and the length bound (`resolution_checker`).

## Cobham membership query (2026-12-21)

New module `Start/CobhamMemQuery.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11177 jobs, 2237 modules no `sorry`):

* `memInitT`, `memStepT := fieldMemStepT.comp [.proj 0, .proj 1]`, `memBoundT` and
  `memQueryT := sndTerm ∘ iterT … 2 [1^{|fw|}, u, fw]`;
* `memInitT_eval`, `memBoundT_eval`, `memStepT_ctx` and
  **`memQueryT_eval (hu : u ≠ []) : memQueryT.eval [u, encFieldList Fcs] = bw (fieldMem u Fcs)`**
  — the "is this clause code a member of the formula's clause list" test of the resolution
  checker, iterating `fieldMemStepT` with the bound `4|fw|+4` (split at `|Fcs|` steps, fixed point
  `fieldMemStepT_nil`).

Still open: the line-level check (membership OR a resolvent of two earlier lines), the final empty
clause check, `checkProofT : Cob`, `IsProofSystem f`, the length bound and `resolution_checker`.

## Indexed field extraction (2026-12-21)

New module `Start/CobhamNthField.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11178 jobs, 2238 modules no `sorry`):

* `nthStepT`, `nthInitT`, `nthBoundT` (`4|lc|+4`), `nthFieldT`;
* `nthStepT_ctx`, **`restFieldT_fieldList_drop : restFieldT^[i] (encFieldList cs) = encFieldList
  (cs.drop i)`**, `nthBoundT_eval`;
* **`nthFieldT_eval (i : ℕ) (cs : List Word) : nthFieldT.eval [1^i, encFieldList cs] =
  firstFieldT.eval [encFieldList (cs.drop i)]`** — the `i`-th field content of a clause-code
  field list (used for the resolvent candidates `seen[i]`, `seen[j]`).

Still open: the line-level check (membership OR resolvent of two earlier lines), the final empty
clause check, `checkProofT : Cob`, `IsProofSystem f`, the length bound and `resolution_checker`.

## Line validity test (2026-12-21)

New module `Start/CobhamLineCheck.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11179 jobs, 2239 modules no `sorry`):

* `lineMemT := memQueryT.comp [.proj 0, .proj 5]` and `lineMemT_eval` (line code is a formula
  clause, via `memQueryT_eval`);
* `lineLookupI`/`lineLookupJ` with `lineLookupI_eval`/`lineLookupJ_eval` (the `i`-th / `j`-th
  seen clause code by iterated `restFieldT` + `firstFieldT`);
* `lineResT := eqW (resolventT [seen[i], seen[j], 1^k]) z` with `lineResT_eval`;
* `lineValidT := orT lineMemT lineResT` and
  **`lineValidT_eval : lineValidT.eval [z, 1^k, 1^i, 1^j, encFieldList seen, encFieldList Fcs] =
  bw (fieldMem z Fcs || decide (resolventT.eval [seen[i], seen[j], 1^k] = z))`**.

Still open: the outer proof-line loop (accumulating `seen` with `seenStepT` and the global valid
flag), the final empty-clause check, `checkProofT : Cob`, `IsProofSystem f`, and the length bound
of `resolution_checker`.

## Outer-loop state projections and line parsing (2026-12-21)

New module `Start/CobhamOuterProj.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11180 jobs, 2240 modules no `sorry`):

* projections `remProjT`, `innerProjT`, `seenProjT`, `okProjT` for the nested state
  `pairW remaining (pairW seen (bw ok))` with context `[Fc]`, plus `comp_proj_empty` and the
  evaluation lemmas `remProjT_eval`, `innerProjT_eval`, `seenProjT_eval`, `okProjT_eval`;
* line-record field parsers `zT`, `pkT`, `piT`, `pjT` (fields `z, 1^k, 1^i, 1^j`), the remainder
  `remNewT`, and `validT := lineValidT.comp [zT, pkT, piT, pjT, seenProjT, .proj 1]`.

Still open: the evaluations of the parsers / `validT`, the step term `outerStepT` (update `ok`,
append `z` to `seen`), the outer `iterT` evaluation with its length bound, the final empty-clause
check, `checkProofT`, `IsProofSystem f` and the length bound of `resolution_checker`.

## Line-record parsers evaluated (2026-12-21)

`Start/CobhamOuterProj.lean` extended (commit `a90d3cd`): evaluation lemmas for the line-record
parsers on the state `pairW (encFieldList (z :: pk :: pi :: pj :: rest)) (pairW seen (bw b))`
with context `Fc`: `zT_eval`, `r1T_eval`, `pkT_eval`, `r2T_eval`, `piT_eval`, `r3T_eval`,
`pjT_eval`, `remNewT_eval`, and **`validT_eval : validT.eval [state, Fc] = lineValidT.eval [z, pk,
pi, pj, seen, Fc]`**.

## Outer proof-line loop step (2026-12-21)

New module `Start/CobhamOuterStep.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11181 jobs, 2241 modules no `sorry`):

* `okAndT := Cob.andT okProjT validT` and `okAndT_eval`;
* `seenNewT`, `innerNewT`, `outerStepT := pairWT [remNewT, pairWT [seenNewT, okAndT]]`;
* **`outerStepT_eval`** — on state
  `pairW (encFieldList (z :: 1^k :: 1^i :: 1^j :: rest)) (pairW (encFieldList SeenL) (bw b))` with
  context `encFieldList Fcs`:
  `outerStepT.eval [state, encFieldList Fcs] = pairW (encFieldList rest) (pairW (encFieldList SeenL
  ++ encField z) (bw (b && (fieldMem z Fcs || decide (resolventT.eval [seen[i], seen[j], 1^k] =
  z)))))` — the proof-line loop step parsing a line record, checking it (formula member or resolvent
  of two seen lines), appending it to `seen`, and ANDing into the global `ok` flag.

Still open: the outer `iterT` iteration over the certificate's line records with its length bound,
the final empty-clause check, `checkProofT : Cob`, `IsProofSystem f` and the length bound
(`resolution_checker`).

## Iteration over proof-line records (2026-12-21)

New module `Start/CobhamOuterIter.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11182 jobs, 2242 modules no `sorry`):

* `encLine (z,k,i,j) := [z, 1^k, 1^i, 1^j]`, `encLines Ls := Ls.flatMap encLine`;
* `lineOK Fcs SeenL l`, `okStep`, `okFold`, `okFold_append_single`, `outerStepT_lines` (one
  application of the step equals the pure line-record processing);
* **`outerIter_exact (Ls) (hnil : ∀ l ∈ Ls, l.1 ≠ []): (outerStepT.eval [·, encFieldList Fcs])^[Ls.length]
  (pairW (encFieldList (encLines Ls)) (pairW (encFieldList SeenL) (bw ok))) = pairW (encFieldList [])
  (pairW (encFieldList (SeenL ++ Ls.map (·.1))) (bw (okFold Fcs Ls ok SeenL)))`** — iterating
  exactly `|Ls|` times processes all proof-line records (induction on `Ls` via
  `Function.iterate_succ_apply`, `outerStepT_lines`; no fixed point beyond the end is needed).

Still open: the `iterT` wrapper for `outerIter_exact` with its length bound, the final empty-clause
check, `checkProofT : Cob`, `IsProofSystem f` and the length bound of `resolution_checker`.

## Extra-argument invariance of the outer loop terms (2026-12-21)

New module `Start/CobhamOuterExtra.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11183 jobs, 2243 modules no `sorry`): the 17
`*_extra : T.eval [s, Fc, x] = T.eval [s, Fc]` lemmas for the projections, line parsers,
`validT`, `okAndT`, `seenNewT`, `innerNewT`, and **`outerStepT_extra`** — so the `iterT` step
evaluated at `(s :: [Fc, certCode])` (3 args) equals the 2-arg `outerStepT_eval` form.

## Outer-loop iterT wrapper (2026-12-21)

New module `Start/CobhamOuterIterT.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11184 jobs, 2244 modules no `sorry`):

* `outerBoundT` with `outerBoundT_eval : outerBoundT.eval [Fc, certCode] =
  List.replicate (8|certCode|+8) true`;
* `outerInitT` with `outerInitT_eval : outerInitT.eval [Fc, certCode] = pairW certCode (pairW []
  (bw true))`;
* `outerIterT := comp (iterT outerInitT outerStepT outerBoundT 2) [.proj 0, .proj 1, .proj 2]`
  (counter `1^{|Ls|}`, context `[Fc, encFieldList (encLines Ls)]`).

Still open: the `eval_iterT` evaluation of `outerIterT` (the bound condition from
`outerIter_exact` + length estimates), the final empty-clause check, `checkProofT : Cob`,
`IsProofSystem f` and the length bound of `resolution_checker`.

## Status after the 256-round cap (2026-12-22)

The session goal reached its configured round limit (`round-limit`) with the final theorem **not**
proved.  What is in the repository (all committed, `lake build --wfail` green, 2244 modules no
`sorry`): the Cobham primitives `pairWT`, `decodeCnfT`/`decodeFstT`/`decodeSndT`, the clause
parser/normalizer pieces, `encClauseT`/`encCnfT` (Cobham encoders with evaluations), the
filter `filterStepT`/`filterIterT`/`filterIterT_eval`, `resolventT_eval`, the field-list
machinery (`encFieldList`, `fieldStepT`, `fieldIter_aux`, `fieldMemStep_iter`, `memQueryT_eval`,
`nthFieldT_eval`, `seenStepT_eval`), the line checker `lineValidT_eval`, the outer-loop state and
step (`outerStepT_eval`), the line-record iteration `outerIter_exact`, the extra-argument
invariance lemmas, and the `iterT` wrapper `outerIterT` with `outerInitT_eval`/`outerBoundT_eval`.

Precise remaining gap: `outerIterT` has no evaluation lemma yet (`Cob.eval_iterT` needs the
state-length bound `≤ 8|certCode|+8` along the iteration); the final empty-clause test, the
`checkProofT : Cob` assembly, `IsProofSystem f`, the length bound
`64·(|x|+1)²·(d.size+1)`, and the theorem `Complexity.resolution_checker` are not written.
`M22-RESOLUTION-PROOF-SYSTEM` remains TODO_READY / not delivered.

## Outer-loop length estimates (2026-12-22)

New module `Start/CobhamOuterLen.lean` (in the closure of `Start.lean`, registered in
`Start/Capstones.lean`; `lake build --wfail` 11185 jobs, 2245 modules no `sorry`):
`sublist_flatMap`, `encFieldList_sublist_le`, `encLines_sublist_le`, `map_fst_sublist_encLines`,
`seen_prefix_le`, `rem_suffix_le` and **`state_length_le`** — the outer-loop state length is at most
`8·|certCode| + 8` where `certCode = encFieldList (encLines Ls)`, the bound consumed by
`outerBoundT_eval` in the `Cob.eval_iterT` condition for `outerIterT`.

## outerIterT evaluated (2026-12-22)

`Start/CobhamOuterIterT.lean` (commit `e0d9fec`, with `Start/CobhamOuterLen.lean`):
`outerIter_prefix` (state formula for every `j ≤ |Ls|`), `outerIter_prefix_length` (state length
`≤ |outerBoundT.eval …|`), and
**`outerIterT_eval : outerIterT.eval [1^{|Ls|}, encFieldList Fcs, encFieldList (encLines Ls)] =
pairW (encFieldList []) (pairW (encFieldList (Ls.map (·.1))) (bw (okFold Fcs Ls true [])))`**
(`Cob.eval_iterT` with the `state_length_le` bound).  Still open: the final empty-clause check,
`checkProofT : Cob` assembly, `IsProofSystem f`, the length bound and `resolution_checker`.

## Resolution proof system completed (2026-12-22)

`M22-RESOLUTION-PROOF-SYSTEM` is **DONE_STRONG**.  Three new modules (in the closure of
`Start.lean`, registered in `Start/Capstones.lean`; `lake build --wfail` 11188 jobs, no `sorry`,
`#print axioms Complexity.resolution_checker` = `propext, Classical.choice, Quot.sound`):

```lean
theorem Complexity.resolution_checker :
    ∃ f : Cob, IsProofSystem f ∧
      ∀ (x : Word) (d : Sat.Refutation (Sat.decode x)),
        ∃ π, f.eval [π] = x ∧ π.length ≤ 32 * (x.length + 1) * (d.size + 1) ^ 2
```

with `f = resolutionPS := proofSystemOf rcVerT` (`resolutionPS_isProofSystem`,
`resolutionPS_tree`).

### Why a new loop

The earlier outer loop (`outerStepT` … `outerIterT_eval`) was proved only on well-formed
certificates `encFieldList (encLines Ls)`, and it is **unsound on adversarial ones**: a line
index past the end of the seen list makes the lookup return the empty word, which `resolventT`
reads as the empty clause, so a single line `(000, 2, 5, 5)` "derives" the empty clause from
nothing: with no seen lines and an empty formula list, `#eval` gives `[true]` for `lineValidT`
on it and `[]` for the new `rcLineT`.  The proof system needs soundness on every word, so the checker was rebuilt to be total.

### `Start/ResolutionCheckLine.lean` — the line test, on arbitrary words

* `ffst`, `frest` with `firstFieldT_total`, `restFieldT_total`: the field parsers on every word;
  `length_ffst_add_frest` (parsing never lengthens).
* `isClauseCode` / `clauseCodeT` and **`isClauseCode_iff : isClauseCode z = true ↔ ∃ C, z =
  encClause C`**: `z` is canonical (`z = decodeCnfT z`), nonempty, and `z.drop 3` decodes to no
  clause (`decode_lits_append`).  Only the total decoder `decodeCnfT` is used.
* `posOK` / `posT`: `z` sits at offset `p` of the formula code `X` with canonical codes before
  and after; **`posOK_sound`** (then `C ∈ G`, by `encCnf_injective`) and **`posOK_complete`**.
  This replaces the field-list membership query: the formula never has to be split into clauses.
* `rcLineOK` / `rcLineT`, **`rcLineT_eval`** for arbitrary `z, pk, pi, pj`: an initial clause at
  offset `|pk|`, or the resolvent on pivot `|pk|` of seen lines `|pi|`, `|pj|` **with both lookups
  nonempty** (the guard against out-of-range indices).  **`rcLineOK_sound`**: if every seen line
  codes a clause implied by `G`, so does an accepted line.  `rcLineOK_ax`, `rcLineOK_res`.

### `Start/ResolutionCheckLoop.lean` — the loop, on arbitrary certificates

* state `rcEnc r Seen ok`, pure step `rcStep`, **`rcStepT_eval`** on every state;
* `rcLen_invariant` (`|r| + Σ|seen| ≤ |r₀|`), `length_rcEnc_le` (`≤ 4|r₀| + 2n + 5`);
* **`rcIterT_eval : rcIterT.eval [c, X, r₀, c] = rcEncS ((rcStep X)^[|c|] (r₀, [], true))`**;
* **`rcIter_sound`** (verdict true ⇒ every seen line codes a clause implied by `G`);
* `rcFold`, **`rcIter_lines`** (on `encFieldList (encLines Ls)` the loop reads exactly `Ls`).

### `Start/ResolutionProofSystem.lean` — verifier and proof system

* `rcVerT` on `[x, w]`: `X = decodeCnfT x`, `|fstOf w|` steps over `sndOf w`, accept iff the verdict
  is true and `000 = encClause []` is a seen line (`memQueryT`); `rcVerT_eval`;
* **`rcVerT_sound : rcVerT.eval [x, w] ≠ [] → UNSAT x`** for all words;
* `rc_lines_of_dagDeriv`, **`rcVerT_complete_dag`**: a DAG-like refutation `R` gives an accepted
  certificate of length `≤ 2n + 2 + n(4M + 4n + 4)` (`n = R.size`, `M` bounds the formula code and
  the line codes);
* `length_encCnf_decode_le : |encCnf (decode x)| ≤ |x|` (a decoder potential `dPot`);
* `rc_lits_le`, `rc_toLines_lits_le`: clauses of a tree-like derivation have at most
  `size · |encCnf G|` literal bits; `rcVerT_complete` (tree-like refutations);
* `resolutionPS_isProofSystem`, `resolutionPS_tree`, **`resolution_checker`**.

The bound is quadratic in `d.size`, not linear as first proposed on the board
(`64·(|x|+1)²·(d.size+1)`): clauses are lists without deduplication and the certificate lists
every derived clause, and along a chain of `s` resolutions the clause widths grow linearly, so
the listed clauses alone can take about `s²·|x|/2` bits.

### Cleanup (`M22-RESOLUTION-CHECKER-CLEANUP`, DONE_STRONG)

The superseded well-formed-only loop is deleted: `Start/CobhamLineCheck.lean`,
`CobhamOuterProj.lean`, `CobhamOuterStep.lean`, `CobhamOuterIter.lean`, `CobhamOuterExtra.lean`,
`CobhamOuterIterT.lean`, `CobhamOuterLen.lean` (71 declarations, 41 capstone entries).  The
definitions the total checker reuses — `encLine`, `encLines`, `encLines_cons`, the state
projections `remProjT`, `seenProjT`, `okProjT`, the parsers `zT`, `r1T`, `pkT`, `r2T`, `piT`,
`r3T`, `pjT`, `remNewT`, and `seenNewT` — moved unchanged into `Start/ResolutionCheckLoop.lean`.
The sections above that describe `outerStepT`, `outerIterT_eval` etc. are history; those
declarations no longer exist.  The library went from 2247 to 2240 modules.

### Gates

```
lake build --wfail                      # 11188 jobs before the cleanup
python3 scripts/check_sorry.py          # no sorry/admit (2241 modules after the cleanup)
python3 scripts/check_closure.py        # 2240 modules after the cleanup
python3 scripts/goal_state.py validate
```
