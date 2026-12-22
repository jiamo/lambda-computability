/-
**The Cobham `resolvent` computation on clause codes.**

`encClause C = [F,F,F] ++ C.flatMap encLit`.  For a pivot variable `k` (given as the unary word
`1^k`), the resolvent clause code is `[F,F,F] ++ (C.filter (· ≠ (true,k))).flatMap encLit ++
(D.filter (· ≠ (false,k))).flatMap encLit`.  The module builds:

* `rev_litStream : (litStream L).reverse = L.reverse.flatMap encLit`;
* `bodyRevT` — the reversed clause body of a clause code (`drop 3` then reverse);
* `filterBodyT` and `filterBodyT_eval` — the filtered clause body via `filterIterT` (pivot filter
  on the reversed literal stream) and `revTerm`;
* `dropTrueT`, `dropFalseT` — the reversed literal codes of `(true,k)` and `(false,k)` from the
  unary pivot;
* **`resolventT`** and **`resolventT_eval : resolventT.eval [encClause C, encClause D, 1^k] =
  encClause (resolvent k C D)`**.
-/

import Start.CobhamFilterIter
import Start.ResolutionDagCheck
namespace Complexity
open Complexity
open Complexity.Sat

-- A helper: revTerm applied to litStream L gives rev(litStream L) = (L.reverse).flatMap encLit
theorem rev_litStream (L : List Lit) : (litStream L).reverse = L.reverse.flatMap encLit := by
  -- litStream L = L.flatMap (fun l => (encLit l).reverse)
  -- reverse = L.reverse.flatMap (fun l => (((encLit l).reverse).reverse)) = L.reverse.flatMap encLit
  unfold litStream
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.flatMap_cons, List.reverse_append, List.reverse_cons, List.flatMap_cons,
      List.reverse_reverse]
    rw [ih, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    simp

-- So: if we feed filterIterT with (encLit drop).reverse and litStream (C.reverse), snd = litStream ((C.reverse).filter p)
-- then revTerm (snd) = ((C.reverse).filter p).reverse.flatMap encLit = (C.filter p).flatMap encLit (by filter_reverse).
-- We want encClause (resolvent k C D) = [F,F,F] ++ (C.filter p1).flatMap encLit ++ (D.filter p2).flatMap encLit.
-- Let's define a term:
--   filterBodyT : takes args [dropCode (Word = rev(encLit drop)), clauseCode (Word = encClause C)] = rev of filtered body of C
--     = revTerm ( sndOf (filterIterT applied to [dropCode, bodyOf(clauseCode)] ) )
--   body of clause code: drop 3 bits: (encClause C).drop 3 = (C.flatMap encLit); we need litStream (C.reverse) = rev(body) = reverse(drop 3 code).
--   Then output = rev( snd(filterIterT [dropCode, rev(litStream C.reverse)]) ) ... 
-- So filterBodyT := comp revTerm [ comp sndTerm [ comp filterIterT [ .proj 0, comp revTerm [ comp dropN [constT [T,T,T], .proj 1] ] ], .empty ] ]
-- (filterIterT takes a list arg [dropCode, litStream ...]; sndTerm expects [word, []].)

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now the filterBodyT term: filterBodyT.eval [dropCode, encClause C] = (C.filter p).flatMap encLit
-- where dropCode = (encLit drop).reverse and p = (· ≠ drop).
-- Steps: bodyrev := rev (encClause C drop 3) = litStream C.reverse
--   filterIterT.eval [dropCode, bodyrev] = pairW [] (litStream (C.reverse.filter p))
--   sndTerm of that = litStream (C.reverse.filter p)
--   revTerm -> (C.filter p).flatMap encLit

def bodyRevT : Cob := .comp Cob.revTerm [.comp Cob.dropN [Cob.constT [true,true,true], .proj 1]]

-- eval bodyRevT on [dropCode, encClause C]:
theorem bodyRevT_eval (drop : Lit) (C : Clause) :
    bodyRevT.eval [(encLit drop).reverse, encClause C] = litStream C.reverse := by
  unfold bodyRevT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_dropN, Cob.eval_constT,
    List.length_cons, List.length_nil, Cob.eval_revTerm, Cob.eval_proj, List.getD_cons_zero,
    List.getD_cons_succ]
  -- drop 3 (encClause C) = C.flatMap encLit; rev -> (C.flatMap encLit).reverse = litStream C.reverse (by rev_flatMap_encLit)
  rw [show (encClause C).drop 3 = C.flatMap encLit from by
    unfold encClause
    simp]
  exact rev_flatMap_encLit C


def filterBodyT : Cob :=
  .comp Cob.revTerm [
    .comp sndTerm [
      .comp filterIterT [.proj 0, bodyRevT],
      .empty
    ]
  ]

theorem filterBodyT_eval (drop : Lit) (C : Clause) :
    filterBodyT.eval [(encLit drop).reverse, encClause C] = (C.filter (· ≠ drop)).flatMap encLit := by
  unfold filterBodyT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_revTerm]
  -- sndTerm applied to [filterIterT.eval [dropCode, bodyRevT], []]
  have hiter : filterIterT.eval [(encLit drop).reverse, bodyRevT.eval [(encLit drop).reverse, encClause C]] =
      pairW [] (litStream (C.reverse.filter (· ≠ drop))) := by
    rw [bodyRevT_eval]
    exact filterIterT_eval drop C.reverse
  -- simplify the goal's proj/empty evals first
  simp only [Cob.eval_proj, List.getD_cons_zero, Cob.eval_empty]
  rw [hiter]
  simp only [eval_sndTerm, sndOf_pairW, rev_litStream, List.filter_reverse, List.reverse_reverse]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Now resolventT: args [encClause C, encClause D, 1^k].
-- dropCode for C side = (encLit (true,k)).reverse; for D side = (encLit (false,k)).reverse.
-- encLit (true,k) = [T,F,F] ++ replicate k true; reverse = replicate k true ++ [F,F,T]
-- encLit (false,k) = [T,F] ++ replicate k true; reverse = replicate k true ++ [F,T]
-- We build these from the unary pivot arg .proj 2 = replicate k true via Cob.catL.
def dropTrueT : Cob := Cob.catL [.proj 2, Cob.constT [false, false, true]]
def dropFalseT : Cob := Cob.catL [.proj 2, Cob.constT [false, true]]

theorem dropTrueT_eval (k : ℕ) (C D : Clause) :
    dropTrueT.eval [encClause C, encClause D, List.replicate k true] = (encLit (true, k)).reverse := by
  unfold dropTrueT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_succ,
    List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [rev_encLit]
  simp

theorem dropFalseT_eval (k : ℕ) (C D : Clause) :
    dropFalseT.eval [encClause C, encClause D, List.replicate k true] = (encLit (false, k)).reverse := by
  unfold dropFalseT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_proj, List.getD_cons_succ,
    List.getD_cons_zero, Cob.eval_constT, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [rev_encLit]
  simp

-- resolventT: [F,F,F] ++ CfilteredBody ++ DfilteredBody
-- filterBodyT needs args [dropCode, encClause X]; we supply via comp [dropCodeTerm, projX].

def resolventT : Cob :=
  Cob.catL [
    Cob.constT [false, false, false],
    .comp filterBodyT [dropTrueT, .proj 0],
    .comp filterBodyT [dropFalseT, .proj 1]
  ]

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

theorem resolventT_eval (k : ℕ) (C D : Clause) (pivot : List Bool) (hp : pivot = List.replicate k true) :
    resolventT.eval [encClause C, encClause D, pivot] = encClause (Sat.resolvent k C D) := by
  subst hp
  unfold resolventT
  simp only [Cob.eval_catL, List.map_cons, List.map_nil, Cob.eval_constT, Cob.eval_comp,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hc : filterBodyT.eval
      [dropTrueT.eval [encClause C, encClause D, List.replicate k true], (Cob.proj 0).eval [encClause C, encClause D, List.replicate k true]] =
      (C.filter (· ≠ (true, k))).flatMap encLit := by
    rw [dropTrueT_eval k C D, Cob.eval_proj, List.getD_cons_zero]
    exact filterBodyT_eval (true, k) C
  have hd : filterBodyT.eval
      [dropFalseT.eval [encClause C, encClause D, List.replicate k true], (Cob.proj 1).eval [encClause C, encClause D, List.replicate k true]] =
      (D.filter (· ≠ (false, k))).flatMap encLit := by
    rw [dropFalseT_eval k C D, Cob.eval_proj]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    exact filterBodyT_eval (false, k) D
  simp only [hc, hd]
  unfold encClause Sat.resolvent
  simp [List.flatMap_append]


end Complexity
