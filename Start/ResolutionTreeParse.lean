/-
**Cobham parsing primitives for the resolution tree certificate.**

A tree code `encDeriv d` (`Start/ResolutionTreeCode.lean`) is a tag bit followed by
length-prefixed fields.  This module defines the Cobham terms that read the tag and the payload
of a node:

* `headIsT b` — the tag test (`headIsT_eval`);
* `axContentT` — the clause code carried by an `ax` node (`axContentT_eval`);
* `resPivotT`, `resChildrenT` — the unary pivot word and the `pairW` of the two child codes of a
  `res` node (`resPivotT_eval`, `resChildrenT_eval`).
-/

import Start.CobhamDecode
import Start.CobhamSubstring
import Start.ResolutionDagCheck
namespace Complexity
open Complexity
open Complexity.Sat

-- A concrete small first component toward the tree checker:
-- "head-symbol test": given a tree code w and expected tag b, test w starts with [b].
-- We have isPrefixT / takeLenT and Cob.eqW. Define headIsT b : Cob := isPrefixOfT (Cob.constT [b]) (.proj 0)
-- eval: bw (decide (w.take 1 = [b]))
def headIsT (b : Bool) : Cob := isPrefixOfT (Cob.constT [b]) (.proj 0)

theorem headIsT_eval (b : Bool) (w : Word) :
    (headIsT b).eval [w] = bw (decide (w.take 1 = [b])) := by
  unfold headIsT
  have hc : (Cob.constT [b]).eval [w] = [b] := by simp
  have hw : (Cob.proj 0 : Cob).eval [w] = w := by simp
  rw [isPrefixOfT_eval _ _ _ _ _ hc hw]
  simp

-- We also need: extract the content of a length-prefixed field from a word (firstFieldT) and
-- the remainder (restFieldT). Both exist in CobhamFieldTake. Use them to parse:
--   ax node code = false :: encField c  →  after dropping the tag: firstFieldT gets c.
--   res node code = true :: encField (1^k) :: pairW d1 d2. For parsing the res node, we can use
--   pairW projections fstOf/sndOf as Cobham terms via fstTerm/sndTerm (from NPInter) to split
--   pairW d1 d2.
-- Check: fstOf_pairW/sndOf_pairW lemmas exist.
end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Parse an ax node code: w = false :: encField c ++ rest → firstFieldT (tail w)
-- Define: axClauseT : Cob := .comp firstFieldT [.comp Cob.tail [.proj 0]]? tail after dropping one bit:
-- wait w starts with false tag: w = false :: s. We need s = encField c ++ rest. tail w = s.
-- So axContentT := firstFieldT ∘ tail.
def axContentT : Cob := .comp firstFieldT [.comp Cob.tail [.proj 0]]

theorem axContentT_eval (c r : Word) :
    axContentT.eval [false :: (encField c ++ r)] = c := by
  unfold axContentT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_tail, Cob.eval_proj,
    List.getD_cons_zero]
  exact firstFieldT_eval_concat c r

end Complexity
namespace Complexity
open Complexity
open Complexity.Sat

-- Parse a res node code: w = true :: (encField (1^k) ++ pairW d1 d2).
-- After tail: rest = encField (1^k) ++ pairW d1 d2.
--  pivot word = firstFieldT rest; children = restFieldT rest, then fst/snd.
def resPivotT : Cob := .comp firstFieldT [.comp Cob.tail [.proj 0]]
def resChildrenT : Cob := .comp restFieldT [.comp Cob.tail [.proj 0]]

theorem resPivotT_eval (k : ℕ) (d1 d2 : Word) :
    resPivotT.eval [true :: (encField (List.replicate k true) ++ pairW d1 d2)] = List.replicate k true := by
  unfold resPivotT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_tail, Cob.eval_proj,
    List.getD_cons_zero]
  exact firstFieldT_eval_concat _ _

theorem resChildrenT_eval (k : ℕ) (d1 d2 : Word) :
    resChildrenT.eval [true :: (encField (List.replicate k true) ++ pairW d1 d2)] = pairW d1 d2 := by
  unfold resChildrenT
  simp only [Cob.eval_comp, List.map_cons, List.map_nil, Cob.eval_tail, Cob.eval_proj,
    List.getD_cons_zero]
  exact restFieldT_eval_concat _ _

end Complexity
