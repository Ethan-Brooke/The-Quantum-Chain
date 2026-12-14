/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_native_statements_for_link_geometry_and_receiver_execution
title: Native in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Native142.lean and its original source and build records.
statement: Establishes native results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheNativeForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

open APFOne.TicksBeforePair (site)

theorem seedAtFinish (k : Fin 2) :
    (Knock132.after k (Domain089.afterService89 Pair083.named83)).1.2 = slice seed := by
  change CornerScalar.field Derivation.zeroGain (onlyAtJ site site singlet) = _
  rw [← CornerScalar.localized]
  funext p q
  by_cases hp : p = site <;> by_cases hq : q = site <;> simp [onlyAtJ, slice, seed, hp,hq]

theorem zeroCombine (a b : ZMod 4) : combine a b zeroJ zeroJ = zeroJ := by
  change swapJ (trueFrom (iPow a ⟨0,0,0,0⟩) (iPow b ⟨0,0,0,0⟩),
                trueFrom (iPow a ⟨0,0,0,0⟩) (iPow b ⟨0,0,0,0⟩)) = _
  rw [iPow_zero_num, iPow_zero_num]
  rfl

theorem sliceTick (L : LinksQ) (i : Fin 3) (v : V3 → Joint2) :
    tickFirstThrough i (L i) (slice v) = slice (next L i v) := by
  funext p q
  change combine _ _ (slice v (behind i p) q) (slice v (ahead i p) q) = _
  by_cases h : q = site <;> simp [slice, next, h, zeroCombine]

theorem law (L : LinksQ) (n : Nat) :
    tickFirstThrough (axis n) (L (axis n)) (state n L) = state (n+1) L :=
  sliceTick _ _ _

theorem openIff (L : LinksQ) (n : Nat) (p : V3) (s : Bool) :
    openFirstAt p s (state n L) ↔ firstOpen s (value L n p) := by
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q = site
    · simpa [state, slice, e] using h
    · have h0 : firstOpen s zeroJ := by simpa [state, slice, e] using h
      cases s <;> exact False.elim (h0 rfl)
  · intro h
    exact ⟨site, by simpa [state, slice] using h⟩

end Seeker.Native142
