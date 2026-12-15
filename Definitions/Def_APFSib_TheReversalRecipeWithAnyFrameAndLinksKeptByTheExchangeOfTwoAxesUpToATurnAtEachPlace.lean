/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheReversalRecipeWithAnyFrameAndLinksKeptByTheExchangeOfTwoAxesUpToATurnAtEachPlace
title: The reversal recipe with any frame, and links kept by the exchange of two axes up to a turn at each place
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 14:43 Pacific: "yes", to type that no reversal of the tube form's kind (the
 first two axes exchanged, a turn at each place, the mirror) works for the nudged links either.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. rhoWith L g psi: the tube form's reversal recipe built for the links L with the frame g: the frame after the
    relay at each place, the first two axes exchanged, each place turned back by g, one tick along the third axis
    through L's third-axis links turned over, then the field's mirror (row 497). The tube form's own reversal map
    rho is rhoWith of the tube form with the frame tubeTurn.
 2. KeptByTheSwap L g: the links with the first two axes exchanged are the links turned over, changed by the turn
    g at each place.
 3. unitAt q: the unit ⟨1, 0, 0, 0⟩ at the place q, nought at every other place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEchoBrokenASeedAtTheOriginTheTubeFormWithOneLinkNudgedByAQuarterTurnAndTheCountAroundASquare

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

/-- 1. The reversal recipe for the links `L` with the frame `g`. -/
def rhoWith (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) (ψ : V3 → Num4) : V3 → Num4 :=
  APFOne.TheHandOfAPlace.mirF 0
    (tickThrough 2 (APFOne.TheHandOfAPlace.negL L 2) (turnAtEach (fun p => -g p) (swapF (atEach frame (atEach relay ψ)))))

/-- 2. The links with the first two axes exchanged are the links turned over, changed by the turn `g`. -/
def KeptByTheSwap (L : Fin 3 → V3 → ZMod 4) (g : V3 → ZMod 4) : Prop :=
  ∀ k p, swapL L k p = turnLinks k g (APFOne.TheHandOfAPlace.negL L k) p

/-- 3. The unit at the place `q`, nought elsewhere. -/
def unitAt (q : V3) (p : V3) : Num4 :=
  if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then ⟨1, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩

end APFSib.Undoing
