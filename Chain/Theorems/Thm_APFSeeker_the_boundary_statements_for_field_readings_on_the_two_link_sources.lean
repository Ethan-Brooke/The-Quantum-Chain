/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_boundary_statements_for_field_readings_on_the_two_link_sources
title: Boundary in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Boundary144.lean and its original source and build records.
statement: The upstream link residual needed to exchange the two observed arrangements carries a half turn around this strip, in every choice of site frames.
-/
import Definitions.Def_APFSeeker_TheBoundaryForFieldReadingsOnTheTwoLinkSources

set_option autoImplicit false

namespace Seeker.Boundary144

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6.TurnRule3

open Seeker.Incidence139 (squareFlux)

theorem faces (L : LinksQ) (z : ℤ) :
    perimeter L z = squareFlux L 2 (0,2,z) + squareFlux L 2 (0,3,z) + squareFlux L 2 (0,4,z) := by
  simp [perimeter,squareFlux,APFOne.SibsFluxClosure.loopCount,APFPaper6.MarkGrid.ahead]
  abel

/-- Applies to arbitrary site reference values and arbitrary pre-existing link tables. -/
theorem frame (g : V3 → ZMod 4) (L : LinksQ) (z : ℤ) :
    perimeter (turnLinksAll g L) z = perimeter L z := by
  simp [perimeter,turnLinksAll,APFSib.Links.turnLinks,APFPaper6.MarkGrid.ahead]
  abel

/-- Isolate the part of a proposed upstream change that its endpoint frames cannot explain. -/
theorem residual (g : V3 → ZMod 4) (L M : LinksQ) (z : ℤ) :
    perimeter (fun k p => M k p - turnLinksAll g L k p) z = perimeter M z - perimeter L z := by
  have linear (leftAction V : LinksQ) :
      perimeter (fun k p => leftAction k p - V k p) z = perimeter leftAction z - perimeter V z := by
    dsimp only [perimeter]
    ring
  rw [linear,frame]

theorem value (A : PlanarTrial142.Flux) (t r : Bool) (h : Reference143.Matches A t r) (z : ℤ) :
    perimeter (Patterns139.links A) z = if (t ^^ r) then 0 else 2 := by
  have a := h 0 2 (by decide) (by decide) (by decide) (by decide)
  have b := h 0 3 (by decide) (by decide) (by decide) (by decide)
  have c := h 0 4 (by decide) (by decide) (by decide) (by decide)
  rw [faces]
  simp only [Patterns139.prescribed]
  rw [a,b,c]
  cases t <;> cases r <;> decide

/-- Both full capacity and the fixed physical side are explicit. A zero perimeter
    on this source sector opens the upper side; a two opens the lower side. -/
theorem admission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : PlanarTrial142.Flux) (t r side : Bool) (h : Reference143.Matches A t r) (z : ℤ) :
    InClassQO C gTwo (Trial143.launch (Patterns139.links A) b) ⟨gTwo, Word143.full k side⟩ ↔
      perimeter (Patterns139.links A) z = (if side then 0 else 2) ∧ 5 ≤ cap C gTwo := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ad,_⟩ := Receiver143.named C hc hr b k A t r side h
  apply ad.trans
  rw [value A t r h z]
  apply and_congr_left
  intro _
  cases side <;> cases t <;> cases r <;> decide

/-- The upstream link residual needed to exchange the two observed arrangements
    carries a half turn around this strip, in every choice of site frames. -/
theorem switch (g : V3 → ZMod 4) (rev : Bool) (z : ℤ) :
    perimeter (fun k p => Sides143.table true rev k p - turnLinksAll g (Sides143.table false rev) k p) z = 2 := by
  rw [residual]
  change perimeter (Patterns139.links (Tube143.pattern rev)) z -
    perimeter (Patterns139.links (Global143.pattern rev)) z = 2
  rw [value _ _ _ (Tube143.checker rev), value _ _ _ (Tube143.uniform rev)]
  cases rev <;> decide

end Seeker.Boundary144
