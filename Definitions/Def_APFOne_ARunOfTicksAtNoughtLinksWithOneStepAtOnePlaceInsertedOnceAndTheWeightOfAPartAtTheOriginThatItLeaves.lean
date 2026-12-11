/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_ARunOfTicksAtNoughtLinksWithOneStepAtOnePlaceInsertedOnceAndTheWeightOfAPartAtTheOriginThatItLeaves
title: A run of the grid's ticks at nought links with one step at one place inserted once, and the weight of a
 part at the origin that it leaves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 20:37 Pacific: "See latest - seeker and sin making
 headway - consider formalization on t he tree". A direction; not a ruling. Sib's MSG 226 (20:22) and her check
 file CheckOnePlaceThatDoesNotGoRound.lean (c54675f9…068d, in her package 15125175…89b0), built at this seat.
 Her knockAt, ticksList, runWithKnock, gatherAt and runWithGather are retyped here as one run with any step,
 so that the theorem file holds no definition. The grid's tick is APFPaper6.MarkGrid.tickField as typed, which
 is the tick through nought links (Sib, 27 November, at_even_links_the_tick_through_links_is_the_grids_tick).
 The knock is APFSib.Links.iTurn. The gathered number is row 450's, the number with parts 2, -2, 0, 0.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled. The step is inserted by hand:
 nothing here says that any place of any world on file takes such a step.
statement: definitions only, and no claim.
 1. tickAxes n: the axes of n ticks in the order second, third, first, repeated (the order of row 450's round).
 2. stepAt f q ψ: the field ψ with the map f applied at the place q only.
 3. stepEverywhere f ψ: the field ψ with f applied at every place.
 4. runWithStepAt f q n j ψ: n ticks of the grid at nought links, with stepAt f q applied once, just before
    the tick numbered j (counting from nought). With j at least n, no step is taken.
 5. runWithStepEverywhere f n j ψ: the same with stepEverywhere f in place of stepAt f q.
 6. gathered q: q multiplied from the near side by row 450's gathered number.
 7. partWeightAtOrigin s φ: the weight of the part of φ at the origin on heading s.
note: Beside the chain, not under it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFOne.OnePlaceStep

open APFPaper6.TurnRule3

/-- 1. The axes of `n` ticks: second, third, first, repeated. -/
def tickAxes (n : Nat) : List (Fin 3) := (List.range n).map (fun i => [(1 : Fin 3), 2, 0].getD (i % 3) 0)

/-- 2. The field with the map `f` applied at the place `q` only. -/
def stepAt (f : Num4 → Num4) (q : V3) (ψ : V3 → Num4) : V3 → Num4 := fun p => if p = q then f (ψ p) else ψ p

/-- 3. The field with the map `f` applied at every place. -/
def stepEverywhere (f : Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p => f (ψ p)

/-- 4. `n` ticks at nought links, with `stepAt f q` applied once, just before tick `j`. -/
def runWithStepAt (f : Num4 → Num4) (q : V3) (n j : Nat) (ψ : V3 → Num4) : V3 → Num4 :=
  ((tickAxes n).zipIdx).foldl (fun φ (kk : Fin 3 × Nat) =>
    APFPaper6.MarkGrid.tickField kk.1 (if kk.2 = j then stepAt f q φ else φ)) ψ

/-- 5. The same with the step at every place. -/
def runWithStepEverywhere (f : Num4 → Num4) (n j : Nat) (ψ : V3 → Num4) : V3 → Num4 :=
  ((tickAxes n).zipIdx).foldl (fun φ (kk : Fin 3 × Nat) =>
    APFPaper6.MarkGrid.tickField kk.1 (if kk.2 = j then stepEverywhere f φ else φ)) ψ

/-- 6. A number multiplied from the near side by row 450's gathered number, with parts 2, -2, 0, 0. -/
def gathered (q : Num4) : Num4 := qmul ⟨2, -2, 0, 0⟩ q

/-- 7. The weight of the part at the origin on heading `s`. -/
def partWeightAtOrigin (s : Bool) (φ : V3 → Num4) : ℤ :=
  weight (APFPaper6.MarkWorld.partOn s (φ ⟨0, 0, 0⟩))

end APFOne.OnePlaceStep
