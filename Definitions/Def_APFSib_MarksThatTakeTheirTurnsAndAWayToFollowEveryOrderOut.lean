/-
name: APFSib_MarksThatTakeTheirTurnsAndAWayToFollowEveryOrderOut
title: Marks that take their turns and a way to follow every order out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Turns, mix, grow, height, Checked. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheMarksOfThePageOneByOneAndWhatItIsToBeARecordAndToTellTheTruth
import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

/-- **marks that take their turns.** At each moment some marks are redrawn and the others are left. `G t` is what redrawing them all would give then. No mark is left out for ever -/
def Turns {α ι : Type} (mk : α → ι → Bool) (c G : ℕ → α) : Prop :=
  ∃ u : ι → ℕ → Bool, (∀ i T, ∃ t ≥ T, u i t = true) ∧ ∀ t i, mk (c (t + 1)) i = if u i t = true then mk (G t) i else mk (c t) i

/-- all that may come of redrawing some of the marks: each stands as it did, or as redrawn -/
def mix : List Bool → List Bool → List (List Bool)
  | a :: l, b :: l' => (mix l l').flatMap fun r => if a = b then [a :: r] else [a :: r, b :: r]
  | _, _ => [[]]

/-- everything that may come in so many moments. `F` works on the marks written out -/
def grow (F : List Bool → List Bool) : ℕ → List (List Bool) → List (List Bool)
  | 0, A => A
  | k + 1, A => grow F k (A ++ A.flatMap fun x => (mix x (F x))).dedup

/-- how many changes may still come, at most -/
def height (F : List Bool → List Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | k + 1, x => (((mix x (F x)).filter fun y => y ≠ x).map fun y => height F k y + 1).foldr max 0

/-- **every order followed out from `s`.** The list is closed, each change leaves fewer to come, and where nothing would change it is the end -/
def Checked (F : List Bool → List Bool) (k : ℕ) (s e : List Bool) : Bool :=
  let A := grow F k [s]
  A.contains s && A.all fun x => ((mix x (F x)).all fun y => A.contains y && (y == x || decide (height F k y < height F k x))) && (!(F x == x) || x == e)

end APFSib.AnyOrder
