/-
name: APFSib_ThePageWithItsRecordsWorkedByStagesWithTheMarksOfEachRedrawnInAnyOrderAndNoneLeftOutForEver
title: The page with its records worked by stages with the marks of each redrawn in any order and none left out for ever
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Goes, broughtTo, pageAt, ownForm, movedForm, ComesTo, knocked, moved, pageCrossed, Settles, pageOf, CrossedSomehow, RunSomehow. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_records_drawn_in_marks_too_a_line_goes_as_on_the_tree_or_is_held_back_by_a_record_it_would_move_and_a_record_is_drawn_just_when_its_output_stands_marked
import Theorems.Thm_APFSib_A_records_place_comes_to_one_rest_in_every_order_of_its_nine_marks_when_its_line_is_crossed_back

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

variable {n : ℕ}

/-- **the page redrawn in any order.** At each moment any marks at all are redrawn, one or many, and the others are left. No mark is left out for ever -/
def Goes (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (y : ℕ → Page n) : Prop := Turns (fun z μ => stands μ z) y fun t => redrawPage shut pass d (y t)

section parts

variable {shut pass : Name (n + 1) 2 → Bool} {d : Rd n → Bool} {y : ℕ → Page n} (h : Goes shut pass d y)

/-- what the movers bring to a ring at a moment -/
def broughtTo (z : Page n) (r : Fin (n + 1)) : Force := together fun j => ((z.form r).2 j).brings

include h

end parts

section form

variable {shut pass : Name (n + 1) 2 → Bool} {y : ℕ → Page n} {B : Finset (Rd n)}

/-- the page with this form, these marks on the lines, these outputs for the places to read, and this book -/
def pageAt (F : Form (n + 1) 2) (g : Name (n + 1) 2 → Gate) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : Page n := ⟨F, g, fun o => cellRest o.2 (decide (o ∈ B)) (p o.1.succ) (p 0)⟩

/-- every ring at rest but `r₀`, which stands as `c`; the movers at rest -/
def ownForm (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (c : Ring) : Form (n + 1) 2 := fun r => (if r = r₀ then c else ringRest (p r), fun j => liftRest (p (twoMovers n j r)))

/-- every ring at rest, mover `j₀` standing at each ring as `A` says, the other following -/
def movedForm (j₀ : Fin 2) (p : Fin (n + 1) → Out) (A : Fin (n + 1) → Lift) : Form (n + 1) 2 := fun r => (ringRest (p r), fun j => if j = j₀ then A r else liftRest (p (twoMovers n j r)))

end form

/-- **whatever the order, the page comes to stand so, and stays** -/
def ComesTo (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (z z' : Page n) : Prop := ∀ y : ℕ → Page n, Goes shut pass d y → y 0 = z → ∀ᶠ t in atTop, y t = z'

section own

variable (r₀ : Fin (n + 1)) (p : Fin (n + 1) → Out) (B : Finset (Rd n))

/-- the outputs after one knock of ring `r₀` -/
abbrev knocked : Fin (n + 1) → Out := Function.update p r₀ (on (p r₀))

end own

section mover

variable (j₀ : Fin 2) (p : Fin (n + 1) → Out) (B : Finset (Rd n))

/-- the outputs after mover `j₀` -/
abbrev moved : Fin (n + 1) → Out := p ∘ twoMovers n j₀

end mover

/-- the page while the line of the record `o` is crossed -/
def pageCrossed (o : Rd n) (p : Fin (n + 1) → Out) (B : Finset (Rd n)) : Page n :=
  ⟨rest (twoMovers n) p, fun _ => ⟨true, false⟩, fun o' => if o' = o then placeCrossed o'.2 (decide (o' ∈ B)) (p o'.1.succ) (p 0) else cellRest o'.2 (decide (o' ∈ B)) (p o'.1.succ) (p 0)⟩

/-- **one stage, let settle in some order.** From `z`, redrawing marks in some order, the page has got to `z'`, where redrawing changes nothing -/
def Settles (shut pass : Name (n + 1) 2 → Bool) (d : Rd n → Bool) (z z' : Page n) : Prop := ∃ (y : ℕ → Page n) (T : ℕ), Goes shut pass d y ∧ y 0 = z ∧ y T = z' ∧ redrawPage shut pass d z' = z'

/-- the page read off its marks -/
def pageOf (f : Mark n → Bool) : Page n where
  form r := (ringOf (l17.map fun i => f (.inl (r, i))), fun j => liftOf (l19.map fun i => f (.inr (.inl ((r, j), i)))))
  gates ℓ := gateOf ((List.finRange 2).map fun i => f (.inr (.inr (.inl (ℓ, i)))))
  places o := cellOf (l9.map fun i => f (.inr (.inr (.inr (o, i)))))

/-- **a line crossed, each stage let settle in some order of its own** -/
def CrossedSomehow : PName n → Page n → Page n → Prop
  | .inl ℓ, z, z' => ∃ z₁ z₂ z₃, Settles (only ℓ) atRest noLine z z₁ ∧ Settles (only ℓ) (only ℓ) noLine z₁ z₂ ∧ Settles (only ℓ) atRest noLine z₂ z₃ ∧ Settles atRest atRest noLine z₃ z'
  | .inr o, z, z' => ∃ z₁, Settles atRest atRest (fun o' => decide (o' = o)) z z₁ ∧ Settles atRest atRest noLine z₁ z'

/-- lines crossed one after another, each stage of each let settle in some order of its own -/
def RunSomehow : List (PName n) → Page n → Page n → Prop
  | [], z, z' => z' = z
  | ℓ :: w, z, z' => ∃ z₁, CrossedSomehow ℓ z z₁ ∧ RunSomehow w z₁ z'

end APFSib.AnyOrder
