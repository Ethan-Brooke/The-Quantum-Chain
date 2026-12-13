/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_circuit_axes_statements_for_service_at_two_homes
title: Circuit axes in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, CircuitAxes145.lean and its original source and build records.
statement: Positive control on the same infinite sparse cover. Adding only unit adjacent cross-square contacts in both directions suffices for all integer endpoints.
-/
import Definitions.Def_APFSeeker_TheCircuitAxesForServiceAtTwoHomes

set_option autoImplicit false

namespace Seeker.CircuitAxes145

open Seeker.Incidence139 (Place sparse squareFlux sparseAt)

open Seeker.CircuitNetwork141 (perimeter sameSquare)

open APFOne.TilingUnderH (tubeArray corner)

open APFOne.TubesInSpace (up)

open Relation (ReflTransGen)

theorem anchorColour (c : Colour) : colour (anchor c) = c := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

/-- Dividing planar site coordinates by two recovers the block index throughout
    any single selected sparse square, including negative lattice coordinates. -/
theorem sameColour {p q : Place} (h : sameSquare (squareFlux sparse) p q) :
    colour p = colour q := by
  obtain ⟨⟨n,x,y,z⟩, hp,hq⟩ := h
  obtain ⟨_,mem,cp,zp⟩ := (sparseAt _ _ _).mp hp
  obtain ⟨_,_,cq,zq⟩ := (sparseAt _ _ _).mp hq
  change (x - 0) % 2 = 0 ∧ (y - 0) % 2 = 0 at mem
  change (p.1 - x = 0 ∨ p.1 - x = 1) ∧ (p.2.1 - y = 0 ∨ p.2.1 - y = 1) at cp
  change (q.1 - x = 0 ∨ q.1 - x = 1) ∧ (q.2.1 - y = 0 ∨ q.2.1 - y = 1) at cq
  change z = p.2.2 at zp
  change z = q.2.2 at zq
  have hx : p.1 / 2 = q.1 / 2 := by omega
  have hy : p.2.1 / 2 = q.2.1 / 2 := by omega
  simp only [colour,hx,hy,zp.symm,zq.symm]

private theorem closedMasks : ∀ a b c : Colour, orbit a b c →
    orbit a b (addMask c a) ∧ orbit a b (addMask c b) := by
  decide +kernel

private theorem missesMask : ∀ a b : Colour, ∃ c : Colour, ¬ orbit a b c := by
  decide +kernel

/-- Any number of additional directed contacts, at arbitrary positions, is allowed.
    The bound controls the parity changes they realize, not the number of edges. -/
theorem missesSquare (edge : Place → Place → Prop) (a b : Colour)
    (shifts : ∀ p q, edge p q →
      colour q = colour p ∨ colour q = addMask (colour p) a ∨ colour q = addMask (colour p) b) :
    ∃ c : Colour, ¬ ReflTransGen (fun x y => perimeter (squareFlux sparse) x y ∨ edge x y)
        (0,0,0) (anchor c) := by
  have invariant {p : Place}
      (w : ReflTransGen (fun x y => perimeter (squareFlux sparse) x y ∨ edge x y)
        (0,0,0) p) : orbit a b (colour p) := by
    induction w with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      rcases step with localStep | added
      · rw [← sameColour localStep.1]
        exact ih
      · rcases shifts _ _ added with same | left | right
        · rw [same]
          exact ih
        · rw [left]
          exact (closedMasks a b _ ih).1
        · rw [right]
          exact (closedMasks a b _ ih).2
  obtain ⟨c,absent⟩ := missesMask a b
  exact ⟨c,fun w => absent (anchorColour c ▸ invariant w)⟩

private theorem sameOtherBits : ∀ a b : Colour,
    (a.2 = b.2 ∨ (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1)) →
    oneBit a b := by
  unfold oneBit
  decide +kernel

/-- The positive control uses only the three single-coordinate parity changes. -/
theorem contactMasks {p q : Place} (h : contact p q) : oneBit (colour p) (colour q) := by
  obtain ⟨j, fwd | rev⟩ := h.1
  · rw [fwd]
    apply sameOtherBits
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · rw [rev]
    apply sameOtherBits
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

private theorem forward (p : Place) (j : Fin 3) :
    perimeter (squareFlux sparse) p (up j p) ∨ contact p (up j p) := by
  by_cases h : sameSquare (squareFlux sparse) p (up j p)
  · left
    refine ⟨h, ?_, ?_⟩
    · rcases p with ⟨x,y,z⟩
      fin_cases j <;> simp [up]
    · fin_cases j <;> simp [up]
  · exact Or.inr ⟨⟨j,Or.inl rfl⟩,h⟩

private theorem reverse (p : Place) (j : Fin 3) :
    perimeter (squareFlux sparse) (up j p) p ∨ contact (up j p) p := by
  by_cases h : sameSquare (squareFlux sparse) (up j p) p
  · left
    refine ⟨h, ?_, ?_⟩
    · rcases p with ⟨x,y,z⟩
      fin_cases j <;> simp [up]
    · fin_cases j <;> simp [up]
  · exact Or.inr ⟨⟨j,Or.inr rfl⟩,h⟩

private theorem alongAxis (f : ℤ → Place) (j : Fin 3)
    (step : ∀ k, f (k+1) = up j (f k)) (s t : ℤ) : Walk (f s) (f t) := by
  refine Int.inductionOn' (motive := fun n => Walk (f s) (f n)) t s .refl ?_ ?_
  · intro k _ ih
    rw [step]
    exact ih.tail (forward _ _)
  · intro k _ ih
    have back := reverse (f (k-1)) j
    rw [← step, Int.sub_add_cancel] at back
    exact ih.tail back

/-- Positive control on the same infinite sparse cover. Adding only unit adjacent
    cross-square contacts in both directions suffices for all integer endpoints. -/
theorem withNeighbourContacts (p q : Place) :
    ReflTransGen (fun x y => perimeter (squareFlux sparse) x y ∨ contact x y) p q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨x,y,z⟩ := q
  have first := alongAxis (fun t => (t,b,c)) 0 (fun _ => rfl) a x
  have second := alongAxis (fun t => (x,t,c)) 1 (fun _ => rfl) b y
  have third := alongAxis (fun t => (x,y,t)) 2 (fun _ => rfl) c z
  exact (first.trans second).trans third

end Seeker.CircuitAxes145
