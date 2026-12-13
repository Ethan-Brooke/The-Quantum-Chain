/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_tube_statements_for_oriented_square_readings
title: Tube in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Tube143.lean and its original source and build records.
statement: All signed checkerboard choices have the same tube support, K3, closure and R185.
-/
import Definitions.Def_APFSeeker_TheTubeForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Tube143

open APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace APFOne.TheHandOfAPlace

open APFPaper6.TurnRule3 Seeker.Incidence139

private theorem telescope (f : ℤ → ZMod 4) (h : f 0 = 0) (x : ℤ) :
    Patterns139.primitive (fun j => f (j+1) - f j) x = f x := by
  let p := Patterns139.primitive (fun j => f (j+1)-f j)
  change p x = f x
  have inc (j : ℤ) : p (j+1)-p j = f (j+1)-f j := Patterns139.increment _ _
  induction x using Int.inductionOn' (b := 0) with
  | zero => exact h.symm
  | succ j _ ih => linear_combination inc j + ih
  | pred j _ ih =>
    have e := inc (j-1)
    rw [sub_add_cancel] at e
    linear_combination ih - e

/-- The zero-anchored construction recovers the exact native table (or its reversal). -/
theorem nativeChecker (rev : Bool) : Patterns139.links (pattern rev) =
    (if rev then negL cbLinks else cbLinks) := by
  funext k p
  by_cases axis : k=1
  · subst k
    change Patterns139.primitive (fun j => row rev (j+1) p.y - row rev j p.y) p.x = _
    have z : row rev 0 p.y = 0 := by
      cases rev <;> simp [row,cbLinks,hcb]
    rw [telescope (fun j => row rev j p.y) z p.x]
    cases rev <;> rfl
  · cases rev <;> simp [Patterns139.links,negL,cbLinks,axis]

private theorem periodic (rev : Bool) (x y : ℤ) :
    pattern rev (x%4) (y%4) = pattern rev x y := by
  have e : (x%4 + 1)%4 = (x+1)%4 := by omega
  simp [pattern,row,cbLinks,hcb,e]

private theorem nonzero (rev : Bool) (x y : ℤ) :
    pattern rev x y ≠ 0 ↔ x%2=0 ∧ y%2=0 := by
  rw [← periodic rev x y]
  have bx : 0 ≤ x%4 ∧ x%4 ≤ 3 := by omega
  have by' : 0 ≤ y%4 ∧ y%4 ≤ 3 := by omega
  have ex : x%2 = (x%4)%2 := by omega
  have ey : y%2 = (y%4)%2 := by omega
  rw [ex,ey]
  generalize x%4 = u at *
  generalize y%4 = v at *
  obtain ⟨ul,uh⟩ := bx
  obtain ⟨vl,vh⟩ := by'
  interval_cases u <;> interval_cases v <;> cases rev <;> decide

/-- All signed checkerboard choices have the same tube support, K3, closure and R185. -/
theorem geometry (rev : Bool) :
    K3 (squareFlux (Patterns139.links (pattern rev))) ∧ closure (squareFlux (Patterns139.links (pattern rev))) ∧
    (∀ z : ℤ, Rect616.planeTurns (Patterns139.links (pattern rev)) z = tubeArray (0,0) ∧
      Flank142.alike (Rect616.planeTurns (Patterns139.links (pattern rev)) z)) := by
  have support (z : ℤ) : Rect616.planeTurns (Patterns139.links (pattern rev)) z = tubeArray (0,0) := by
    ext ⟨x,y⟩
    change squareFlux (Patterns139.links _) 2 (x,y,z) ≠ 0 ↔ _
    rw [Patterns139.prescribed]
    simpa [tubeArray] using nonzero rev x y
  have cover (z : ℤ) : K (Rect616.planeTurns (Patterns139.links (pattern rev)) z) :=
    support z ▸ the_tube_array_meets_K _
  exact ⟨Models142.spatialK _ (cover 0),Patterns139.closed _, fun z =>
    ⟨support z,(Flank142.tube _ (cover z)).mp ⟨(0,0),support z⟩⟩⟩

theorem uniform (rev : Bool) : Reference143.Matches (Global143.pattern rev) rev rev := by
  intro x y xl xh yl yh
  interval_cases x <;> interval_cases y <;> cases rev <;> decide

theorem checker (rev : Bool) : Reference143.Matches (pattern rev) (!rev) rev := by
  intro x y xl xh yl yh
  interval_cases x <;> interval_cases y <;> cases rev <;> decide

end Seeker.Tube143
