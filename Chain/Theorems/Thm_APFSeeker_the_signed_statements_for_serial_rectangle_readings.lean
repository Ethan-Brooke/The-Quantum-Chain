/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_signed_statements_for_serial_rectangle_readings
title: Signed in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Signed160.lean and its original source and build records.
statement: From the fixed first signed value and the two nonzero guards alone, one cannot decide equality of the signed sums even on homogeneous, covered, closed native sources. The independent chosen sign probe of pass 143 is outside this decoder's input.
-/
import Theorems.Thm_APFSeeker_the_strip_control_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_check_h_statements_for_oriented_square_readings

set_option autoImplicit false

namespace Seeker.Signed160

open APFOne.Quarter APFOne.TubesInSpace Seeker.Rect616 Seeker.Patterns139

open Seeker.StripRead147 (pattern)

open Seeker.Incidence139 (squareFlux)

private theorem verticalValue (A : ℤ → ℤ → ZMod 4) (x y z : ℤ) :
    vertical (links A) x y z = A x y + A (x-1) y := by
  rw [verticalSum]
  simp [xy, prescribed]

/-- An arbitrary even column reads its own offset on each even row. -/
theorem stripValue (d : ℤ → ℤ) (x y z : ℤ) (hx : x%2=0) (hy : y%2=0) :
    vertical (links (pattern d)) x y z = if d x % 2 = 0 then 1 else 0 := by
  rw [verticalValue]
  have odd : (x-1)%2 ≠ 0 := by omega
  have row : (y-d x)%2=0 ↔ d x%2=0 := by omega
  simp [pattern,hx,odd,row]

/-- The two Y-separated rectangles have the same signed sum for every strip offset. -/
theorem sameStrip (d : ℤ → ℤ) (x y z z' : ℤ) :
    vertical (links (pattern d)) x (y-2) z' = vertical (links (pattern d)) x y z := by
  have eq (i : ℤ) : pattern d i (y-2) = pattern d i y := by
    have per : (y-2-d i)%2 = (y-d i)%2 := by omega
    simp [pattern,per]
  simp only [verticalValue,eq]

/-- At the named adjacent placement, equality is exactly the previously isolated
offset compatibility at columns 2 and 4. -/
theorem adjacentStrip (d : ℤ → ℤ) (z z' : ℤ) :
    vertical (links (pattern d)) 2 0 z = vertical (links (pattern d)) 4 (-4) z' ↔
    d 2 % 2 = d 4 % 2 := by
  rw [stripValue d 2 0 z (by decide) (by decide), stripValue d 4 (-4) z' (by decide) (by decide)]
  have neq : (0 : ZMod 4) ≠ 1 := by decide
  by_cases a : d 2 % 2 = 0 <;> by_cases b : d 4 % 2 = 0 <;> simp [a,b,neq,Ne.symm neq] <;> omega

theorem remoteControl (z z' : ℤ) :
    vertical (links (pattern StripControl148.remoteShift)) 2 0 z = 1 ∧
    vertical (links (pattern StripControl148.remoteShift)) 4 (-4) z' = 0 := by
  rw [stripValue _ 2 0 z (by decide) (by decide), stripValue _ 4 (-4) z' (by decide) (by decide)]
  decide

/-- The existing R135-homogeneous signed checkerboard and the uniform tube produce
the same nonzero outcomes at all three positions. Their *signed* transports differ,
even when the initial signed value is fixed to +1 in both worlds. -/
theorem referenceValues (z z' : ℤ) :
    let u := links (Global143.pattern false)
    let c := links (Tube143.pattern true)
    H3 (squareFlux u) ∧ H3 (squareFlux c) ∧
    vertical u 2 0 0 = 1 ∧ vertical c 2 0 0 = 1 ∧
    vertical u 2 (-2) z = 1 ∧ vertical c 2 (-2) z = 3 ∧
    vertical u 4 (-4) z' = 1 ∧ vertical c 4 (-4) z' = 3 := by
  dsimp only
  refine ⟨(Global143.geometry false).1,CheckH143.both true,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [verticalValue] <;> decide

/-- From the fixed first signed value and the two nonzero guards alone,
one cannot decide equality of the signed sums even on homogeneous, covered,
closed native sources.  The independent chosen sign probe of pass 143 is outside
this decoder's input. -/
theorem noSignDecoder (z : ℤ) :
    ¬ ∃ read : ZMod 4 → Bool → Bool → Prop, ∀ A : ℤ → ℤ → ZMod 4,
      H3 (squareFlux (links A)) → K3 (squareFlux (links A)) → closure (squareFlux (links A)) →
      (read (vertical (links A) 2 0 0) (decide (vertical (links A) 2 0 0 ≠ 0))
        (decide (vertical (links A) 4 (-4) z ≠ 0)) ↔
       vertical (links A) 2 0 0 = vertical (links A) 4 (-4) z) := by
  rintro ⟨read,works⟩
  obtain ⟨hu,hc,ud,cd,_,_,us,cs⟩ := referenceValues 0 z
  obtain ⟨_,uk,uc,_⟩ := Global143.geometry false
  obtain ⟨ck,cc,_⟩ := Tube143.geometry true
  have first := works (Global143.pattern false) hu uk uc
  have second := works (Tube143.pattern true) hc ck cc
  rw [ud,us] at first
  rw [cd,cs] at second
  have observed := first.2 rfl
  have impossible : (1 : ZMod 4) = 3 := second.1 observed
  exact (by decide : (1 : ZMod 4) ≠ 3) impossible

end Seeker.Signed160
