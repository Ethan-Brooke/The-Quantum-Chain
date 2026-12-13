/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_translate_statements_for_serial_rectangle_readings
title: Translate in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Translate160.lean and its original source and build records.
statement: The serial second pickup and second detector on the original trial.
-/
import Definitions.Def_APFSeeker_TheTranslateForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.Translate160

open APFOne.Quarter APFSib.Links APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFPaper6.TwoWaysGrid Seeker.Patterns139

private theorem placeInj (dy dz : ℤ) : Function.Injective (place dy dz) := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  simpa [place,V3.mk.injEq] using e

private theorem aheadPlace (dy dz : ℤ) (k : Fin 3) (p : V3) :
    place dy dz (ahead k p) = ahead k (place dy dz p) := by
  fin_cases k <;> simp [ahead,place,V3.mk.injEq] <;> omega

private theorem behindPlace (dy dz : ℤ) (k : Fin 3) (p : V3) :
    place dy dz (behind k p) = behind k (place dy dz p) := by
  fin_cases k <;> simp [behind,place,V3.mk.injEq] <;> omega

private theorem pullMake (dy dz : ℤ) (site : V3) (f : JField) :
    pull dy dz (madeFirstF (place dy dz site) false f) =
      madeFirstF site false (pull dy dz f) := by
  funext p q
  simp [pull,madeFirstF,(placeInj dy dz).eq_iff]

private theorem pullTick (A : ℤ → ℤ → ZMod 4) (dy dz : ℤ) (k : Fin 3) (f : JField) :
    pull dy dz (tickFirstThrough k (links A k) f) =
      tickFirstThrough k (links (fun x y => A x (y+dy)) k) (pull dy dz f) := by
  funext p q
  have link (v : V3) :
      links (fun x y => A x (y+dy)) k v = links A k (place dy dz v) := rfl
  simp only [pull,tickFirstThrough,tickThrough,link,aheadPlace,behindPlace]

/-- Exact signed rectangular reading after the row and layer translation of the
    preparation. Equivariance of the test does not impose homogeneity on its source. -/
theorem signedReading (A : ℤ → ℤ → ZMod 4) (dy dz : ℤ) :
    Rect616.vertical (links (fun x y => A x (y+dy))) 2 0 0 =
    Rect616.vertical (links A) 2 dy dz := by
  simp [Rect616.verticalSum,Rect616.xy,prescribed]

/-- The same relative XYZXY stencil measures the translated perpendicular rectangle. -/
theorem reads (A : ℤ → ℤ → ZMod 4) (dy dz : ℤ) (f : JField) :
    openFirstAt (place dy dz RectProbe148.detector) false
        (fiveAt (place dy dz RectProbe148.pickup) (links A) f) ↔
    openFirstAt (place dy dz RectProbe148.pickup) false f ∧
      Rect616.vertical (links A) 2 dy dz ≠ 0 := by
  have transform : pull dy dz (fiveAt (place dy dz RectProbe148.pickup) (links A) f) =
      RectProbe148.leg (links (fun x y => A x (y+dy))) (pull dy dz f) := by
    simp only [fiveAt,RectProbe148.leg,pullTick,pullMake]
  change openFirstAt RectProbe148.detector false (pull dy dz
      (fiveAt (place dy dz RectProbe148.pickup) (links A) f)) ↔
    openFirstAt RectProbe148.pickup false (pull dy dz f) ∧ _
  rw [transform,RectProbe148.reads,signedReading A dy dz]

/-- The serial second pickup and second detector on the original trial. -/
theorem relocatedReads (A : ℤ → ℤ → ZMod 4) (f : JField) :
    openFirstAt ⟨2,-3,-2⟩ false (fiveAt ⟨2,-1,-3⟩ (links A) f) ↔
      openFirstAt ⟨2,-1,-3⟩ false f ∧ Rect616.vertical (links A) 2 (-2) 0 ≠ 0 := by
  rw [show (⟨2,-1,-3⟩ : V3) = place (-2) 0 RectProbe148.pickup by decide,
      show (⟨2,-3,-2⟩ : V3) = place (-2) 0 RectProbe148.detector by decide]
  exact reads A (-2) 0 f

end Seeker.Translate160
