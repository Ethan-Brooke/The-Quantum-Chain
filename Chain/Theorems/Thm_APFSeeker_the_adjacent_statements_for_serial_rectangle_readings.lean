/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_adjacent_statements_for_serial_rectangle_readings
title: Adjacent in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Adjacent160.lean and its original source and build records.
statement: Establishes adjacent results for serial rectangle readings, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheAdjacentForSerialRectangleReadings

set_option autoImplicit false

namespace Seeker.Adjacent160

open APFOne.Quarter APFSib.Links APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFPaper6.TwoWaysGrid Seeker.Patterns139

open Seeker.Translate160 (fiveAt)

private theorem injLoc : Function.Injective loc := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ e
  simpa [loc,V3.mk.injEq] using e

private theorem locAhead (k : Fin 3) (p : V3) : loc (ahead k p) = ahead k (loc p) := by
  fin_cases k <;> simp [loc,ahead,V3.mk.injEq] <;> omega

private theorem locBehind (k : Fin 3) (p : V3) : loc (behind k p) = behind k (loc p) := by
  fin_cases k <;> simp [loc,behind,V3.mk.injEq] <;> omega

private theorem linkOn (A : ℤ → ℤ → ZMod 4) (k : Fin 3) (p : V3)
    (used : k ≠ 1 ∨ (1 ≤ p.x ∧ p.x ≤ 3)) :
    links (chart A) k p = links A k (loc p) := by
  rcases used with h | h
  · simp [links,h]
  · rcases p with ⟨x,y,z⟩
    change 1 ≤ x ∧ x ≤ 3 at h
    have three : x=1 ∨ x=2 ∨ x=3 := by omega
    rcases three with rfl|rfl|rfl <;> by_cases axis : k=1 <;>
      norm_num [links,loc,axis,primitive,chart,Finset.sum_range_succ]

private theorem step (A : ℤ → ℤ → ZMod 4) (k : Fin 3) (f g : JField) (p q : V3)
    (ok : k ≠ 1 ∨ 1 ≤ p.x ∧ p.x ≤ 3)
    (back : k ≠ 1 ∨ 1 ≤ (behind k p).x ∧ (behind k p).x ≤ 3)
    (left : f (behind k p) q = g (loc (behind k p)) q)
    (right : f (ahead k p) q = g (loc (ahead k p)) q) :
    tickFirstThrough k (links (chart A) k) f p q = tickFirstThrough k (links A k) g (loc p) q := by
  simp only [tickFirstThrough,tickThrough,←locBehind,←locAhead,
    linkOn A k p ok,linkOn A k (behind k p) back,left,right]

private theorem liftStep (A : ℤ → ℤ → ZMod 4) (k : Fin 3) (f g : JField)
    (P Q : ℤ → Prop) (h : agree f g P)
    (uses : ∀ p : V3, Q p.x → (k ≠ 1 ∨ 1 ≤ p.x ∧ p.x ≤ 3) ∧
      (k ≠ 1 ∨ 1 ≤ (behind k p).x ∧ (behind k p).x ≤ 3) ∧
      P (behind k p).x ∧ P (ahead k p).x) :
    agree (tickFirstThrough k (links (chart A) k) f) (tickFirstThrough k (links A k) g) Q := by
  intro p q member
  obtain ⟨a,b,c,d⟩ := uses p member
  exact step _ _ _ _ _ _ a b (h _ _ c) (h _ _ d)

private theorem legAt (A : ℤ → ℤ → ZMod 4) (f : JField) (q : V3) :
    RectProbe148.leg (links (chart A)) (pull f) RectProbe148.detector q =
    fiveAt (loc RectProbe148.pickup) (links A) f (loc RectProbe148.detector) q := by
  let all : ℤ → Prop := fun _ => True
  let near : ℤ → Prop := fun x => 1 ≤ x ∧ x ≤ 3
  let mid : ℤ → Prop := fun x => x=2
  have h0 : agree (madeFirstF RectProbe148.pickup false (pull f))
      (madeFirstF (loc RectProbe148.pickup) false f) all := by
    intro p q _
    simp [madeFirstF,pull,injLoc.eq_iff]
  have h1 := liftStep A 0 _ _ all all h0 (by simp [all])
  have h2 := liftStep A 1 _ _ all near h1 (by simp [all,near,behind])
  have h3 := liftStep A 2 _ _ near near h2 (by simp [near,behind,ahead])
  have h4 := liftStep A 0 _ _ near mid h3 (by simp [near,mid,behind,ahead]; omega)
  have h5 := liftStep A 1 _ _ mid mid h4 (by simp [mid,behind,ahead]; omega)
  exact h5 RectProbe148.detector q rfl

theorem signedReading (A : ℤ → ℤ → ZMod 4) :
    Rect616.vertical (links (chart A)) 2 0 0 = Rect616.vertical (links A) 4 (-4) 0 := by
  simp [Rect616.verticalSum,Rect616.xy,prescribed,chart]

theorem relocatedReads (A : ℤ → ℤ → ZMod 4) (f : JField) :
    openFirstAt ⟨4,-5,-4⟩ false (fiveAt ⟨4,-3,-5⟩ (links A) f) ↔
      openFirstAt ⟨4,-3,-5⟩ false f ∧ Rect616.vertical (links A) 4 (-4) 0 ≠ 0 := by
  have same : openFirstAt RectProbe148.detector false (RectProbe148.leg (links (chart A)) (pull f)) ↔
      openFirstAt (loc RectProbe148.detector) false (fiveAt (loc RectProbe148.pickup) (links A) f) := by
    simp only [openFirstAt,legAt]
  change openFirstAt (loc RectProbe148.detector) false (fiveAt (loc RectProbe148.pickup) _ _) ↔
      openFirstAt RectProbe148.pickup false (pull f) ∧ _
  rw [←same,RectProbe148.reads,signedReading]

end Seeker.Adjacent160
