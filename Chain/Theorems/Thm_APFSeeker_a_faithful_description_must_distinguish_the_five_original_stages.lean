/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_a_faithful_description_must_distinguish_the_five_original_stages
title: Every faithful description separates all five stages without a prescribed gate dictionary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original B01 class, original typed continuation words and the five-stage result.
statement: Recoverability of every admissible word is equivalent to no collision across the five stages. A faithful state map preserves the exact clock. No choice of gate labels enters.
-/
import Theorems.Thm_APFSeeker_the_original_profile_has_exactly_five_stages_per_knock

set_option autoImplicit false

namespace Seeker.Profile186
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)


open Seeker.Cells151 (residual)

/-- A fixed decoder exists precisely when equal codes have equal answers. -/
theorem factor {X Y : Type*} (code : ℕ → X) (out : ℕ → Y) :
    (∃ d : X → Y, ∀ t, d (code t) = out t) ↔
    ∀ i j, code i = code j → out i = out j := by
  classical
  constructor
  · rintro ⟨d,h⟩ i j e
    rw [← h i,← h j,e]
  · intro h
    refine ⟨fun x => if e : ∃ t, code t = x then out (Classical.choose e) else out 0,?_⟩
    intro i
    have hit : ∃ t, code t = code i := ⟨i,rfl⟩
    simp only [dif_pos hit]
    exact h _ _ (Classical.choose_spec hit)

/-- No specific member of the set of physical facts has to be selected.
    The questions are the installed continuations including their whole resource check. -/
theorem faithful {X : Type*} (C : NNReal) (k : Fin 2) (s : Room)
    (p : Phase) (hp : atPhase k s p) (fit : calibration gTwo keys ≤ cap C gTwo)
    (code : ℕ → X) :
    ((∃ d : X → Obj step resource calibration (cap C) gTwo,
      ∀ t, d (code t) = cls C (cut k s t)) ↔
      ∀ i j, code i = code j → min i 4 = min j 4) ∧
    ((∃ d : X → WordFrom Fr gTwo → Prop, ∀ t, d (code t) = residual C (cut k s t)) ↔
      ∀ i j, code i = code j → min i 4 = min j 4) := by
  constructor
  · rw [factor]
    exact ⟨fun h i j e => (five C k s p hp fit i j).1.mp (h i j e),
      fun h i j e => (five C k s p hp fit i j).1.mpr (h i j e)⟩
  · rw [factor]
    exact ⟨fun h i j e => (five C k s p hp fit i j).2.mp (h i j e),
      fun h i j e => (five C k s p hp fit i j).2.mpr (h i j e)⟩

/-- Encoding the actual object faithfully cannot introduce a hidden clock either.
    It suffices to have a left inverse on the reached classes. -/
theorem exactClock {X : Type*} (C : NNReal) (k : Fin 2) (s : Room)
    (p : Phase) (hp : atPhase k s p) (fit : calibration gTwo keys ≤ cap C gTwo)
    (enc : Obj step resource calibration (cap C) gTwo → X)
    (dec : X → Obj step resource calibration (cap C) gTwo)
    (back : ∀ t, dec (enc (cls C (cut k s t))) = cls C (cut k s t)) (i j : ℕ) :
    enc (cls C (cut k s i)) = enc (cls C (cut k s j)) ↔ min i 4 = min j 4 := by
  rw [← (five C k s p hp fit i j).1]
  refine ⟨fun e => ?_,congrArg enc⟩
  exact (back i).symm.trans ((congrArg dec e).trans (back j))

/-- If one native update is represented by one application of F, even the
    implementation's own first fixed point is forced. No network size is used. -/
theorem oneStep {X : Type*} (C : NNReal) (k : Fin 2) (s : Room)
    (p : Phase) (hp : atPhase k s p) (fit : calibration gTwo keys ≤ cap C gTwo)
    (enc : Obj step resource calibration (cap C) gTwo → X)
    (dec : X → Obj step resource calibration (cap C) gTwo)
    (back : ∀ t, dec (enc (cls C (cut k s t))) = cls C (cut k s t))
    (F : X → X) (next : ∀ t, F (enc (cls C (cut k s t))) = enc (cls C (cut k s (t+1))))
    (t : ℕ) : F (enc (cls C (cut k s t))) = enc (cls C (cut k s t)) ↔ 4 ≤ t := by
  rw [next,exactClock C k s p hp fit enc dec back]
  omega

end Seeker.Profile186
