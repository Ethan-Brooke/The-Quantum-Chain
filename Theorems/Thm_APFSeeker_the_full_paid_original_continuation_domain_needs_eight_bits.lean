/-
APF Foundation Ledger — private research, Seeker 186
name: APFSeeker_the_full_paid_original_continuation_domain_needs_eight_bits
title: The full paid continuation domain requires eight bits at one ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original setting wire of Held094 in compact 097, actual cell tests of Cells151 and the same original B06 launch.
statement: Fix the input and the other ring. The complete service admits 256 separately offered settings. Any encoding answering the original continuation questions on these settings needs at least eight Boolean coordinates. This includes off-held interventions.
-/
import Theorems.Thm_APFSeeker_the_whole_original_B01_word_forces_the_binary_eight_clock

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


open Seeker.Held094 (memory94 setWord94 setMemory94 decode94)
open Seeker.Cells151 (residual readCell)

/-- The original setting wire leaves the grid untouched and makes both listed marks true. -/
theorem loadedTask (C : NNReal) (hr : Respects C) (s : Room)
    (task : satisfies C hr s) (x y : APFPaper5.K1.SideAndRing.St) :
    satisfies C hr (s.1,memory94 x y) := by
  intro t ht
  have old := task t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at old
  change d.val (s.1,memory94 x y) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    rfl

/-- The controls come after the unchanged designated service. A failed positive
    question does not produce a second record. Each successful one keeps the room. -/
theorem settings (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool)
    (y : APFPaper5.K1.SideAndRing.St) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∀ x : Fin 8 → Bool,
      let z : Room := (home.1,memory94 (a,x) y)
      let w := (startLeg 0 0).append (setWord94 (a,x) y)
      Complete C hr b w z ∧ context89 z.2 0 = (a,x) ∧ context89 z.2 1 = y ∧
      ∀ g, let u := readCell (.inr (j 0 g))
           (InClass C gTwo (launch b) ⟨gTwo,w.append u⟩ ↔ x g = true) ∧
           (x g = true → Complete C hr b (w.append u) z) ∧
           charge (w.append u) = keys := by
  refine ⟨(HeldGrid138.named C hc hr b 0).1,?_⟩
  intro x
  have prep := beforeTests C hc hr b 0 0
  obtain ⟨go,cost⟩ := setMemory94 (a,x) y home
  have done := addRun C hr b _ _ home _ prep go cost (loadedTask C hr home prep.2.2.1 _ _)
  have first : context89 (memory94 (a,x) y) 0 = (a,x) := (decode94 _ _).1
  refine ⟨done,first,(decode94 _ _).2,?_⟩
  intro g
  have answer := Cells151.completeRead C hr b _ _ done (.inr (j 0 g))
  have bit : Cells151.bit (home.1,memory94 (a,x) y) (.inr (j 0 g)) = x g :=
    (Timed150.rawGate 0 g _).trans (congrFun (congrArg Prod.snd first) g)
  rw [bit] at answer
  exact answer

/-- Lower bound from admission alone. Only the state of this fixed-background
    slice is represented. An independent history label would be additional data. -/
theorem width (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool)
    (y : APFPaper5.K1.SideAndRing.St) (n : ℕ)
    (encode : (Fin 8 → Bool) → Fin n → Bool)
    (read : (Fin n → Bool) → Fin 8 → Prop)
    (correct : ∀ x g, read (encode x) g ↔
      profileReading step resource calibration (cap C) gTwo
        ⟨gTwo,((startLeg 0 0).append (setWord94 (a,x) y)).append
          (readCell (.inr (j 0 g)))⟩ (cls C (launch b)) = true) :
    8 ≤ n := by
  have done := (settings C hc hr b a y).2
  have truth (x : Fin 8 → Bool) (g : Fin 8) : read (encode x) g ↔ x g = true := by
    rw [correct,reads]
    exact ((done x).2.2.2 g).1
  have inj : Function.Injective encode := by
    intro x z eq
    funext g
    have same : x g = true ↔ z g = true := by rw [← truth,← truth,eq]
    exact Bool.eq_iff_iff.mpr same
  have size := Fintype.card_le_of_injective encode inj
  have bound : (2 : ℕ)^8 ≤ 2^n := by simpa [Fintype.card_fun] using size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp bound

end Seeker.Profile186
