/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_an_input_flip_preserves_every_gate_reading_on_the_complete_original_domain
title: An input change preserves every gate reading across the full paid setting domain
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The installed feedback of Split150, the literal zero-update prefix of Erase151 and the original one-step trial.
statement: Both external input values are available at a common ring state with unaltered second ring reading. All three offers use the same keys and keep the original full task.
-/
import Theorems.Thm_APFSeeker_the_served_first_ring_answers_every_single_update_query_for_three_keys

set_option autoImplicit false

namespace Seeker.Arity187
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
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)
open APFSib.EightMarks (cross valueOf step_relabel e4Net_step_is_eightStep)


open Seeker.Erase151 (bare)

theorem flipTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b a : Bool)
    (x : Gates) (y : Ring) :
    let z := cut 0 (loaded a x y) 0
    let w := (load a x y).append (bare 0 0)
    Complete C hr b w z ∧ context89 z.2 0 = (!a,x) ∧ context89 z.2 1 = y ∧
    ∀ i, (accepts C b w i ↔ x i = true) ∧
      (x i = true → Complete C hr b (offer w i).2 z) ∧ charge (offer w i).2 = keys := by
  have ok := (trial C hc hr b a x y).2.1
  have full := Profile186.unmonitored C hr b 0 _ _ ok (fun _ => rfl) 0
  have first : context89 (loaded a x y).2 0 = (a,x) := (decode94 _ _).1
  have read : context89 (cut 0 (loaded a x y) 0).2 0 = (!a,x) := by
    rw [Trace150.cut,Split150.feedbackReading,first]
  have second : context89 (cut 0 (loaded a x y) 0).2 1 = y := by
    exact (congrArg APFMark.Inside.readsCell
      (APFMark.Wired.the_first_feed_back_runs_the_first_part_and_leaves_the_second
        (loaded a x y).2).2).trans (decode94 _ _).2
  refine ⟨full,read,second,?_⟩
  intro i
  obtain ⟨yes,keeps,cost⟩ := Cells151.completeRead C hr b _ _ full (.inr (j 0 i))
  have gate : Cells151.bit (cut 0 (loaded a x y) 0) (.inr (j 0 i)) = x i :=
    (Timed150.rawGate 0 i _).trans (congrFun (congrArg Prod.snd read) i)
  rw [gate] at yes keeps
  exact ⟨(Profile186.reads C _ _).trans yes,keeps,cost⟩

/-- Recover a common decoder even when the offered decoder sees the current
    external input. The candidate's input flip must leave its internal state alone. -/
theorem common (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (y : Ring)
    (code d : Bool → Gates → Gates)
    (now : ∀ a x i, d a (code a x) i = true ↔ accepts C b (load a x y) i)
    (flip : ∀ a x i, d (!a) (code a x) i = true ↔
        accepts C b ((load a x y).append (bare 0 0)) i) :
    d false = d true ∧ ∀ a x, d false (code a x) = x := by
  have back (a : Bool) (x : Gates) : d a (code a x) = x := by
    funext i
    exact Bool.eq_iff_iff.mpr ((now a x i).trans ((trial C hc hr b a x y).2.2.2.2.2 i).1)
  have otherRead (x : Gates) : d true (code false x) = x := by
    funext i
    exact Bool.eq_iff_iff.mpr
      ((flip false x i).trans ((flipTrial C hc hr b false x y).2.2.2 i).1)
  have onto := Finite.surjective_of_injective
    (show Function.Injective (code false) from Function.LeftInverse.injective (back false))
  have e : d false = d true := by
    funext z
    obtain ⟨x,rfl⟩ := onto z
    exact (back false x).trans (otherRead x).symm
  refine ⟨e,?_⟩
  intro a
  cases a
  · exact back false
  · rw [e]
    exact back true

end Seeker.Arity187
