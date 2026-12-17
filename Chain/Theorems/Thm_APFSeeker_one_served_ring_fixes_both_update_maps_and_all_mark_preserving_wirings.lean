/-
APF Foundation Ledger — private research, Seeker 187
name: APFSeeker_one_served_ring_fixes_both_update_maps_and_all_mark_preserving_wirings
title: The original paid continuation questions fix both actions under a common state bijection
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original clocked words, the pure input flip, the arbitrary-state correspondence and the source probes.
statement: A fixed query dictionary may inspect the input side. It still determines a single bijection if the input-only flip is represented as such. Reading each mark at one corresponding mark yields literal wiring recovery up to relabeling.
-/
import Theorems.Thm_APFSeeker_an_input_flip_preserves_every_gate_reading_on_the_complete_original_domain
import Theorems.Thm_APFSeeker_an_arbitrary_eight_bit_dictionary_for_all_settings_is_a_permutation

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

/-- The operational correspondence needed for the state-count argument.
    There is a fixed loading rule for each input, and the same test is decoded
    after a setting, a native input flip or a single tick. No wire map is supplied. -/
theorem whole (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (y : Ring)
    (w : Net 8) (code d : Bool → Gates → Gates)
    (now : ∀ a x i, d a (code a x) i = true ↔ accepts C b (load a x y) i)
    (flip : ∀ a x i, d (!a) (code a x) i = true ↔
        accepts C b ((load a x y).append (bare 0 0)) i)
    (afterTick : ∀ a x i, d a (APFSib.EightMarks.step w a (code a x)) i = true ↔
        accepts C b (once a x y) i) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (∀ a x, Complete C hr b (load a x y) (loaded a x y) ∧
      Complete C hr b ((load a x y).append (bare 0 0)) (cut 0 (loaded a x y) 0) ∧
      Complete C hr b (once a x y) (act (tick 0) (loaded a x y))) ∧
    ∃ f : Equiv.Perm Gates, (∀ a z, f z = d a z) ∧
      (∀ a x, code a x = f.symm x) ∧
      ∀ a z, f (APFSib.EightMarks.step w a z) = APFSib.EightMarks.step e4Net a (f z) := by
  obtain ⟨dict,start⟩ := common C hc hr b y code d now flip
  have same (a : Bool) : d false = d a := by cases a; exact rfl; exact dict
  have next (a : Bool) (x : Gates) :
      d false (APFSib.EightMarks.step w a (code a x)) = eightStep a x := by
    rw [same a]
    funext i
    exact Bool.eq_iff_iff.mpr ((afterTick a x i).trans ((trial C hc hr b a x y).2.2.2.2.2 i).2.1)
  obtain ⟨f,fd,back,conj⟩ := conjugate w code (d false) start next
  refine ⟨(HeldGrid138.named C hc hr b 0).1,?_,f,fun a z => (fd z).trans (congrFun (same a) z),
    back,conj⟩
  intro a x
  have run := trial C hc hr b a x y
  exact ⟨run.2.1,(flipTrial C hc hr b a x y).1,run.2.2.1⟩

/-- Stronger local conclusion if each named mark is represented at one fixed
    coordinate. Its address correspondence need not be assumed bijective. -/
theorem wiring (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (y : Ring)
    (w : Net 8) (code : Bool → Gates → Gates) (name : Fin 8 → Fin 8)
    (now : ∀ a x i, code a x (name i) = true ↔ accepts C b (load a x y) i)
    (afterTick : ∀ a x i, APFSib.EightMarks.step w a (code a x) (name i) = true ↔
        accepts C b (once a x y) i) :
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net) ∧ ∀ i, (w i).card = 2 := by
  apply individual w code name
  · exact fun a x i => Bool.eq_iff_iff.mpr
      ((now a x i).trans ((trial C hc hr b a x y).2.2.2.2.2 i).1)
  · exact fun a x i => Bool.eq_iff_iff.mpr
      ((afterTick a x i).trans ((trial C hc hr b a x y).2.2.2.2.2 i).2.1)

/-- The matching operational premise has a witness. -/
theorem installed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (y : Ring) :
    ∀ (a : Bool) (x : Gates) (i : Fin 8), (x i = true ↔ accepts C b (load a x y) i) ∧
      (x i = true ↔ accepts C b ((load a x y).append (bare 0 0)) i) ∧
      (APFSib.EightMarks.step e4Net a x i = true ↔ accepts C b (once a x y) i) := by
  intro a x i
  have q := (trial C hc hr b a x y).2.2.2.2.2 i
  rw [e4Net_step_is_eightStep]
  exact ⟨q.1.symm,((flipTrial C hc hr b a x y).2.2.2 i).1.symm,q.2.1.symm⟩

end Seeker.Arity187
