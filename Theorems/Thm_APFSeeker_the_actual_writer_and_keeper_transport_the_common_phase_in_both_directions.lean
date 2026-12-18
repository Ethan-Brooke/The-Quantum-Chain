/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_the_actual_writer_and_keeper_transport_the_common_phase_in_both_directions
title: The full service and actual carrier are invariant under finite common turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: The full service and actual carrier are invariant under finite common turns. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_turn_moves_through_a_whole_execution_and_is_invisible_to_its_profile
import Theorems.Thm_APFSeeker_the_original_serving_member_and_carrier_survive_recombining_two_successful_rooms

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem motion (x : Room) (n : ℕ) :
    Match128.six (spin n x) = spin n (Match128.six x) := by
  have a := Run128.sixRun (spin n x)
  have b := move n Coupling.motion (Run128.sixRun x)
  exact (Pair083.reached83 _ a).symm.trans (Pair083.reached83 _ b)

theorem writing (x : Room) (n : ℕ)
    (h : step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x)) :
    step gTwo gTwo (TurnWriter.writer site) (Match128.six (spin n x)) (spin n (written x)) ∧
    written (spin n x) = spin n (written x) ∧ ready (spin n x) = spin n (ready x) := by
  have a : Executes step (.single (TurnWriter.writer site)) (Match128.six x) (written x) :=
    ⟨_,h,rfl⟩
  have b := move n _ a
  rw [← motion] at b
  obtain ⟨t,r,d⟩ := b
  change t = spin n (written x) at d
  subst t
  have e : written (spin n x) = spin n (written x) := r.2.symm
  exact ⟨r,e,congrArg ServingMotion.finish e⟩

theorem rotateLaunch (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (n : ℕ) (s : reaches C hr x) : reaches C hr (spin n x) := by
  obtain ⟨r,w,k⟩ := writing x n s.2.2.1
  apply certify C hc hr
  · rw [k]
    exact move n _ s.2.1.1
  · intro t ht
    rw [k,sameClass]
    exact s.2.1.2.1 t ht
  · rw [w]
    exact r
  · rw [w,sameClass]
    exact s.2.2.2

theorem unrotate (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (x : Room)
    (n : ℕ) (s : reaches C hr (spin n x)) : reaches C hr x := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [Nat.add_comm,add 1 n x] at s
    have a := rotateLaunch C hc hr _ 3 s
    rw [← add,show (3:ℕ)+1 = 4 from rfl,period] at a
    exact ih a

end Seeker.Cross261
