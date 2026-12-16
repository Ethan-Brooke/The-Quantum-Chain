/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_the_first_sparse_knock_is_excluded_even_for_an_arbitrary_length_native_replacement_word
title: No aligned native replacement reaches the sparse knock at the first nonempty encounter after launch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: No aligned native replacement reaches the sparse knock at the first nonempty encounter after launch. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_gate_read_and_the_local_joint_recover_the_sign_and_the_two_mirror_transforms_of_the_knock
import Theorems.Thm_APFSeeker_the_same_whole_local_joint_requires_opposite_signs_at_two_successive_positions_of_one_flight
import Theorems.Thm_APFSeeker_a_reached_field_agreeing_with_the_six_tick_flight_off_home_has_the_same_lower_home_entry
import Theorems.Thm_APFSeeker_the_anchored_cubic_knock_first_reaches_a_live_site_on_the_second_round

set_option autoImplicit false

namespace Seeker.Mark216
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
noncomputable section

theorem absent {L : ℕ} (h : 3 ≤ L) {F : JField} (f : form 0 F) :
    see F ≠ see (placedKnock (cube L) (endpoint 2).1.2) := by
  intro eq
  have s : stays (see F) := by rw [eq]; exact maskStays _ _
  have d := fromOriginal f s (by rw [eq]; exact cubeOff h (by decide))
  rw [eq, hit,homeTwo] at d
  norm_num [I_ne_zero] at d

theorem noReplacement {L : ℕ} (h : 3 ≤ L) (w : Word Fr gTwo gTwo) (y : Room)
    (e : Executes step w served y) :
    see y.1.2 ≠ see (placedKnock (cube L) (endpoint 2).1.2) :=
  absent h (Mirror209.along w e startForm)

theorem afterRead {L : ℕ} (h : 3 ≤ L) (a n : ℕ) (w : Word Fr gTwo gTwo) (y : Room)
    (e : Executes step w (room a n) y) :
    see y.1.2 ≠ see (placedKnock (cube L) (endpoint 2).1.2) := by
  have f : form 0 (room a n).1.2 := by
    rw [sameGrid]
    exact Mirror209.along _ (Orbit101.lapRun101 n served) startForm
  exact absent h (Mirror209.along w e f)

theorem encounter (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {L : ℕ} (h : 3 ≤ L) :
    ∃ a : Fin 4, atPhase 0 (startAt a.val) 0 ∧
    ∀ b : Bool,
    let w := path a.val 2
    let x := room a.val 2
    let v := offer (gateSeven x)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b w x ∧ Executes step v x x ∧ Complete C hr b (w.append v) x ∧
    see (placedKnock (cube L) (room a.val 1).1.2) = flight 1 ∧
    see x.1.2 site site = ((0,-16),(16,0)) ∧
    see (placedKnock (cube L) x.1.2) site site = ((-16*I,0),(0,16*I)) ∧
    (∀ u : Word Fr gTwo gTwo, ∀ y : Room, Executes step u x y →
      see y.1.2 ≠ see (placedKnock (cube L) x.1.2)) := by
  obtain ⟨a,init,cert⟩ := named216 C hc hr
  refine ⟨a,init,?_⟩
  intro b w x v
  obtain ⟨orig,bill,run,g,_,_,r,t,_⟩ := cert b 2
  refine ⟨orig,bill,run,r,t,?_⟩
  change x.1 = (endpoint 2).1 at g
  rw [sameGrid,g]
  exact ⟨miss h,homeTwo,hit _,fun u y e => afterRead h _ _ u y e⟩

end

end Seeker.Mark216
