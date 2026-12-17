/-
APF Foundation Ledger — private research, Seeker 216
name: APFSeeker_one_gate_read_and_the_local_joint_recover_the_sign_and_the_two_mirror_transforms_of_the_knock
title: One restored gate offer supplies the phase needed to read every signed value and both coupled Fourier sums at all momenta
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original held ring 132 and 150, Seeker 213 and 215, Sib 510 and 523.
statement: One restored gate offer supplies the phase needed to read every signed value and both coupled Fourier sums at all momenta. The word schedule is chosen. A computed site operation has no execution claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_seventh_output_read_on_the_actual_flight_is_tested_and_the_complete_room_restored_for_the_old_price
import Theorems.Thm_APFSeeker_the_site_sign_and_the_knock_after_the_third_map_can_be_read_without_the_site_address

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

theorem rowEq (a n : ℕ) (u : Bool) : rowAt (room a n) u = actual u n := by
  unfold actual rowAt
  rw [sameGrid]
  rfl

theorem readSite (a : ℕ) (init : atPhase 0 (startAt a) 0)
    (n : ℕ) (b : Bool) (y : Room) (r : Executes step (offer b) (room a n) y)
    (u : Bool) (q : V3) :
    let v := rowAt y u q
    signedValue u b v = (signAt q : ℂ) • v ∧
    (v ≠ 0 → (signedValue u b v = v ↔ signAt q = 1)) ∧
    readKnock u b v = toC (siteKnock q (selectRow u (y.1.2 site q))) := by
  obtain ⟨e,rfl⟩ := (readBack a n b y).mp r
  have h : polar b * (-I)^n = parityUnit n := by rw [← e,phase a init n,gatePhase]
  dsimp only
  rw [rowEq,sameGrid]
  exact ⟨signedAt u n b h q,decode u b n h q,calculated u b n h q⟩

theorem readPair (a : ℕ) (init : atPhase 0 (startAt a) 0)
    (n : ℕ) (b : Bool) (y : Room) (r : Executes step (offer b) (room a n) y)
    (u : Bool) (p : Momentum) :
    let F := rowAt y u
    let K := fun q => readKnock u b (F q)
    reading p K = couple 0 1 (parityUnit n) (reading p F) (reading (shifted p) F) ∧
    reading (shifted p) K = couple 0 1 (otherUnit n) (reading (shifted p) F) (reading p F) := by
  obtain ⟨e,rfl⟩ := (readBack a n b y).mp r
  have h : polar b * (-I)^n = parityUnit n := by rw [← e,phase a init n,gatePhase]
  dsimp only
  rw [rowEq,wholePacket u b n h]
  exact paired p _ (actualSpace u n).1 n (actualSpace u n).2 0 1

theorem named216 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Fin 4, atPhase 0 (startAt a.val) 0 ∧
    ∀ (b : Bool) (n : ℕ),
    let w := path a.val n
    let x := room a.val n
    let v := offer (gateSeven x)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b w x ∧ x.1 = (endpoint n).1 ∧
    Executes step unitWord x (room a.val (n+1)) ∧
    (∀ s : Bool, InClass C gTwo (launch b) ⟨gTwo,w.append (offer s)⟩ ↔ gateSeven x = s) ∧
    Executes step v x x ∧ Complete C hr b (w.append v) x ∧
    (∀ (u : Bool) (q : V3), let z := rowAt x u q
      signedValue u (gateSeven x) z = (signAt q : ℂ) • z ∧
      (z ≠ 0 → (signedValue u (gateSeven x) z = z ↔ signAt q = 1)) ∧
      readKnock u (gateSeven x) z = toC (siteKnock q (selectRow u (x.1.2 site q)))) ∧
    (let y := Prepare150.reached 0 2 x
     y.1 = x.1 ∧ gateSeven y = !(gateSeven x) ∧
     Complete C hr b ((w.append (knocks 0 2)).append (offer (gateSeven y))) y) := by
  obtain ⟨a,h⟩ := (basePaid C hc hr false).2
  refine ⟨a,h,?_⟩
  intro b n w x v
  have r : Executes step v x x := (readBack a.val n (gateSeven x) x).2 ⟨rfl,rfl⟩
  obtain ⟨orig,fee,_⟩ := Return215.named215 C hc hr b
  exact ⟨orig,fee,history C hc hr b _ _,sameGrid _ _,(advanceWord _ _).1,
    fun s => (readTrial C hc hr b _ _ s).1,r,(readTrial C hc hr b a.val n false).2,
    readSite a.val h n _ _ r,(offset a.val h n).1,(offset a.val h n).2,
    (delayed C hc hr b a.val n).2⟩

end

end Seeker.Mark216
