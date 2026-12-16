/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_old_center_and_the_other_sites_reinforce_while_two_live_inputs_cancel_in_the_neighboring_entry
title: At every next station both rows receive two positive multiples of a common vector while the tested entry receives exact opposites
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: At every next station both rows receive two positive multiples of a common vector while the tested entry receives exact opposites. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_on_each_original_uncaptured_trial_the_rest_of_the_wave_contributes_at_every_next_station
import Theorems.Thm_APFSeeker_each_station_has_a_dark_arrival_and_two_six_key_positive_trials

set_option autoImplicit false
namespace Seeker.Relay212
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem inPhase (u : Bool) (k : ℕ) :
    let p := 2 * magnitudeHalf k
    let q := magnitudeHalf (k+1) - p
    let v := (2 * I^(k+2)) • axis (k+1) (loadRow u)
    0 < p ∧ 0 < q ∧ v ≠ 0 ∧
    advanceSix k (atStation u k) = (p:ℂ) • v ∧
    advanceSix k (elsewhere u k) = (q:ℂ) • v ∧
    fromRow u (k+1) (station (k+1)) = ((p+q:ℕ):ℂ) • v ∧
    p^2 + q^2 < (p+q)^2 := by
  let p := 2 * magnitudeHalf k
  let q := magnitudeHalf (k+1) - p
  have hp : 0 < p := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have hq : 0 < q := Nat.sub_pos_of_lt (growth k)
  have eq : p + q = magnitudeHalf (k+1) := Nat.add_sub_of_le (growth k).le
  have first : 2 * I * strength k = (p:ℂ) * (2 * I^(k+2)) := by
    rw [signedWeight,pow_succ I (k+1)]
    simp only [p,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have last : strength (k+1) = ((p+q:ℕ):ℂ) * (2 * I^(k+2)) := by
    rw [signedWeight,eq,mul_comm (2 * I^(k+1+1))]
  dsimp only
  refine ⟨hp,hq,smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ I_ne_zero))
    (alive u (k+1)),?_,?_,?_,?_⟩
  · rw [fromOne,first,mul_smul]
  · rw [fromRest,first,last,Nat.cast_add,add_mul,add_sub_cancel_left,mul_smul]
  · rw [allAt,last,mul_smul]
  · change p^2 + q^2 < (p+q)^2
    nlinarith [Nat.mul_pos hp hq]

theorem together (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : ℕ) :
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront (index k)) (land k) ∧
    nextFront (index (k+1)) = (nextFront (index k)).append Relay211.outbound ∧
    Executes step Relay211.outbound (land k) (land (k+1)) ∧
    Complete C hr b (nextFront (index (k+1))) (land (k+1)) ∧
    (∀ u, ∃ (p q : ℕ) (v : C2), 0 < p ∧ 0 < q ∧ v ≠ 0 ∧
      advanceSix k (atStation u k) = (p:ℂ) • v ∧
      advanceSix k (elsewhere u k) = (q:ℂ) • v ∧
      fromRow u (k+1) (station (k+1)) = ((p+q:ℕ):ℂ) • v ∧
      p^2 + q^2 < (p+q)^2) ∧
    entry (k+1) (land (k+1)) = 0 ∧
    (parts (k+1)).1 = signal (k+1) ∧ I * (parts (k+1)).2 = -signal (k+1) ∧
    signal (k+1) ≠ 0 ∧
    ¬ InClass C gTwo (launch b) ⟨gTwo,(nextFront (index (k+1))).append (test (k+1))⟩ ∧
    ∀ s, Relay211.priced C hr b ((runFiltered (k+1) s).append (test (k+1)))
      (detected (k+1) (arrived (k+1) s))
      (insert (filterKey (k+1) s) (insert (rowKey (k+1)) (insert (probeKey (k+1)) keys))) 6 := by
  obtain ⟨a,h,f,e,w,_,d,_⟩ := unbroken C hc hr b k
  obtain ⟨_,_,_,_,z,t,m⟩ := named C hc hr b (k+1)
  obtain ⟨r,l,j⟩ := opposite (k+1)
  exact ⟨a,h,f,e,w,d,fun u => ⟨_,_,_,inPhase u k⟩,z,r,l,j,t,fun s => (m s).2.2.2⟩
end

end Seeker.Relay212
