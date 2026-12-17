/-
APF Foundation Ledger — private research, Seeker 217A
name: APFSeeker_at_full_coverage_the_counted_knock_exchanges_the_two_weights_and_cannot_split_the_original_pair
title: At full coverage the counted knock exchanges the two weights and cannot split the original pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Hands 213, Mark 216.
statement: At full coverage the two spectral weights exchange on one stripe. The actual flat first row gives equality. No execution of the knock is presumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_actual_three_key_sign_read_and_one_mirror_pair_settle_the_sparse_application

set_option autoImplicit false

namespace Seeker.Share217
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
open Seeker.Mark216
noncomputable section

theorem exchange (a : Momentum) (F : Packet) (h : bounded F) (j : ℕ) (e : stripe j F) :
    weight (reading a (turnAt 0 1 F)) = weight (reading (shifted a) F) ∧
    weight (reading (shifted a) (turnAt 0 1 F)) = weight (reading a F) := by
  obtain ⟨u,v⟩ := Hands213.paired a F h j e 0 1
  rw [u,v]
  by_cases even : j % 2 = 0 <;>
    simp [Mark216.weight,couple,parityUnit,otherUnit,even,normSq_mul,add_comm]

theorem full (n : ℕ) :
    traveling (placedKnock (cube 1) (endpoint n).1.2) = turnAt 0 1 (actual true n) := by
  funext q
  unfold traveling
  rw [atMask,if_pos (by simp [cube])]
  rfl

theorem shareOne (n : ℕ) (a : Momentum) (ha : realFreq a) :
    let K := traveling (placedKnock (cube 1) (endpoint n).1.2)
    weight (reading a K) = weight (reading (shifted a) K) ∧
    weight (reading a K) = weight (reading a (actual true n)) := by
  dsimp only
  rw [full]
  obtain ⟨h,e⟩ := actualSpace true n
  obtain ⟨u,v⟩ := exchange a _ h n e
  have hb : realFreq (shifted a) := by
    simp [realFreq,shifted,ha.1,ha.2.1,ha.2.2]
  have eq : weight (reading a (actual true n)) = weight (reading (shifted a) (actual true n)) :=
    (Mark216.flat (anyRun _ (Orbit101.lapRun101 n served) base) ha hb).2
  rw [u,v,eq]
  exact ⟨rfl,rfl⟩

end

end Seeker.Share217
