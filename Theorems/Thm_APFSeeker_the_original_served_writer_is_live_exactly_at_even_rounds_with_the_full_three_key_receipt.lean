/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_original_served_writer_is_live_exactly_at_even_rounds_with_the_full_three_key_receipt
title: The original opposed recapture executes exactly at even depth with the entire prefix paid and the full family served
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: The original opposed recapture executes exactly at even depth with the entire prefix paid and the full family served. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheShiftedPairOfReadingsForTheFixedDiracRound
import Theorems.Thm_APFSeeker_the_native_home_gain_vanishes_exactly_at_odd_flight_lengths

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.CornerScalar (state joint num)
open APFPaper6.TwoWays (cmul)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.FlightSymbol (gain homeDiagonal)
open Seeker.Lineage092 (served92)
open Seeker.Orbit101 (writerRun101)
open APFOne.LoadedInlet (fly)

theorem captures (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : ℕ)
    (hm : m % 2 = 0) :
    Executes step old (endpoint m) (state (gain m) served) ∧
    Complete C hr b ((nextFront m).append old) (state (gain m) served) := by
  obtain ⟨_,whole,pre,_,_,_⟩ := intact C hc hr b m
  have hy : served ∈ served92 C hr (launch b) :=
    ⟨_,rfl,whole.2.1,whole.1,whole.2.2.1⟩
  have live : gain m ≠ (0,0) := by rw [Ne,Gain118.zeroIff,hm]; decide
  have r := writerRun101 C hr (launch b) served hy m (gain m) live (homeDiagonal m)
  exact ⟨r,Relay211.extend C hr b _ _ _ _ pre r oldPrice
    (preservesTask C hr (x := served) rfl rfl whole.2.2.1)⟩

theorem captureIff (m : ℕ) : (∃ z, Executes step old (endpoint m) z) ↔ m % 2 = 0 := by
  rw [old,runOne]
  change gainPair false (((fly^[m]) served.1.2) site site) ≠ zeroJ ↔ _
  rw [ground]
  have proj : gainPair false (((fly^[m]) impulse) site site) =
      joint (gain m) (gainPair false origin) := homeDiagonal m origin
  rw [proj]
  have h : (gain m ≠ (0,0)) ↔ m % 2 = 0 := by rw [Ne,Gain118.zeroIff]; omega
  rw [← h]
  simp [joint,num,cmul,zeroJ,origin,gainPair,Prod.ext_iff,Num4.ext_iff]
  omega
end

end Seeker.Scope214
