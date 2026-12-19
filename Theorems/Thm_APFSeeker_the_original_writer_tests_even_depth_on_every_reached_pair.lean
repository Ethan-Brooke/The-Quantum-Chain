/-
APF Foundation Ledger — private research, Seeker 290
name: APFSeeker_the_original_writer_tests_even_depth_on_every_reached_pair
title: The unchanged home service separates even from odd flight depth on every calibrated pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 102, 117–118, 278 and 289 and the original served pair on master e6e14ea4.
statement: The unchanged home service separates even from odd flight depth on every calibrated pair. Supplied original world. The flight acts on the supplied original field. No identification of this field with a single traveling way is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_old_three_keys_identify_two_more_laps_at_every_depth

set_option autoImplicit false

namespace Seeker.Flight290

open LawsOfForm APFPaper1.Continuation APFPaper6
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Contact (Memory)
open Seeker.Cells151 (residual residualIff)
open Seeker.Frame194
open Seeker.Reuse116
open Seeker.Radius102 (distinguish102 probeKey test elapsed)
open Seeker.Lineage092 (served92)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w v : LocalWord} {s z : Room}
variable {a d : Pair}

theorem reference (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (m : Memory) :
    flatFinish m ∈ served92 C hr (FirstPairRecord.start site b m) := by
  obtain ⟨_,_,ad,e,met,_⟩ := Service118.named118 C hc hr b false m
  exact ⟨_,rfl,ad,e,met⟩

theorem homeAnswer (hc : 1 ≤ C) (h : base C hr b w s a) (n : ℕ) :
    image C s n ⟨gTwo,reuse 0⟩ ↔ n % 2 = 0 := by
  rw [refImage h]
  have y := reference C hc hr b s.2
  have g : Seeker.FlightSymbol.gain (n+0+2) ≠ (0,0) ↔ n % 2 = 0 := by
    rw [ne_eq,Gain118.zeroIff]
    omega
  constructor
  · rintro ⟨⟨z,e⟩,_⟩
    obtain ⟨_,_,_,run,_⟩ := y
    exact g.mp (referenceLive run n 0 e)
  · intro f
    refine ⟨⟨_,referenceRun C hr y n 0 (g.mpr f)⟩,?_⟩
    change calibration gTwo (keys ∪ charge (reuse 0)) ≤ cap C gTwo
    rw [reusePrice,Finset.union_idempotent]
    exact price h.1

theorem parity (hc : 1 ≤ C) (h : base C hr b w s a) (n m : ℕ)
    (e : image C s n = image C s m) : n % 2 = m % 2 := by
  have f := (homeAnswer hc h n).symm.trans
    ((iff_of_eq (congrFun e _)).trans (homeAnswer hc h m))
  omega

theorem retry (hc : 1 ≤ C) (h : base C hr b w s a) (n : ℕ) :
    InClass C gTwo (launch b)
      ⟨gTwo,(w.append (laps101 n)).append sameWord.val.2⟩ ↔ n % 2 = 0 := by
  have j := reach h n
  have k := homeAnswer hc h n
  exact (j.1.2.2.2.2.2 (reuse 0)).trans k

end Seeker.Flight290
