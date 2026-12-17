/-
APF Foundation Ledger — private research, Seeker 211
name: APFSeeker_the_original_writer_recaptures_the_return_after_any_number_of_blocks
title: The twelve tick flight returns to the opposed writer and the served field is restored at gain four on every pass
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–210. Original APFOne fragment semantics.
statement: The twelve tick flight returns to the opposed writer and the served field is restored at gain four on every pass. Scope is the specified field readings in the original supplied world and the priced native words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoIntermediateSitesTheRemoteReturnAndTheRepeatedOriginalWord

set_option autoImplicit false
namespace Seeker.Relay211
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
noncomputable section

theorem home : twelve served.1.2 site site = joint (4,0) origin := by
  rw [ground]
  have h := Before117.fullColumn 4 origin site
  rw [Reuse116.smallGains.2.2.1] at h
  exact h

theorem shape (n : ℕ) : (held n).1.2 = seed (joint ((4:ℤ)^n,0) origin) := by
  change field _ served.1.2 = _
  rw [ground]
  funext p q
  by_cases h : p = site ∧ q = site
  · simp [seed,field,impulse,onlyAtJ,h]
  simp [seed,field,impulse,onlyAtJ,h,zeroJ,joint,num,cmul]

theorem initial : held 0 = served := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  rw [shape,ground]
  rfl

theorem nextReading (n : ℕ) :
    (room101 2 (room101 2 (held n))).1.2 site site = joint ((4:ℤ)^(n+1),0) origin := by
  rw [Orbit101.roomAdd101,held,Orbit101.roomScale101]
  change joint _ (twelve served.1.2 site site) = _
  rw [home]
  ext <;> simp only [joint,num,cmul,pow_succ] <;> ring

theorem recapture (n : ℕ) :
    Executes step Profile210.old (room101 2 (room101 2 (held n))) (held (n+1)) := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · change gainPair false ((room101 2 (room101 2 (held n))).1.2 site site) ≠ zeroJ
    rw [nextReading]
    simp [origin,joint,num,cmul,gainPair,zeroJ]
  · change act (writer site) _ = held (n+1)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change Function.update served.1.1 (pairKey site) true = served.1.1
      have h : served.1.1 (pairKey site) = true := by
        change decide (pairKey site = pairKey site) = true
        simp
      exact Function.update_eq_self_iff.mpr h.symm
    · change onlyAtJ site site (gainPair false ((room101 2 (room101 2 (held n))).1.2 site site)) = _
      rw [nextReading,shape]
      unfold seed
      congr 1

theorem cycles (n : ℕ) : Executes step (repeatWord n) served (held n) ∧
    charge (repeatWord n) ⊆ keys := by
  induction n with
  | zero => exact ⟨initial.symm,Finset.empty_subset _⟩
  | succ n ih =>
    constructor
    · refine (executes_append step _ _ _ _).mpr ⟨_,ih.1,?_⟩
      refine (executes_append step _ _ _ _).mpr ⟨_,lapRun101 2 _,?_⟩
      exact (executes_append step _ _ _ _).mpr ⟨_,lapRun101 2 _,recapture n⟩
    · rw [repeatWord,charge_append,cycleWord,charge_append,charge_append,outbound,
        lapCharge101,Finset.empty_union,Finset.empty_union]
      exact Finset.union_subset ih.2 Profile210.oldPrice
end

end Seeker.Relay211
