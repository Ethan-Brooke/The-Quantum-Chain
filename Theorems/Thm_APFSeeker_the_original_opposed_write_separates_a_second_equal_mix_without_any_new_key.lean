/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_original_opposed_write_separates_a_second_equal_mix_without_any_new_key
title: The actual opposed writer separates a second equal site mixture with no fresh address
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The actual opposed writer separates a second equal site mixture with no fresh address. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_fresh_test_is_necessary_and_sufficient_to_break_a_three_key_comparison

set_option autoImplicit false
namespace Seeker.Profile210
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
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

theorem oldPrice : charge old ⊆ keys := by
  have h : keptFrag gTwo gTwo gTwo (writer site) ∪ charge (pKeepTwo site).val.2 = keys :=
    bill_at_every_phase 0 site
  change keptFrag gTwo gTwo gTwo (writer site) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Finset.Subset.trans Finset.subset_union_left h.subset

theorem rewrite : Executes step old served served := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · change gainPair false (served.1.2 site site) ≠ zeroJ
    rw [ground]
    simp [impulse,onlyAtJ,origin,gainPair,zeroJ]
  · change act (writer site) served = served
    symm
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change served.1.1 = Function.update served.1.1 (pairKey site) true
      funext r
      have h : served.1.1 (pairKey site) = true := by
        change decide (pairKey site = pairKey site) = true
        simp
      by_cases e : r = pairKey site
      · subst r; rw [Function.update_self,h]
      rw [Function.update_of_ne e]
    · change served.1.2 = madePairF site false served.1.2
      rw [ground]
      rfl

theorem oneSite (c d : ℤ) :
    (∃ z, Executes step old (signed c d served) z) ↔ c ≠ 0 := by
  rw [old,runOne]
  change gainPair false ((signed c d served).1.2 site site) ≠ zeroJ ↔ _
  simp [signed,replaceGrid,together,ground,field,joint,num,cmul,extra,nadd,cross,impulse,
    onlyAtJ,origin,gainPair,zeroJ]

theorem twice (c d : ℤ) :
    (∃ z, Executes step old (signed c d (signed c d served)) z) ↔ c*c ≠ d*d := by
  rw [old,runOne]
  change gainPair false ((signed c d (signed c d served)).1.2 site site) ≠ zeroJ ↔ _
  simp [signed,replaceGrid,together,ground,field,joint,num,cmul,extra,nadd,cross,impulse,
    onlyAtJ,origin,gainPair,zeroJ,coef,Coupling.height,site]
  constructor
  · intro a h
    exact a (by nlinarith) (by nlinarith)
  · intro h a _
    apply h
    nlinarith

theorem noDescent :
    inView (signed 1 1 served) served ∧
    ¬ inView (signed 1 1 (signed 1 1 served)) (signed 1 1 served) := by
  refine ⟨(compare 1 1 one_ne_zero).1,fun h => ?_⟩
  exact ((twice 1 1).mp ((h old oldPrice).1.mpr ((oneSite 1 1).mpr one_ne_zero))) rfl
end

end Seeker.Profile210
