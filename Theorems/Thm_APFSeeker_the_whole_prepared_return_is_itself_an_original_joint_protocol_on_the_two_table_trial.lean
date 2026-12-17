/-
APF Foundation Ledger — private research, Seeker 229
name: APFSeeker_the_whole_prepared_return_is_itself_an_original_joint_protocol_on_the_two_table_trial
title: The complete prepared word has the required grid and marks syntax and is admitted in the original joint class on either linked product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 564 section 3, Derivation.sameWord, SignRequirement.all_families and Seeker 227.
statement: The complete prepared word has the required grid and marks syntax and is admitted in the original joint class on either linked product. Initial tables and word choices are supplied.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_serving_word_returns_both_product_starts_to_the_same_tube_singlet

set_option autoImplicit false

namespace Seeker.Return229

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FirstPairRecord (start rawJoint target)
open APFOne.TicksBeforePair (site)
open APFOne.TurnWriter (writer writeServe)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Price086 (bill86)
open Seeker.Coupling (trial motion cutQ twiceQ)
open Seeker.Derivation (sameWord)
open Seeker.Tube038 (seat T)
open APFPaper6.TwoWaysGrid (JField zeroJ gainPair onlyAtJ tiedAt)
open APFPaper6.TwoWays (Joint2 singlet)
open APFSib.Links (tickFirstThrough tickSecondThrough)
open APFOne.TurnWriter (pairKey)
open APFMark.Inside (twoModulators)
open Seeker.Return227
open Seeker.Derivation (met family qJoint qt carry)

theorem syntaxOfWhole : (⟨gTwo,whole⟩ : WordFrom Fr gTwo) ∈ protocols gTwo := by
  let first : Word TiedGrid.Fr (0,0) (0,0) :=
    .cons (.tick1 (0,0)) (.cons (.tick1 (1,0)) (.cons (.tick1 (2,0)) (.nil _)))
  let grid : Word TiedGrid.Fr (0,0) (0,0) :=
    .cons (.mkPair (0,0) site false) ((first.append first).append
      ((Derivation.block.append Derivation.block).append
        (.cons (.mkPair (0,0) site false) (TiedGrid.pKeep site).val.2)))
  refine ⟨⟨(0,0),grid⟩,?_,(APFMark.Words.pOf twoModulators
    (APFMark.Inside.marksAt twoModulators Finset.univ)).val,Subtype.property _,rfl⟩
  intro r hr
  change r ∈ ({pairKey site} : Finset _) ∪
    (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪
    (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ (∅ ∪ ({pairKey site} ∪ ({pairKey site} ∪ ∅)))))))))))))) at hr
  have key : r = pairKey site := by simpa using hr
  exact ⟨Sum.inr (site,false),key⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (hq : RespectsQ C) :
    ∃ p : Pr gTwo, p.val = ⟨gTwo,whole⟩ ∧
      (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
      p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
      p ∈ qJoint C hq (family C hr hq) ∧
      resource gTwo p.val = keys ∧ calibration gTwo (resource gTwo p.val) = 3 ∧
      (∀ ε, bill86 ε whole = 3 * ε) ∧
      Return.cls C (written named83) = (alignTwo C hr site).carrier ∧
      Return.satisfies C hr (finish named83) ∧ met C hr hq (seat T (finish named83)) ∧
      ∀ b, Executes stepQO whole (initial b named83) (seat T (finish named83)) ∧
        InClassQO C gTwo (initial b named83) p.val ∧
        ∀ {h : Ctx} (v : Word Fr gTwo h),
          InClassQO C gTwo (initial b named83) ⟨h,whole.append v⟩ ↔
          (∃ y, Executes stepQO v (seat T (finish named83)) y) ∧
          calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  let p : Pr gTwo := ⟨⟨gTwo,whole⟩,syntaxOfWhole⟩
  have r : resource gTwo p.val = keys := charges.2.2
  have full : p ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried :=
    (SignRequirement.all_families C hr p r _).mpr (Finset.Subset.refl _)
  have tasks := questions C hc hr hq named83
  refine ⟨p,rfl,Set.mem_singleton _,full,?_,r,price.1,price.2.1,(carrier C named83).1,
    tasks.2.1,tasks.2.2,fun b => ⟨run b named83,account C hc _ (run b named83) charges.2.2⟩⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
  have e : renameQ gTwo (qt C hq (carry C hr hq u)) = Retarget.tasks C hr gTwo u := by
    simp [carry]
  obtain ⟨s,a,b,c⟩ := full _ hu
  refine ⟨s,a,?_,?_⟩
  · change suff gTwo p s (renameQ gTwo (qt C hq (carry C hr hq u)))
    rw [e]; exact b
  · change usesActual gTwo p (renameQ gTwo (qt C hq (carry C hr hq u))) s
    rw [e]; exact c

end Seeker.Return229
