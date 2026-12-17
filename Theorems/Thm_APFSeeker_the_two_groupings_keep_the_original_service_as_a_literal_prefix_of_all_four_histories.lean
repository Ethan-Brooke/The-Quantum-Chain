/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_two_groupings_keep_the_original_service_as_a_literal_prefix_of_all_four_histories
title: The named writer and keeper precede every comparison with the complete three-address resource union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: The named writer and keeper precede every comparison with the complete three-address resource union.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_every_two_stage_test_explicitly_extends_the_same_executed_word

set_option autoImplicit false

namespace Seeker.Join235

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234

theorem namedPrefix235 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    (∀ (A : Type) (F : Signs → Signs → A), stable F → lost F → seesHalf F →
      ((∃ e : A → Signs, regroup F e) ↔ share C hr x F)) ∧
    (∀ (A : Type) (F : Signs → Signs → A) (e : A → Signs),
      stable F → lost F → seesHalf F → regroup F e →
      ∀ (v : Word Fr gTwo gTwo) (t : Room), paid C hr x (serveThenSettle89.append v) t →
        paid C hr x ((serveThenSettle89.append v).append both) (together t) ∧
          onPair F (together t) ≠ onPair F t) ∧
    (∀ m left a b c, ∃ v t,
      process hr x (afterService89 named83) m left a b c (serveThenSettle89.append v) t) ∧
    (∀ m, regroup (result m) unpack ↔ share C hr x (result m)) ∧
    ∃ (v₁ v₂ w₁ w₂ : Word Fr gTwo gTwo) (t₁ t₂ z₁ z₂ : Room),
      process hr x (afterService89 named83) true true origin origin origin (serveThenSettle89.append v₁) t₁ ∧
      process hr x (afterService89 named83) true true (spin origin) origin (spin origin) (serveThenSettle89.append v₂) t₂ ∧
      process hr x (afterService89 named83) true false origin origin origin (serveThenSettle89.append w₁) z₁ ∧
      process hr x (afterService89 named83) true false origin (spin origin) (spin origin) (serveThenSettle89.append w₂) z₂ ∧
      (∀ (k : Ctx) (u : Word Fr gTwo k),
        InClass C gTwo x ⟨k,((serveThenSettle89.append v₁).append (recorder true)).append u⟩ ↔
        InClass C gTwo x ⟨k,((serveThenSettle89.append v₂).append (recorder true)).append u⟩) ∧
      paid C hr x (offered (serveThenSettle89.append w₁) true) (readAt (finish true z₁)) ∧
      ¬ InClass C gTwo x ⟨gTwo,offered (serveThenSettle89.append w₂) true⟩ ∧ charge (offered (serveThenSettle89.append w₂) true) = keys := by
  intro x
  obtain ⟨a,c,d,e,f,g,h,i,j,p,iff,_,whichHere,_⟩ := named235 C hc hr b
  refine ⟨a,c,d,e,f,g,h,i,j,p,iff,?_,afterPrefix p,whichHere,?_⟩
  · intro A F E hs hl hr' ht v t q
    exact (onPaidInputs p hs hl hr' ht).2.2 _ t q
  obtain ⟨v₁,t₁,l⟩ := afterPrefix p true true origin origin origin
  obtain ⟨v₂,t₂,n⟩ := afterPrefix p true true (spin origin) origin (spin origin)
  obtain ⟨w₁,z₁,r⟩ := afterPrefix p true false origin origin origin
  obtain ⟨w₂,z₂,t⟩ := afterPrefix p true false origin (spin origin) (spin origin)
  obtain ⟨f,g,h,k,_⟩ := exactValues
  refine ⟨v₁,v₂,w₁,w₂,t₁,t₂,z₁,z₂,l,n,r,t,(allNext l n).mpr (f.trans g.symm),
    (testSecond r).2.2 ?_,?_,(testSecond t).2.1⟩
  · rw [h]
    decide
  · rw [(testSecond t).1,k]
    decide

end Seeker.Join235
