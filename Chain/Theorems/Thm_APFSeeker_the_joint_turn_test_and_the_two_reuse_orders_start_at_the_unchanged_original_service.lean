/-
APF Foundation Ledger — private research, Seeker 235
name: APFSeeker_the_joint_turn_test_and_the_two_reuse_orders_start_at_the_unchanged_original_service
title: The original service supports the exact reuse criterion and both physical orders with full spent prefixes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 234.
statement: The original service supports the exact reuse criterion and both physical orders with full spent prefixes.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_second_recording_separates_two_histories_only_in_one_order_at_the_original_charge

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

/-- This converse chooses a mathematical dictionary on the image.
It does not install a new physical operation. -/
theorem canReuse {A : Type} {F : Signs → Signs → A} (g : exactFor F false) :
    ∃ e : A → Signs, ∀ a b c, F (e (F a b)) c = F a (e (F b c)) := by
  classical
  have existsCode (y : A) : ∃ u : Signs, ∀ a b, F a b = y → u = again false a b := by
    by_cases k : ∃ a b, F a b = y
    · obtain ⟨i,j,e⟩ := k
      refine ⟨again false i j,?_⟩
      intro a b h
      exact congrArg unpack ((g i j a b).mp (e.trans h.symm))
    · exact ⟨origin,fun a b h => (k ⟨a,b,h⟩).elim⟩
  choose e he using existsCode
  refine ⟨e,?_⟩
  intro a b c
  rw [he _ a b rfl,he _ b c rfl]
  exact (g _ _ _ _).mpr (ordinary a b c)

theorem equivalence {A : Type} {F : Signs → Signs → A}
    (h : stable F) (l : lost F) (s : seesHalf F) :
    diagonal F ↔ ∃ e : A → Signs, regroup F e := by
  constructor
  · intro d
    obtain ⟨e,k⟩ := canReuse ((classify h l).1 d)
    exact ⟨e,trueAlongWay k⟩
  · rintro ⟨e,k⟩
    exact fromTies h s k

theorem named235 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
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
    (∀ m left a b c, ∃ v t,
      process hr x (afterService89 named83) m left a b c v t) ∧
    (∀ m, regroup (result m) unpack ↔ share C hr x (result m)) ∧
    ∃ (v₁ v₂ w₁ w₂ : Word Fr gTwo gTwo) (t₁ t₂ z₁ z₂ : Room),
      process hr x (afterService89 named83) true true origin origin origin v₁ t₁ ∧
      process hr x (afterService89 named83) true true (spin origin) origin (spin origin) v₂ t₂ ∧
      process hr x (afterService89 named83) true false origin origin origin w₁ z₁ ∧
      process hr x (afterService89 named83) true false origin (spin origin) (spin origin) w₂ z₂ ∧
      (∀ (k : Ctx) (u : Word Fr gTwo k),
        InClass C gTwo x ⟨k,(v₁.append (recorder true)).append u⟩ ↔
        InClass C gTwo x ⟨k,(v₂.append (recorder true)).append u⟩) ∧
      paid C hr x (offered w₁ true) (readAt (finish true z₁)) ∧
      ¬ InClass C gTwo x ⟨gTwo,offered w₂ true⟩ ∧ charge (offered w₂ true) = keys := by
  intro x
  obtain ⟨a,c,d,e,f,g,h,i,j,_,_,p⟩ := launch C hc hr b
  refine ⟨a,c,d,e,f,g,h,i,j,p,?_,realize p,selected p,split p⟩
  intro A F hs hl hr'
  exact (equivalence hs hl hr').symm.trans ((onlyOne hs hl hr').symm.trans (reachedLaw p).symm)

end Seeker.Join235
