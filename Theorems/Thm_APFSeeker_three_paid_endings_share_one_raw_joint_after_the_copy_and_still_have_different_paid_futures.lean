/-
name: APFSeeker_three_paid_endings_share_one_raw_joint_after_the_copy_and_still_have_different_paid_futures
title: Three paid endings share one raw joint after the copy and still have different paid futures
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 318 of the packet 350 to 353 (251 sources), Closet seeker/318/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. After the exchange and copy the three endings of Seeker 316 have one and the same raw joint. The kept one still has a different paid future
    from the other two, so no function of the raw joint gives the paid future of the endings.
 2. Before the copy, one knock and three knocks give opposite raw joints, and both the product reading and the conjugate one see the difference.
 3. On two single knocks, one on each ring, the same copy leaves a difference that one of two cells reads.
 Sources, in order: SeekerVoid318.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S318_TheEndingsAfterTheCopyAndTheirRawJoints
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316

namespace Seeker.Void318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem signTable (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Ending) (j : Fin 2) :
    signAt (out s i) j = (coarseLabel i, coarseLabel i) := by
  let z := out s i
  have h : paid C hr x (traceWord w s i) z := (paid_action hc p l r).1 i
  have cell (a : Fin 18) := (atCut h.1 h.2.1 (by rw [h.2.2.2.1]) a).1
  have e : (! (signAt z 1).1) = LawsOfForm.value (z.2.2 12) := by
    symm
    change (Seeker.Domain089.context89 z.2 1).2 2 =
      !(Seeker.Domain089.context89 z.2 1).2 3
    obtain ⟨k,hk⟩ := (Seeker.Reentry303.heldPhase _).mp (h.2.2.1.2.2 1)
    rw [hk]
    fin_cases k <;> rfl
  have fst : (! (signAt z 1).1) = true ↔ i ≠ .kept := by
    rw [e]
    exact (cell 12).symm.trans (alternative_pointer hc p l r i).2
  have snd : (signAt z 1).2 = true ↔ i = .kept :=
    (cell 17).symm.trans (protected_pointer hc p l r i).2
  have eq : signAt (out s i) j = signAt z 1 := by
    unfold z out coarseRoom signAt
    rw [(copied _).2.1 j,(copied _).2.1 1]
  rw [eq]
  generalize signAt z 1 = a at fst snd ⊢
  rcases a with ⟨u,v⟩
  cases i <;> cases u <;> cases v <;> simp_all [coarseLabel]

theorem raw (s : Room) : joint s.2 = rawOf (signAt s 0) (signAt s 1) := by
  rw [joint,parts,parts]
  rfl

theorem constantJoint (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    joint (out s i).2 = rawOf (true,true) (true,true) := by
  rw [raw,signTable hc p l r i 0,signTable hc p l r i 1]
  cases i <;> decide

theorem sameRawDifferentPaid (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    (∀ i, paid C hr x (traceWord w s i) (out s i)) ∧
    (∀ i, joint (out s i).2 = joint (out s .kept).2) ∧
    out s .oneKnock = out s .threeKnocks ∧
    (∀ i, remaining C x (traceWord w s i) ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (∀ i, remaining C x (traceWord w s i) ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) ∧
    ¬ ∃ f : JointM → (WordFrom Fr gTwo → Prop),
      ∀ i, f (joint (out s i).2) = remaining C x (traceWord w s i) := by
  have eq (i : Ending) := (constantJoint hc p l r i).trans (constantJoint hc p l r .kept).symm
  have yes (i : Ending) := (protected_pointer hc p l r i).2
  refine ⟨(paid_action hc p l r).1,eq,(raw_action s).2,yes,
    fun i => (alternative_pointer hc p l r i).2,?_⟩
  rintro ⟨f,h⟩
  have bad := (h .oneKnock).symm.trans ((congrArg f (eq .oneKnock)).trans (h .kept))
  have q := (yes .kept).mpr rfl
  exact (by decide : Ending.oneKnock ≠ .kept)
    ((yes .oneKnock).mp (Iff.of_eq (congrFun bad ⟨gTwo,cellTest90 17⟩) |>.mpr q))

/-- Directly adapting Meet317.reversal at the one-knock cut, using the
    already paid history to supply both held conditions. -/
theorem oppositeFine (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let a := joint (finish s .oneKnock).2
    let b := joint (finish s .threeKnocks).2
    b = -a ∧ a ≠ b ∧ productReading a ≠ productReading b ∧ conjReading a ≠ conjReading b := by
  let z := finish s .oneKnock
  have f := (readings hc p l r .oneKnock).1
  have h := f.2.2.1.2.2
  have ha := (turnPaid f 0).2.2.1.2.2
  have neg : joint (after 0 (after 0 z)).2 = -joint z.2 := by
    rw [raw,raw,signTurn (after 0 z) ha 0,signOther (after 0 z) 0 1 (by decide),
      signTurn z h 0,signOther z 0 1 (by decide)]
    generalize signAt z 0 = u
    generalize signAt z 1 = v
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have diff (u v : Signs) :
      let a := rawOf u v
      a ≠ -a ∧ productReading a ≠ productReading (-a) ∧
        conjReading a ≠ conjReading (-a) := by
    rcases u with ⟨a,b⟩
    rcases v with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have e : joint (finish s .threeKnocks).2 = -joint (finish s .oneKnock).2 := neg
  refine ⟨e,?_⟩
  rw [e,raw]
  exact diff _ _

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

theorem tellKnocks (p : paid C hr x w s) :
    (∀ i, paid C hr x (tested w i) (coarseRoom (after i s))) ∧
    (∃ j : Fin 18, (j = 13 ∨ j = 17) ∧
      ¬ (remaining C x (tested w 0) ⟨gTwo,cellTest90 j⟩ ↔
         remaining C x (tested w 1) ⟨gTwo,cellTest90 j⟩)) ∧
    remaining C x (tested w 0) ≠ remaining C x (tested w 1) := by
  have a (i : Fin 2) : paid C hr x (tested w i) (coarseRoom (after i s)) :=
    coarsePaid (turnPaid p i)
  have probe (i : Fin 2) (j : Fin 18) :=
    (atCut (a i).1 (a i).2.1 (by rw [(a i).2.2.2.1]) j).1
  have ret (z : Room) : signAt (coarseRoom z) 1 = signAt z 1 := by
    unfold coarseRoom signAt
    rw [(copied _).2.1 1,(Seeker.Frame194.swapCtx z).1]
  have first (i : Fin 2) : remaining C x (tested w i) ⟨gTwo,cellTest90 13⟩ ↔
      (signAt (after i s) 1).1 = true := by
    rw [← ret (after i s)]
    exact probe i 13
  have second (i : Fin 2) : remaining C x (tested w i) ⟨gTwo,cellTest90 17⟩ ↔
      (signAt (after i s) 1).2 = true := by
    rw [← ret (after i s)]
    exact probe i 17
  have e : ∃ j : Fin 18, (j = 13 ∨ j = 17) ∧
      ¬ (remaining C x (tested w 0) ⟨gTwo,cellTest90 j⟩ ↔
         remaining C x (tested w 1) ⟨gTwo,cellTest90 j⟩) := by
    by_cases b : (signAt s 1).1 = (signAt s 1).2
    · refine ⟨13,.inl rfl,?_⟩
      rw [first,first,signOther s 0 1 (by decide),signTurn s p.2.2.1.2.2 1]
      generalize signAt s 1 = u at b ⊢
      rcases u with ⟨m,n⟩
      cases m <;> cases n <;> first | decide | contradiction
    · refine ⟨17,.inr rfl,?_⟩
      rw [second,second,signOther s 0 1 (by decide),signTurn s p.2.2.1.2.2 1]
      generalize signAt s 1 = u at b ⊢
      rcases u with ⟨m,n⟩
      cases m <;> cases n <;> first | decide | contradiction
  refine ⟨a,e,?_⟩
  intro eq
  obtain ⟨j,_,diff⟩ := e
  exact diff (Iff.of_eq (congrFun eq ⟨gTwo,cellTest90 j⟩))

theorem namedVoid (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧

    (∀ i, paid C hr x (tested serveThenSettle89 i) (coarseRoom (after i (afterService89 named83)))) ∧
    remaining C x (tested serveThenSettle89 0) ≠ remaining C x (tested serveThenSettle89 1) ∧
    ∃ (extra : Offer) (s : Room),
      let v := serveThenSettle89.append extra
      let one := joint (finish s .oneKnock).2
      let three := joint (finish s .threeKnocks).2
      let u := traceWord v s
      paid C hr x v s ∧
      (three = -one ∧ one ≠ three ∧ productReading one ≠ productReading three ∧
        conjReading one ≠ conjReading three) ∧
      (∀ i, paid C hr x (u i) (out s i)) ∧
      (∀ i, joint (out s i).2 = joint (out s .kept).2) ∧
      out s .oneKnock = out s .threeKnocks ∧
      (∀ i, remaining C x (u i) ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
      (∀ i, remaining C x (u i) ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) ∧
      ¬ ∃ f : JointM → (WordFrom Fr gTwo → Prop),
        ∀ i, f (joint (out s i).2) = remaining C x (u i) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,(tellKnocks initial).1,(tellKnocks initial).2.2,
    extra,s,p,oppositeFine hc p l r,
    sameRawDifferentPaid hc p l r⟩

end Seeker.Void318
