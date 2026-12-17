/-
APF Foundation Ledger — private research, Seeker 223
name: APFSeeker_the_registered_turn_matches_either_home_and_the_extra_sign_is_chosen
title: Identical receiver and opposite source scores on two admitted histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, 146 registration, 222 sign test, TwoG and JointSheets.
statement: Identical receiver and opposite source scores on two admitted histories. The compensation is a chosen word.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_either_isolated_turn_gives_the_exact_same_two_gaussian_field
import Theorems.Thm_APFSeeker_the_same_compensated_word_runs_locally_only_at_its_registered_home

set_option autoImplicit false

namespace Seeker.Homes223

open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFMark.Inside (twoModulators sideAt)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFPaper6.TwoWaysGrid (pairF JField)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.TwoHomes145 (remote)
open Seeker.Split146 (whereAt endpoint spent)
open Seeker.Knock132 (afterMem nativeWord after)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFSib.JointSheets

open Seeker.Price086 (bill86)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    let x := FirstPairRecord.start site b named83
    (∀ a, ⟨gTwo,alignTwo C hr (whereAt a)⟩ ∈ actualJointTwo C hr (whereAt a)) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧ InClass C gTwo x sameWord.val ∧
    Executes step Coupling.trial x (flatFinish named83) ∧
    step gTwo gTwo (TurnWriter.writer site) (flatCut b named83) (flatWrite named83) ∧
    Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    Return.satisfies C hr (flatFinish named83) ∧
    charge Coupling.trial = keys ∧ (∀ ε, bill86 ε Coupling.trial = 3 * ε) := by
  intro x
  obtain ⟨_,membership,id,ad,run,_,_,write,_,carrier,keep,met,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  refine ⟨fun a => (soloTrial C hr a true).1,membership,id,ad,run,write,carrier,keep,met,
    Coupling.cost.2.1,?_⟩
  intro ε
  change ε * calibration gTwo (charge Coupling.trial) = 3 * ε
  rw [Coupling.cost.2.2,mul_comm]

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first a tag : Bool) :
    let x := FirstPairRecord.start site b named83
    let s := endpoint named83
    let z := turned tag (ready s)
    let w := route first a tag
    let v := tested first a tag
    Executes step (Intertwine146.history first []) x s ∧ full C hr s ∧
    Executes step setup s (ready s) ∧ full C hr (ready s) ∧
    Executes step (kick a tag) (ready s) z ∧ (∀ j, held (context89 z.2 j)) ∧
    z.1.2 = SourceJoin146.composite (l a tag) (r a tag) ∧
    (∀ p q, toJ (z.1.2 p q) =
      APFTwoG.TwoWays.pairOf (toN (left (l a tag) p)) (toN (right (r a tag) q))) ∧
    Executes step w x z ∧ full C hr z ∧ charge w = spent ∧
    (∀ ε, bill86 ε w = 6 * ε) ∧ (InClass C gTwo x ⟨gTwo,w⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ y, Executes step u z y) ∧ calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) ∧
    charge v = spent ∧ (∀ ε, bill86 ε v = 6 * ε) ∧
    (InClass C gTwo x ⟨gTwo,v⟩ ↔ tag = true ∧ 6 ≤ cap C gTwo) ∧
    (InClass C gTwo x ⟨gTwo,v⟩ →
      Executes step v x (Sheet222.seen z) ∧ full C hr (Sheet222.seen z) ∧
      ∀ {t : Ctx} (u : Word Fr gTwo t), InClass C gTwo x ⟨t,v.append u⟩ ↔
        (∃ y, Executes step u (Sheet222.seen z) y) ∧
        calibration gTwo (spent ∪ charge u) ≤ cap C gTwo) := by
  intro x s z w v
  obtain ⟨_,_,_,_,_,_,before,pair,task,spentEq,_⟩ :=
    SourceJoin146.original C hc hr b first named83 []
  have bit := (Split146.wayEntry named83 a true (whereAt a)).mpr ⟨rfl,rfl⟩
  obtain ⟨ran,met,paid,price,bound,future⟩ :=
    routeRun C hr first a tag x s before task spentEq bit
  refine ⟨before,task,(Held094.setMemory94 base base s).1,
    preserve C hr s (ready s) task rfl (fun _ => rfl),registered a tag _,
    (compensation tag _ baseHeld).1,product a tag (ready s) pair,
    onTwoG a tag (ready s) pair,ran,met,paid,price,bound,@future,
    detector C hr first a tag x s ran met paid⟩

theorem signChoice (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first a tag : Bool)
    (fits : 6 ≤ cap C gTwo) :
    let x := FirstPairRecord.start site b named83
    let z := turned tag (ready (endpoint named83))
    InClass C gTwo x ⟨gTwo,route first a tag⟩ ∧ Executes step (route first a tag) x z ∧
    (InClass C gTwo x ⟨gTwo,tested first a tag⟩ ↔ 0 < reading a tag) ↔
      tag = a := by
  intro x z
  obtain ⟨_,_,_,_,_,_,_,_,ran,_,_,_,ad,_,_,_,test,_⟩ := named C hc hr b first a tag
  rw [and_iff_right (ad.mpr fits),and_iff_right ran,test,and_iff_left fits,exactScore]
  cases a <;> cases tag <;> norm_num

/-- Even the whole reached room cannot identify the home read by the history.
The controlled comparison here varies the read, keeping the compensation fixed. -/
theorem noHomeDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b first tag : Bool)
    (fits : 6 ≤ cap C gTwo) :
    let x := FirstPairRecord.start site b named83
    ¬ ∃ D : Room → Prop, ∀ a y,
      InClass C gTwo x ⟨gTwo,route first a tag⟩ →
      Executes step (route first a tag) x y → (D y ↔ 0 < reading a tag) := by
  intro x
  rintro ⟨D,h⟩
  have same (a : Bool) : D (turned tag (ready (endpoint named83))) ↔ 0 < reading a tag := by
    obtain ⟨_,_,_,_,_,_,_,_,ran,_,_,_,ad,_⟩ := named C hc hr b first a tag
    exact h a _ (ad.mpr fits) ran
  have e := (same true).symm.trans (same false)
  rw [exactScore,exactScore] at e
  norm_num at e

end Seeker.Homes223
