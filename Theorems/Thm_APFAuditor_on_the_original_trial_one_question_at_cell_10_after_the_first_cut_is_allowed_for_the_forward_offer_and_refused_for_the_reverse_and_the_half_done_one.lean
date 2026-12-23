/-
name: APFAuditor_on_the_original_trial_one_question_at_cell_10_after_the_first_cut_is_allowed_for_the_forward_offer_and_refused_for_the_reverse_and_the_half_done_one
title: On the original trial one question at cell 10 after the first cut is allowed for the forward offer and refused for the reverse and the half-done one
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 245, 21 December 2026, Closet auditor/245, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. read, initial: what the question asks, and the state it starts from.
 2. checked, original: on both named launches the forward offer allows it, the reverse and the half-done one refuse it, and the split one allows it when it is finished.
note: So the first cuts can be told apart at the original price. Nothing here says that the joint has to be asked. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheQuestionAtCell10AfterTheFirstCutOfThreeOffers
import Theorems.Thm_APFAuditor_two_comparisons_on_the_first_transfer_of_a_fixed_routing_make_it_the_whole_forward_quarter_and_one_transfer_is_then_the_first_calibrated_one
import Definitions.Def_APFAuditor_TheComparisonsOnFourGatesAfterTheFirstTransfer

set_option autoImplicit false

namespace Seeker.Auditor245

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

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

variable {y : Room}

open Cycle326 Contact326 Whole335 Actual335

open Pair339 Moves339 Flag321

open Moments340 Spread340 Clock341

open APFPaper5.K1

open Motion330 (Raw seen)

open Interface149 (Phase eight)

open SideAndRing (knock)

open Swap344

open Twin347 (outcome)

open Events347 (room word)

open Split347 (half stage)

open Native331 (rings)

theorem read (s t : Room) :
    Executes step ask s t ↔ (readAt s 1).2 0 = true ∧ t = s := by
  unfold ask
  rw [Cells151.readIff]
  rfl

theorem initial (p : paid C hr x w s) (l : signAt s 0 = base) :
    (readAt s 0).2 5 = true ∧ (readAt s 0).2 1 = false ∧ (readAt s 0).2 0 = false := by
  have a : seen (readAt s 0) = (false,false) := l
  obtain ⟨i,h⟩ := Motion330.state (readAt s 0) (p.2.2.1.2.2 0)
  rw [h] at a ⊢
  revert a
  fin_cases i <;> decide

theorem checked (p : paid C hr x w s) (l : signAt s 0 = base) (g : synced s) (k : Fin 2) :
    checks C hr x w s k := by
  obtain ⟨on,rev,mid⟩ := initial p l
  have t := (Both347.served p g k true).1
  have f := (Both347.served p g k false).1
  have m := (Paid347.midway p g k).1
  have d := (Paid347.served p g k).1
  have ok : (readAt (outcome true k s) 1).2 0 = true := by
    rw [Twin347.action p g]; exact on
  have no : (readAt (outcome false k s) 1).2 0 = false := by
    rw [Twin347.action p g]; exact rev
  have hm : (readAt (half k s) 1).2 0 = false := by
    rw [show readAt (half k s) 1 = _ from congrArg Prod.snd (Split347.halfway p g k).2]
    exact mid
  have hd : (readAt (Split347.doneAt k s) 1).2 0 = true := by
    rw [show readAt (Split347.doneAt k s) 1 = _ from congrArg Prod.snd (Split347.finish p g k).2,
        Orbit344.shift (readAt s 0) (p.2.2.1.2.2 0)]
    exact on
  refine ⟨appendPaid t _ ((read _ _).mpr ⟨ok,rfl⟩) t.2.2.1 (Cells151.cost (.inr 10)),
    f,?_,m,?_,appendPaid d _ ((read _ _).mpr ⟨hd,rfl⟩) d.2.2.1 (Cells151.cost (.inr 10)),
    (Paid347.served p g k).2.2.2.2.trans (Both347.alternatives p g k).1.symm⟩
  · intro z
    obtain ⟨⟨y,h⟩,_⟩ := ((Meet317.weaken f).2.2.2.2.2 ask).mp z
    exact Bool.false_ne_true (no.symm.trans ((read _ _).mp h).1)
  · intro z
    obtain ⟨⟨y,h⟩,_⟩ := (m.2.2.2.2.2 ask).mp z
    exact Bool.false_ne_true (hm.symm.trans ((read _ _).mp h).1)

theorem original (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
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
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      Result347.trial C hr x w s ∧ ∀ k, checks C hr x w s k := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,m⟩ := Result347.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,m,checked p l m.1⟩

end Seeker.Auditor245
