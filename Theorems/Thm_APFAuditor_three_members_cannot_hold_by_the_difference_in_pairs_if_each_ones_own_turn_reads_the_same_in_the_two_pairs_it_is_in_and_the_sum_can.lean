/-
name: APFAuditor_three_members_cannot_hold_by_the_difference_in_pairs_if_each_ones_own_turn_reads_the_same_in_the_two_pairs_it_is_in_and_the_sum_can
title: Three members cannot hold by the difference in pairs if each one's own turn reads the same in the two pairs it is in, and the sum can
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 241, 21 December 2026, Closet auditor/241, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. obstruction, recode, noExtension: three pair answers of the mirrored kind cannot agree on what one member's own turn reads, even after any faithful renaming of each, and are not the restrictions of one answer of three.
 2. ofClasses, plusSeams, named: on both original launches the mirrored paid table is such, and the table of the sum agrees on all three seams.
note: Only one member is turned in each comparison. That a member's own turn reads the same in two pairs is a premise. Three separate trials that do not share it remain possible. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ThreePairAnswersThatShareWhatOneMembersOwnTurnReads
import Theorems.Thm_APFSeeker_an_answer_of_two_held_rings_that_settles_by_five_updates_and_loses_one_distinction_has_just_the_product_classes_and_six_updates_allow_the_reflected_part_1
import Theorems.Thm_APFSeeker_an_answer_of_two_held_rings_that_settles_by_five_updates_and_loses_one_distinction_has_just_the_product_classes_and_six_updates_allow_the_reflected_part_2
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_1
import Definitions.Def_APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_2

set_option autoImplicit false

namespace Seeker.Join241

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

open Deadline343 Receiver343 Loss343 Trials343

open Cut339

open Result343 (sameAnswers achieved)

variable {Y : Type*}

theorem obstruction {AB BC CA : Pattern → Y}
    (a : reflectedTests AB) (b : reflectedTests BC) (c : reflectedTests CA) :
    ¬ seams AB BC CA := by
  rintro ⟨u,v,z⟩
  exact a.2.2 (a.1.trans (u.trans (b.2.1.trans (v.trans (c.1.trans z)))))

theorem recode {R : Pattern → Y} (h : reflectedTests R) : noJoin R := by
  intro Z A B D a b d
  have transfer (L : Y → Z) (i : Function.Injective L) : reflectedTests (L ∘ R) :=
    ⟨congrArg L h.1,congrArg L h.2.1,fun e => h.2.2 (i e)⟩
  exact obstruction (transfer A a) (transfer B b) (transfer D d)

/-- The common answer on axes is an extra condition. This statement
    does not require a three-body experiment or a joint tensor space. -/
theorem noExtension {K : Signs → Signs → Signs → Y}
    (a : reflectedTests (fun p => K p.1 p.2 base))
    (b : reflectedTests (fun p => K base p.1 p.2))
    (c : reflectedTests (fun p => K p.2 base p.1)) : False :=
  obstruction a b c ⟨rfl,rfl,rfl⟩

theorem ofClasses (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    {V : Family} (e : sameAnswers C x V (issued false w)) :
    reflectedTests (response C x V) := by
  have t (a d : Pattern) := (e a d).trans (Cut339.full p f b false a d).1
  exact ⟨(t _ _).mpr (by decide),(t _ _).mpr (by decide),
    fun h => (by decide : image false (one,base) ≠ image false (three,base))
      ((t _ _).mp h)⟩

theorem plusSeams (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    let R := response C x (issued true w)
    seams R R R ∧ R (one,base) ≠ R (three,base) := by
  intro R
  have t (a d : Pattern) := (Cut339.full p f b true a d).1
  exact ⟨⟨(t _ _).mpr (by decide),(t _ _).mpr (by decide),(t _ _).mpr (by decide)⟩,
    fun h => (by decide : image true (one,base) ≠ image true (three,base))
      ((t _ _).mp h)⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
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
      Result343.trial C hr x w s ∧ check C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_,tr⟩ := Result343.named C hc b
  obtain ⟨u,j⟩ := plusSeams p l r
  obtain ⟨_,_,_,_,ach,links,_⟩ := tr
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,Result343.compare p l r,
    fun c z => (Cut339.finish p l r c z).1,u,j,
    recode (ofClasses p l r (fun _ _ => Iff.rfl)),ach,recode (ofClasses p l r links)⟩

end Seeker.Join241
