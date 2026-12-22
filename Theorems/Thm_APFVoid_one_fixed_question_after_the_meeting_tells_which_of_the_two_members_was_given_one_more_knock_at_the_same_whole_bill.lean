/-
name: APFVoid_one_fixed_question_after_the_meeting_tells_which_of_the_two_members_was_given_one_more_knock_at_the_same_whole_bill
title: One fixed question after the meeting tells which of the two members was given one more knock, at the same whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. valueZ, sourceTurns: the coordinate label is the agreement bit of the coordinate member; one more knock of that member turns it over, and a knock of
    the other leaves it.
 2. control: with the same detector, meeting and question, the question is allowed for one of the two sources and not for the other. Both runs are paid
    and closed at three epsilon, and score two together over the settings.
 3. service: the existing service's joint is registered, and its first write is the class it names.
note: Void: registration of the existing service is not registration of a longer word. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCoordinateLabelTheWordThatWritesThePairAndTheOneFixedQuestion
import Theorems.Thm_APFVoid_from_either_original_launch_the_pair_of_labels_is_written_copied_and_read_back_at_three_epsilon_with_the_launch_given_by_its_two_open_entries
import Definitions.Def_APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Self232 Seeker.Keep233 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local)

open Seeker.Source241 (initial written)

open Seeker.Derivation (flatFinish flatWrite sameWord)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open Astra.RawCrossed316 Astra.SettingOnly316

private theorem turnAgreement (p : Signs) :
    sameBit (spin p).1 (spin p).2 = !sameBit p.1 p.2 := by revert p; decide

theorem valueZ {C : NNReal} {hr : Respects C} {x s : Room} {v : Local}
    (p : paid C hr x v s) (r : Bool) :
    bitZ s r = (if r then sameBit (signAt s 0).1 (signAt s 0).2
                      else sameBit (signAt s 1).1 (signAt s 1).2) := by
  rw [bitZ,readFamily s p.2.2.1.2.2,(families _ _ r).1]

theorem sourceTurns {C : NNReal} {hr : Respects C} {x s : Room} {v : Local}
    (p : paid C hr x v s) (r : Bool) :
    bitZ (after (ix r) s) r = bitZ s r ∧ bitZ (after (ix (!r)) s) r = !bitZ s r := by
  rw [valueZ (turnPaid p _),valueZ (turnPaid p _),valueZ p]
  cases r
  · change sameBit (signAt (after 0 s) 1).1 (signAt (after 0 s) 1).2 = _ ∧
      sameBit (signAt (after 1 s) 1).1 (signAt (after 1 s) 1).2 = _
    rw [signOther s 0 1 (by decide),signTurn s p.2.2.1.2.2 1]
    exact ⟨rfl,turnAgreement _⟩
  · change sameBit (signAt (after 1 s) 0).1 (signAt (after 1 s) 0).2 = _ ∧
      sameBit (signAt (after 0 s) 0).1 (signAt (after 0 s) 0).2 = _
    rw [signOther s 1 0 (by decide),signTurn s p.2.2.1.2.2 0]
    exact ⟨rfl,turnAgreement _⟩

/-- One fixed positive query distinguishes which source member received the
    extra native knock. The detector, meeting and query are identical. -/
theorem control {C : NNReal} {hr : Respects C} {x s : Room} {v : Local}
    (p : paid C hr x v s) (r : Bool) :
    let u := fun (m : Bool) => outputWord (v.append (nativeWord (ix m))) r
    (InClass C gTwo x ⟨gTwo,(u r).append (checkZ r)⟩ ↔
      ¬ InClass C gTwo x ⟨gTwo,(u (!r)).append (checkZ r)⟩) ∧
    ∀ m, let z := prepared (after (ix m) s) false true
      Seeker.Persistence307.paid C hr x (u m) (finish z r) ∧
      (∀ ε, Seeker.Price086.bill86 ε ((u m).append (checkZ r)) = 3*ε) ∧
      recordedScore z false + recordedScore z true = 2 := by
  intro u
  constructor
  · have read (m : Bool) : InClass C gTwo x ⟨gTwo,(u m).append (checkZ r)⟩ ↔
        bitZ (after (ix m) s) r = true := distinguish (turnPaid p (ix m)) r
    rw [read,read]
    rw [(sourceTurns p r).1,(sourceTurns p r).2]
    cases bitZ s r <;> decide
  · intro m z
    have t := turnPaid p (ix m)
    have a := (trial t r).1
    refine ⟨a,?_,scored t⟩
    intro ε
    change ε * calibration gTwo (OccupiedFlight.charge ((u m).append (checkZ r))) = _
    have spent : OccupiedFlight.charge (u m) = keys := a.2.2.2.1
    have covered : OccupiedFlight.charge (checkZ r) ⊆ keys := Seeker.Cells151.cost (.inr (pin (!r) true))
    rw [OccupiedFlight.charge_append,spent,Finset.union_eq_left.mpr covered]
    rw [ServingMotion.exact_bill site,mul_comm]

/-- Registration and the designated first-write class of the existing service.
    Keep this distinct from registration of a longer detector suffix. -/
theorem service (C : NNReal) (hr : Respects C) :
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Seeker.Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier := by
  constructor
  · exact Set.mem_singleton _
  constructor
  · exact (Seeker.Derivation.exactTask C hr).1
  · change APFB01.physicalClass (InClass C gTwo) (CornerScalar.state _ (FirstPairRecord.target site named83)) = _
    exact CornerScalar.physical C _ (by decide) _

end Astra.Launch316
