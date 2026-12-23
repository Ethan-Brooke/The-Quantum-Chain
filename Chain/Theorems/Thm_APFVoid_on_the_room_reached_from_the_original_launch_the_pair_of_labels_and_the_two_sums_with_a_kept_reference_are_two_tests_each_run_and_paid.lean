/-
name: APFVoid_on_the_room_reached_from_the_original_launch_the_pair_of_labels_and_the_two_sums_with_a_kept_reference_are_two_tests_each_run_and_paid
title: On the room reached from the original launch, the pair of labels and the two sums with a kept reference are two tests, each run and paid
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 originalTests: from each original real launch the same settled room is reached. On it the pair of labels is written, copied and read back for three
 epsilon and scores two together over the settings; and, as another experiment on the same room, Sib's two sums keep the first term as a reference,
 have squared sizes 16 and 8, and one allowed question tells which was made.
note: Void: the two are alternative experiments on one prepared room and are not said to be done together. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFVoid_the_two_ways_of_pairing_agree_on_the_original_launch_and_differ_after_one_quarter_and_only_a_kept_reference_tells_them_apart
import Theorems.Thm_APFVoid_one_fixed_question_after_the_meeting_tells_which_of_the_two_members_was_given_one_more_knock_at_the_same_whole_bill
import Theorems.Thm_APFSib_both_sums_of_two_terms_run_on_the_original_trial_and_a_paid_test_of_the_finished_sum_tells_which_member_turned
import Definitions.Def_APFVoid_TheTwoNumbersOfEachOriginalRealLaunch
import Definitions.Def_APFVoid_TheCoordinateLabelTheWordThatWritesThePairAndTheOneFixedQuestion
import Definitions.Def_APFSib_TwoSumsOfTwoTermsWithAReferenceTermAndATestOfTheFinishedSum

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Source241 (initial)

open Seeker.Pair083 (named83)

open Seeker.Derivation (sameWord flatWrite)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Meet317 (limbs runAt port squares)

open APFOne.TicksBeforePair (site)

open APFSib.JointSheets APFSib.TwoSums

open Astra.RawCrossed316 Astra.SettingOnly316

/-- Two alternative experiments on the very same full settled room. The Sib
    comparison keeps the first summand; actual paid answers separate the sums. -/
theorem originalTests (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := initial (realInput side)
    let s := afterService89 named83
    let w := serveThenSettle89
    let z := prepared s false true
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    (Seeker.Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier) ∧
    (∀ r, let ab := answer (bits z) r
      Seeker.Persistence307.paid C hr x (outputWord w r) (finish z r) ∧
      (∀ ε, Seeker.Price086.bill86 ε (outputWord w r) = 3*ε) ∧ ab.1 ≠ ab.2 ∧
      ∀ m v, (value ((finish z r).2.2 (pin m v)) = true ↔ v = memberBit r m ab) ∧
      (value ((finish z r).2.2 (mirror m v)) = true ↔ v = memberBit r m ab)) ∧
    recordedScore z false + recordedScore z true = 2 ∧
    ∀ o : Bool,
      limbs (runAt (forkTwo o) s) 0 = knockFirst (joint s.2) ∧
      squares (port (sumRoom o s) false) = (if o then 8 else 16) ∧
      (InClass C gTwo x ⟨gTwo,(offer w o).append (Seeker.Meet317.read false)⟩ ↔ o = false) ∧
      (InClass C gTwo x ⟨gTwo,(offer w o).append (Seeker.Meet317.read true)⟩ ↔ o = true) ∧
      Seeker.Persistence307.paid C hr x ((offer w o).append (Seeker.Meet317.read o)) (Seeker.Meet317.seen o (asked o s)) := by
  intro x s w z
  let t : ℤ := if side then -1 else 1
  have p : paid C hr x w s := (launch C hc hr t 0 (-t) 0).2
  obtain ⟨member,registered,carrier⟩ := service C hr
  refine ⟨member,registered,carrier,(fun r => trial p r),scored p,?_⟩
  intro o
  exact ⟨(the_two_terms o s p.2.2.1.2.2).1,squared_sizes o s p.2.2.1.2.2,
    (each_answer_is_a_positive_paid_read p o).2⟩

end Astra.Launch316
