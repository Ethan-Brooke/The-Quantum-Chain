/-
name: APFAuditor_in_the_gain_world_the_use_of_a_set_can_be_moved_into_whether_it_serves_with_B06_still_met_and_the_older_sentence_on_a_free_process_then_fails
title: In the gain world the use of a set can be moved into whether it serves, with B06 still met, and the older sentence on a free process then fails
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 252, 21 December 2026, Closet auditor/252, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sameService: B06 is met with "serves and is used" taken as one condition.
 2. previousReadingFails: with every set taken as serving, the older sentence, that a free process leaves the recorded as it was, fails with an empty book and a step that keeps nothing.
note: So the older sentence depends on which sets are said to serve. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFB06_the_gain_world_meets_B06_whole_where_the_form_certified_on_27_November_fails_so_a_free_process_may_settle_an_unrecorded_side_one_way_only

set_option autoImplicit false

namespace Auditor252

open APFPaper1.Continuation APFPaper1.Source APFPaper5.K1

open APFB06 APFB06.GainWorld APFB06.SentenceBySentence

open APFB06.SentenceBySentence.GainWorld

local notation "kf" => (fun (_ _ _ : Unit) (f : Option Rc) => Option.elim f (∅ : Finset Rc) (fun r => (singleton r : Finset Rc)))

local notation "dist" => (taskEquiv (K ()) (Delta ()) (hresp ()))

/-- Move the entire selection into use. The conjunction of sufficiency and
    use is unchanged even before quantifying over subsets. -/
theorem sameService :
    B06 (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maint g) (fun p s t => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t))
        (fun p t s => uses g p (taskEquiv (K g) (Delta g) (hresp g) t) s))
      actualJointR kf (fun _ _ _ _ => True)
      (fun g p t s => suff g p s (taskEquiv (K g) (Delta g) (hresp g) t)) (fun _ _ => True) (fun _ => 1) := by
  simpa only [B06, Sentences1To9, Sentences1To4, Sentence5, Sentence6, Sentence8,
    Sentence9, Sentence10, RecordKept, itsRecord, Draws, OneRecordEach,
    EveryRecordIsDrawn, EveryPartDrawnAlone, DrawsExactly, sourceNeeds, SourceServes,
    LeavesTheRecorded, uses, and_true, true_and] using the_gain_world_meets_B06

/-- With that marking of sufficient sets, the older sentence really fails.
    An empty prefix and an executable zero-record step suffice. -/
theorem previousReadingFails :
    ¬ LeavesTheRecorded (Record := fun _ => Rc) step resource calibration GainWorld.C
      (fun g => physicalDomain (K g) (Delta g) (hresp g)) kf
      (fun g S t => RecordedBy (Record := fun _ => Rc) step resource calibration GainWorld.C
        (fun g => physicalDomain (K g) (Delta g) (hresp g)) protocols
        (fun _ _ _ _ => True) g S t) := by
  intro h
  have e := h () (Word.nil ()) hold.2 (true,false) (true,false) (true,true) rfl
    (by rw [← kept_is_what_the_fragments_keep hold.2]; decide) ((hold_acts _ _).2 rfl)
    ((dist).symm dRd) ⟨pAR, ∅, Set.empty_subset _, trivial⟩
  have v : ∀ z : St, ((dist).symm dRd).1 (APFB01.physicalClass (K ()) z) = z.2 := by
    intro z
    exact congrArg (fun d : Dist => d.val z) (Equiv.apply_symm_apply dist dRd)
  exact Bool.noConfusion (((v (true, true)).symm.trans e).trans (v (true, false)))

end Auditor252
