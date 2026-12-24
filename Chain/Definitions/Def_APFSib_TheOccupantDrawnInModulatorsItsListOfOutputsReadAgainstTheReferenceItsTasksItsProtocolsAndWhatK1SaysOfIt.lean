/-
name: APFSib_TheOccupantDrawnInModulatorsItsListOfOutputsReadAgainstTheReferenceItsTasksItsProtocolsAndWhatK1SaysOfIt
title: The occupant drawn in modulators: its list of outputs read against the reference, its tasks, its protocols, and what K1 says of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 2026-12-23, on the author's "You take 8" (22:00) and record 278 (22:58). After Sib's trial of 22:14 (MSG 687) and Auditor 318 and 319. No landed file is changed.
status: SUPPLIED definitions.
statement: in words.
 1. rdF, DF, tkF: a listed output read against ring 0, said of forms; the list; a task for each output. An object is a form that the rings draw (records 270 and 272).
 2. sufficientF, usesF, JF, actualJointF, occupantF: a distinction's own record serves it; the protocols that serve a family; what is wholly joint; the occupant, which carries all
  that its context distinguishes.
 3. K1Says: what K1 of the forms says (row 5603), with this occupant's own data in it.
note: The scope, in the words the author approved (record 278, Auditor 318): "We work in a fragment built from Spencer-Brown's eight-mark modulators. At each occupied width we put
 the data rings beside a reference ring, start them settled and let each settle again after crossing its input. We read gates 3 and 7 against the reference. We use the holds of
 record 193 and the admission and price conditions of B06. This describes the example we use. We make no claim that every context or link has this form."
 The definitions are said of rings made of anything (`Made`). The rows that follow put `ofMarks` in, the modulators of the tree. These are the data of the rebuilt occupant, with the object changed.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_added_up_score_K1_holds_on_every_occupant_of_B06_in_held_rings_said_of_the_forms_the_rings_draw_and_families_are_told_by_their_joint_counts
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon
import Theorems.Thm_APFBuilder_With_the_added_up_score_Paper_5s_carrier_is_made_of_the_occupants_raw_forms_and_K2_holds_with_that_carrier_said_and_with_families_said_in_forms
import Theorems.Thm_APFBuilder_two_rings_read_against_a_third_hold_a_signed_value_that_either_rings_own_step_turns_the_one_quarter_and_with_no_third_ring_there_is_none_but_nought
import Definitions.Def_APFBuilder_HeldRingsMadeOfMarksTheOriginalMemoryAsTwoOfThemAndWhatItIsForWiresToRunAHold

set_option autoImplicit false

namespace APFSib.OnMarks

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.OfTheForms APFBuilder.AnyObject APFBuilder.StatesAsForms APFBuilder.AnyRule LawsOfForm

variable (m : Made)

/-- The outputs of a state's rings, the book left out. -/
def ringsAt (g : ℕ) (x : StM m g) : Outs (g + 1) := m.outs g x.1

/-- A listed output, read against ring 0, said of forms. -/
def rdF (g : ℕ) (o : Rd g) : Object (ringsAt m g) → Bool :=
  Quot.lift (fun x => readAgainst (ringsAt m g x) o) fun a b h => by
    -- what the algebra makes one form reads alike, so each listed output, by the mark of its own side, reads alike
    have k : ∀ c : Outs (g + 1), eval (fun i => decide (i = sideOf o)) (formOf c) = readAgainst c o := fun c => by
      rw [Bool.eq_iff_iff, the_form_reads]
      refine ⟨fun h => h o (by simp), fun h o' ho' => ?_⟩
      rw [each_has_its_own_side (of_decide_eq_true ho')]; exact h
    exact (k (ringsAt m g a)).symm.trans ((LawsOfForm.Proof.sound h _).trans (k (ringsAt m g b)))

/-- The list of the context: the listed outputs, each read against ring 0, and nothing else. -/
def DF (g : ℕ) : Set (Object (ringsAt m g) → Bool) := Set.range (rdF m g)

def tkF (g : ℕ) (o : Rd g) : TaskOn (DF m g) := ⟨rdF m g o, o, rfl⟩

/-- The output a task reads. -/
noncomputable def nmF {g : ℕ} (t : TaskOn (DF m g)) : Rd g := Classical.choose t.2

noncomputable instance (g : ℕ) : DecidableEq (TaskOn (DF m g)) := Classical.decEq _

/-- A distinction's own record is sufficient for it, and it is the record used for it. -/
def sufficientF (g : ℕ) (_ : Pr g) (s : Set (Rec g)) (t : TaskOn (DF m g)) : Prop := recOf (nmF m t) ∈ s

def usesF (g : ℕ) (_ : Pr g) (t : TaskOn (DF m g)) (s : Set (Rec g)) : Prop := s = {recOf (nmF m t)}

/-- The protocols that serve a family. -/
def JF (g : ℕ) : Finset (TaskOn (DF m g)) → Set (Pr g) := extensionalJoint (kept g) (sufficientF m g) (usesF m g)

/-- The irreducibly joint alignments: whatever is carried, each distinction of it is joint by the tie over all the outputs. -/
def actualJointF : Set (Sigma fun g => AlignmentOn (DF m g)) :=
  {a | a.2.carried.Nonempty ∧ ∀ t ∈ a.2.carried,
    JointByTheTie (fun (p : Fin (a.1 + 1) × Bool) (x : StM m a.1) => ringsAt m a.1 x p)
      (fun (t : TaskOn (DF m a.1)) x => t.1 (drawn (ringsAt m a.1) x) = true) a.2.carried Finset.univ (fun x => t.1 (drawn (ringsAt m a.1) x))}

/-- The occupant: it carries everything its context distinguishes. -/
noncomputable def occupantF (g : ℕ) : AlignmentOn (DF m g) where
  carrier := drawn (ringsAt m g) (seatM m g)
  carried := Finset.univ.image (tkF m g)
  active := by
    intro t ht
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
    exact seatM_reads m g o

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273 APFBuilder.K1Bound APFSib.K1FromTheTable

variable (eps : NNReal) (C : ℕ → NNReal)

/-- **What K1 says** of the occupant with `n` rings read against ring 0: the statement of `K1_of_the_forms` (row 5603), with this occupant's own data in it. -/
def K1Says (n : ℕ) : Prop :=
    let read := readOf (fun (t : TaskOn (DF m n)) q => t.1 q) (tkF m n) (fun _ => false)
    let score := completedScore (fun (t : TaskOn (DF m n)) q => t.1 q) (tkF m n) (fun _ => false)
      (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (keptByFragments keptFrag n (whole n).val.2) (eps : ℝ)
    let bill := fun r : Pr n => (calibration eps n (resource n r.val) : ℝ)
    K1Holds score ∧
    (∀ q q', (prepClass score q = prepClass score q' ↔ ∀ t ∈ DF m n, t q = t q') ∧ (testClass score q = testClass score q' ↔ ∀ t ∈ DF m n, t q = t q')) ∧
    (∀ v : Outs n, ∃ q, read q = v) ∧
    (∀ e q, let A := (Finset.univ.filter fun i => (tkF m n i).1 e = (tkF m n i).1 q).image (tkF m n)
      (∃ r, DrawsExactly (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (fun _ => True) r A) ∧
      ∀ r r', DrawsExactly (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (fun _ => True) r A →
        DrawsExactly (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (fun _ => True) r' (Finset.univ.image (tkF m n)) →
          bill r ≤ C n ∧ score e q = bill r - bill r' / 2) ∧
    ∃ c : ℝ, 0 < c ∧ c * (2 * (n : ℝ)) ≤ C n ∧ ((occupantF m n).carried = Finset.univ.image (tkF m n) → bill (whole n) = c * (2 * (n : ℝ))) ∧
      (∀ (T : Finset (Fin n × Bool)) r, DrawsExactly (keptByProtocol protocols keptFrag n) (sufficientF m n) (usesF m n) (fun _ => True) r (T.image (tkF m n)) →
        bill r = c * T.card) ∧
      let S := sumScore score
      (∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read))) ∧ K1Holds S ∧
      ∀ P P', (prepClass S P = prepClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i) ∧
        (testClass S P = testClass S P' ↔ ∀ i, oriented (P.map read) i = oriented (P'.map read) i)

end APFSib.OnMarks
