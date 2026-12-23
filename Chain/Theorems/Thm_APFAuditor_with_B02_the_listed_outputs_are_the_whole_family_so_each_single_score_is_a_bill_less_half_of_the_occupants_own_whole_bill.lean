/-
name: APFAuditor_with_B02_the_listed_outputs_are_the_whole_family_so_each_single_score_is_a_bill_less_half_of_the_occupants_own_whole_bill
title: With B02 the listed outputs are the whole family, so each single score is a bill less half of the occupant's own whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 280, Closet auditor/280-718a96cc, 22 December 2026, on MSG builder 614 and 615; research, carried under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. original: on every occupant as in row 4127, with B02's finite combinations as well: the carried family is the listed outputs; the whole
    protocol is in the joint class, runs somewhere, pays epsilon for each record it keeps, and is inside the capacity; K1 holds; and there is one
    score of families side by side, which meets K1, is read off the joint counts, and at single members is the bill of a protocol that draws just
    what the two have alike, less half of the occupant's own whole bill.
 2. stillOwn: on the rebuilt occupant the rings' own knocks run and keep no record.
note: The Auditor: B02 is used here and not in row 4127, so this row is outside the count. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_on_every_occupant_of_B06_in_held_rings_whose_rings_own_knocks_run_and_whose_draws_run_where_all_reads_marked_each_score_is_one_run
import Theorems.Thm_APFAuditor_a_list_of_protocols_that_meets_B06s_nine_sentences_and_in_which_no_drawer_of_one_output_runs_from_the_seat_so_the_reading_rule_does_not_follow
import Definitions.Def_APFBuilder_TheRingsOwnKnocksAsOneHoldAndARunThatKeepsNoRecordAndDoesWhatAHoldDoes
import Definitions.Def_APFAuditor_AListOfTheWholeWordAndOfWordsThatTurnTheReadingRoundAndThenDrawASet

set_option autoImplicit false

namespace APFAuditor.Whole280

open APFBuilder.K1Bound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.K1FromTheTable

open APFSib.HeldRingWorld (Rd)

open APFBuilder.K1Closed APFBuilder.K1Families APFSib.K1Experiments APFAuditor.Direct279 APFAuditor.List273

section Form

variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
  [∀ g, DecidableEq (Record g)]

theorem original
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g) (calibration : (g : Context) → R g → NNReal)
    (C : Context → NNReal) (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) → Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (tested : (g : Context) → Task (Cont step resource calibration C g) (D g) → Prop) (epsilon : Context → ℝ)
    (h5 : Sentence5 step resource calibration C D protocols keptFrag sufficient usesToRealize)
    (h6 : Sentence6 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (h7 : Sentence7 resource calibration keptFrag epsilon)
    (h8 : Sentence8 step resource calibration C D protocols keptFrag sufficient usesToRealize tested)
    (o : Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)) (p : {p // p ∈ protocols o.1})
    (h14 : Sentences1To4 step resource calibration C D protocols J actualJoint o p)
    (h9 : Sentence9 step resource calibration C D protocols keptFrag sufficient usesToRealize tested o p)
    [DecidableEq (Task (Cont step resource calibration C o.1) (D o.1))] (n : ℕ) (rings : Raw o.1 → Outs (n + 1))
    (held : IsHeldRings (Cont step resource calibration C o.1) (D o.1) rings)
    (knocks : ∀ r x, ∃ y, rings y = APFAuditor.Home275.one r (rings x))
    (out : Fin n × Bool → Task (Cont step resource calibration C o.1) (D o.1)) (s : Fin n × Bool → Bool)
    (listed : ∀ i x, rings x (0, false) = false → rings x (0, true) = false →
      (out i).1 (APFB01.physicalClass _ x) = xor (rings x (i.1.succ, i.2)) (s i))
    (tst : ∀ i, tested o.1 (out i)) (whole : IsEverything (tested o.1) o.2)
    (keeps : HoldsKeep (partyScore (fun _ : ↥(keptByFragments keptFrag o.1 p.val.2) => epsilon o.1)
      (outKeeps (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) out
        (keptByFragments keptFrag o.1 p.val.2))))
    (comb : APFB02.EveryCombinationHeld (fun (d : Task (Cont step resource calibration C o.1) (D o.1)) x => d.1 x)) :
    let read := readOf (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
    let score := completedScore (fun (t : Task (Cont step resource calibration C o.1) (D o.1)) q => t.1 q) out s
      (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1)
      (keptByFragments keptFrag o.1 p.val.2) (epsilon o.1)
    let bill := fun r : {p // p ∈ protocols o.1} => (calibration o.1 (resource o.1 r.val) : ℝ)
    o.2.carried = Finset.univ.image out ∧
    p ∈ J o.1 o.2.carried ∧ (∃ x, Cont step resource calibration C o.1 x p.val) ∧
    bill p = epsilon o.1 * (keptByFragments keptFrag o.1 p.val.2).card ∧ bill p ≤ C o.1 ∧
    K1Holds score ∧
    ∃ S, ReadsSideBySide score S ∧ K1Holds S ∧
      (∀ e q, let A := (Finset.univ.filter fun i => (out i).1 e = (out i).1 q).image out
        ∃ r, DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) r A ∧
          bill r ≤ C o.1 ∧ S [e] [q] = bill r - bill p / 2) ∧
      ∃ c : ℝ, 0 < c ∧ bill p = c * (2 * n) ∧
        ∀ E P, S E P = joint c (oriented (E.map read)) (oriented (P.map read)) := by
  classical
  intro read score bill
  have eq : o.2.carried = Finset.univ.image out := by
    ext t
    obtain ⟨i,rfl⟩ := exhausted held out s listed comb t
    exact iff_of_true (whole _ (tst i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨k,_,_,singles,c,pos,_,price,_,family⟩ := K1_bound_to_the_original_objects
    step resource calibration C D protocols J actualJoint keptFrag sufficient usesToRealize tested epsilon
    h5 h6 h7 h8 o p h14 h9 n rings held knocks out s listed tst whole keeps
  obtain ⟨S,hS,_⟩ := one_score score
  obtain ⟨form,KS,_⟩ := family S hS
  obtain ⟨_,_,_,hp,x,hx⟩ := h14
  refine ⟨eq,hp,⟨x,hx⟩,(h7 o.1).2 _,?_,k,S,hS,KS,?_,c,pos,price eq,form⟩
  · exact_mod_cast hx.2
  · intro e q
    obtain ⟨⟨r,hr⟩,all⟩ := singles e q
    have value := all r p hr (by rw [← eq]; exact h9.1)
    exact ⟨r,hr,value.1,(hS.member e q).trans value.2⟩

end Form

open APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

theorem stillOwn (m : Made) (eps : NNReal) (C : ℕ → NNReal) (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g) (n : ℕ) :
    ∀ b c, ∃ W : Word Fr n n, DoesAs (Record := Rec) (stepM m) keptFrag (fun x : StM m n => m.outs n x.1)
      (fun x => x.2 = ∅) W (turns b c) :=
  (the_rebuilt_occupant_has_the_runs m eps C hC n).1

end APFAuditor.Whole280
