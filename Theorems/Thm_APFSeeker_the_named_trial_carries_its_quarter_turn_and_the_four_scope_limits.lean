/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_named_trial_carries_its_quarter_turn_and_the_four_scope_limits
title: The fixed-memory quarter turn and its four limits on the same named trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325, item two. Paper 1 Supplement v9.28, original occupancy and complete resource account. Record 161 typed end version two and Seeker 110.
statement: The reached cut, both complete services and all suffixes obey the original six clauses. A readable intermediate state, memory erasure, the one-fragment restriction and the bare double knock delimit the claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_known_memory_trial_preserves_every_original_continuation_at_all_three_endpoints
import Theorems.Thm_APFSeeker_the_intermediate_knock_is_readable_and_the_fixed_wire_can_erase_two_memories
import Theorems.Thm_APFSeeker_a_single_same_clock_fragment_keeping_all_raw_marks_has_unit_one_on_a_nonzero_field
import Theorems.Thm_APFSeeker_no_original_word_restores_both_raw_memories_of_the_two_cell_zero_controls
import Theorems.Thm_APFSeeker_the_old_key_ring_read_separates_the_completed_original_histories_with_their_three_key_bills
import Theorems.Thm_APFSeeker_two_knocks_leave_both_feedback_forms_crossed_twice_and_reverse_a_settled_ring_read

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Pair083 (named83 reached83)
open Seeker.Marks101 (source101)
open Seeker.Lineage091 (keptData91 atSix91 twiceWhole91)
open Seeker.Compensated105 (turnFixed turned fullWord)
open Seeker.Endpoints105 (writerAt endAt)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.Record161

/-- The positive statement and the scope restrictions consumed with it. -/
theorem namedWithScope (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    (
    let launch := start site side named83
    let x := source101
    let y := turned x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Seeker.Return099.prefix99 launch x ∧
    Executes step (turnFixed x.2) x y ∧
    (∀ z : Room, Executes step (turnFixed x.2) z (turned z) ↔ z.2 = x.2) ∧
    y.1.2 = CornerScalar.field (0,1) x.1.2 ∧ y.1.2 = (act knock x).1.2 ∧
    y.1.2 ≠ x.1.2 ∧ sameEndpoint C y x ∧
    writerAt y = turned (writerAt x) ∧ sameEndpoint C (writerAt y) (writerAt x) ∧
    endAt y = turned (endAt x) ∧ sameEndpoint C (endAt y) (endAt x) ∧
    step gTwo gTwo (writer site) (atSix91 y) (writerAt y) ∧
    Executes step (pKeepTwo site).val.2 (writerAt y) (endAt y) ∧
    InClass C gTwo y sameWord.val ∧ Executes step sameWord.val.2 y (endAt y) ∧
    satisfies C hr (endAt y) ∧ Executes step fullWord launch (endAt y) ∧
    InClass C gTwo launch ⟨gTwo,fullWord⟩ ∧ charge fullWord = keys ∧
    (∀ ε, bill86 ε fullWord = 3*ε) ∧
    (Executes step twiceWhole91 launch (endAt x) ∧ satisfies C hr (endAt x) ∧
     InClass C gTwo launch ⟨gTwo,twiceWhole91⟩ ∧ charge twiceWhole91 = keys ∧
     ∀ ε, bill86 ε twiceWhole91 = 3*ε) ∧
    ∀ {h : Ctx} (w : Word Fr gTwo h),
      (InClass C gTwo launch ⟨h,fullWord.append w⟩ ↔
       InClass C gTwo launch ⟨h,twiceWhole91.append w⟩) ∧
      (InClass C gTwo launch ⟨h,fullWord.append w⟩ ↔
       (∃ z, Executes step w (endAt y) z) ∧ calibration gTwo (keys ∪ charge w) ≤ cap C gTwo) ∧
      (InClass C gTwo launch ⟨h,twiceWhole91.append w⟩ ↔
       (∃ z, Executes step w (endAt x) z) ∧ calibration gTwo (keys ∪ charge w) ≤ cap C gTwo)) ∧
    (∀ v : Room, (InClass C gTwo v ⟨gTwo,Seeker.Families090.cellTest90 0⟩ ↔
      ¬InClass C gTwo (act knock v) ⟨gTwo,Seeker.Families090.cellTest90 0⟩) ∧
      charge (Seeker.Families090.cellTest90 0) ⊆ keys) ∧
    (∀ (G : APFPaper6.TiedGrid.St) (m a b : Seeker.Contact.Memory), a ≠ b →
      ∀ w : Word Fr gTwo gTwo, ¬ ((∃ za : Room, Executes step ((turnFixed m).append w) (G,a) za ∧ za.2 = a) ∧
        (∃ zb : Room, Executes step ((turnFixed m).append w) (G,b) zb ∧ zb.2 = b))) ∧
    (∀ (a : Fr gTwo gTwo) (v : Room) (u : GaussianIntˣ), (act a v).2 = v.2 →
      (∃ p q k, Seeker.Whole099.four99 (v.1.2 p q) k ≠ 0) →
      (∀ p q k, Seeker.Whole099.four99 ((act a v).1.2 p q) k =
        (u : GaussianInt) * Seeker.Whole099.four99 (v.1.2 p q) k) → u = 1) ∧
    (∀ v : Room, (Seeker.Double106.afterTwo v).2.2 0 = LawsOfForm.Form.cross (.cross (v.2.2 0)) ∧
      (Seeker.Double106.afterTwo v).2.2 9 = LawsOfForm.Form.cross (.cross (v.2.2 9)) ∧
      (Seeker.Double106.afterTwo v).2 ≠ v.2) ∧
    (∀ v : Room, Seeker.Joint082.settled82 v.2 →
      (InClass C gTwo v ⟨gTwo,Seeker.Families090.cellTest90 4⟩ ↔
        ¬InClass C gTwo (Seeker.Double106.afterTwo v) ⟨gTwo,Seeker.Families090.cellTest90 4⟩) ∧
      charge (Seeker.Families090.cellTest90 4) ⊆ keys) ∧
    (InClass C gTwo (start site side Seeker.Double106.ringExample) ⟨gTwo,Seeker.Operational106.tested false⟩ ∧
      ¬InClass C gTwo (start site side Seeker.Double106.ringExample) ⟨gTwo,Seeker.Operational106.tested true⟩) ∧
    (∀ (g : APFPaper6.TiedGrid.St) (w : Word Fr gTwo gTwo),
      ¬ (Seeker.NoPeel106.restores w (Seeker.NoPeel106.sample g false) ∧
        Seeker.NoPeel106.restores w (Seeker.NoPeel106.sample g true))) := by
  exact ⟨named C hc hr side, Seeker.Endpoints105.intermediate C, Seeker.Endpoints105.erasure,
    Seeker.Primitive105.primitiveUnit, fun v => ⟨(Seeker.Double106.feedback v).1,
      (Seeker.Double106.feedback v).2,(Seeker.Double106.literal v).2.2⟩,
    Seeker.Double106.heldTest C,Seeker.Operational106.wholeSeparation C hc hr side,Seeker.NoPeel106.noCommon⟩

end Seeker.Record161
