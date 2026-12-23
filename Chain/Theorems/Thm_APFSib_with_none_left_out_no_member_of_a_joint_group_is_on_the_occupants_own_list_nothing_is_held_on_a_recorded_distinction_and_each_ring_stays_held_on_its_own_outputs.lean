/-
name: APFSib_with_none_left_out_no_member_of_a_joint_group_is_on_the_occupants_own_list_nothing_is_held_on_a_recorded_distinction_and_each_ring_stays_held_on_its_own_outputs
title: With none left out, no member of a joint group is on the occupant's own list, nothing is held on a recorded distinction, and each ring stays held on its own outputs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research (MSG Sib 658), 21 December 2026, 22:36 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Let the occupant hold every tested distinction of its context. Then no member of an irreducibly joint group (call 23) is one of
    them, and a group made of the context's own distinctions is never irreducibly joint there.
 2. Where every combination of sides is held by some state (B02), no listed distinction is read off others that are listed.
 3. A state is not held on a distinction whose record is kept.
 4. In the world of held rings: with no record kept, every state is held on every output read against ring 0; with all drawn, on none.
    With any records kept, each ring stays held on its own outputs, by two common knocks.
 5. In the context of two modulators on file, the side of each of the two ways where the pair is tied is a listed distinction, and the
    occupant there does not carry it.
note: On record 250. Item 3 is one reading of the installed "held is said relative to the records the occupant keeps": the records kept so far. It is before the Auditor. Item 4 is shown in that world only. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatATaskReadsOnStatesAndTheHalfTurnOfOneRingAgainstRingNought
import Theorems.Thm_APFSib_an_occupant_that_holds_every_distinction_of_its_context_makes_the_list_finite_and_paid_for_and_no_finite_family_holds_the_list_of_the_two_modulators_on_file

set_option autoImplicit false

namespace APFSib.NoneLeftOutOnTheChain

open APFPaper1.Continuation APFB06 APFB06.ByTheTie APFPaper1.RecordOccupant APFSib.K1Finish APFSib.Basement

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

section Joint

variable {X Q : Type*} {Cont : X → Q → Prop} {D : Set (APFB01.PhysicalState Cont → Bool)}

/-- **1. With none left out, no member of an irreducibly joint group is a distinction of the occupant's own context.**
Irreducibly joint (call 23) leaves every member with no side. A listed distinction that is carried has one. -/
theorem no_member_of_a_joint_group_is_listed {G : Type*} (tested : Task Cont D → Prop) (a : OriginalAlignment Cont D)
    (whole : IsEverything tested a) (reads : G → X → Bool) (S : Finset G) (q : X → Bool)
    (joint : JointByTheTie reads (allowsMarked (Cont := Cont) (D := D)) a.carried S q) (d : G) (hd : d ∈ S)
    (t : Task Cont D) (ht : tested t) : readsTask t ≠ reads d := by
  intro e
  obtain ⟨y, hy, hf⟩ := (joint.2.2.2 d hd).2
  have h : readsTask t y = true := hy t (whole t ht)
  rw [e, hf] at h
  cases h

/-- **2. So a group made of the context's own distinctions is never irreducibly joint there.** -/
theorem a_group_of_listed_distinctions_is_not_joint (tested : Task Cont D → Prop) (a : OriginalAlignment Cont D)
    (whole : IsEverything tested a) (S : Finset (Task Cont D)) (tst : ∀ t ∈ S, tested t) (q : X → Bool) :
    ¬ JointByTheTie readsTask (allowsMarked (Cont := Cont) (D := D)) a.carried S q := by
  intro joint
  rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · obtain ⟨x, y, h⟩ := joint.2.1
    exact h (joint.1 x y fun e he => absurd he (Finset.notMem_empty e))
  · exact no_member_of_a_joint_group_is_listed tested a whole readsTask S q joint t ht t (tst t ht) rfl

/-- **3. B02 already forbids listing a relation with all of its members,** whatever the occupant holds. Where every
combination of sides of every finite family is held by some state, a listed distinction outside a listed family is never
read off that family. -/
theorem B02_does_not_list_a_relation_with_all_its_members
    (B02 : ∀ (F : Finset (Task Cont D)) (v : Task Cont D → Bool), ∃ x, ∀ t ∈ F, readsTask t x = v t)
    (S : Finset (Task Cont D)) (t : Task Cont D) (ht : t ∉ S) : ¬ ReadsOnly readsTask S (readsTask t) := by
  classical
  intro h
  obtain ⟨x, hx⟩ := B02 (insert t S) fun _ => true
  obtain ⟨y, hy⟩ := B02 (insert t S) fun e => decide (e ≠ t)
  have same : ∀ e ∈ S, readsTask e x = readsTask e y := fun e he => by
    rw [hx e (Finset.mem_insert_of_mem he), hy e (Finset.mem_insert_of_mem he)]
    have ne : e ≠ t := fun h' => ht (by rw [← h']; exact he)
    simp [ne]
  have := h x y same
  rw [hx t (Finset.mem_insert_self _ _), hy t (Finset.mem_insert_self _ _)] at this
  simp at this

end Joint

section Held

variable {X G Rec : Type*}

/-- **4. Nothing is held on a distinction whose record is kept,** as "held" is ruled (relative to the records the
occupant keeps). So "held" has to be said relative to the records kept so far. Said relative to the whole family's
records, with none left out, nothing in the context would be held at all. -/
theorem nothing_is_held_on_a_recorded_distinction (reads : G → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (reenter : X → X) (d : G) (r : Rec) (hr : r ∈ K) (pins : ∀ x, allows r x → reads d x = true) (x : X) :
    ¬ HeldOnD reads allows K reenter d x := by
  rintro ⟨h, re⟩
  have all : ∀ t, reads d (reenter^[t] x) = true := fun t => pins _ (h t r hr)
  have := re 0
  simp only [all] at this
  cases this

end Held

theorem the_half_turn_turns_the_reading_over (n : ℕ) (r : Fin n) (b : Bool) (x : St n) :
    readAgainst (halfTurn n r x).1 (r, b) = !readAgainst x.1 (r, b) := by
  unfold halfTurn
  rw [a_lifted_hold_acts_on_the_readings]
  simp [Hold.act, mono]

/-- **5. With no record kept, every state is held on every output:** the half turn of its ring is a hold of the context,
runs free, and turns the reading over at each step. -/
theorem held_on_every_output_before_it_draws (n : ℕ) (o : Rd n) (x : St n) :
    HeldOnD (fun (o : Rd n) (x : St n) => readAgainst x.1 o) (fun (o : Rd n) x => readAgainst x.1 o = true) ∅
      (halfTurn n o.1) o x := by
  refine ⟨fun t r hr => absurd hr (Finset.notMem_empty r), fun t => ?_⟩
  simp only [Function.iterate_succ_apply']
  have v : ∀ b : Bool, LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal b)) = !b := fun b => by
    cases b <;> rfl
  rw [v]
  exact the_half_turn_turns_the_reading_over n o.1 o.2 _

/-- **6. And on no output once all are drawn,** whatever the re-entry. -/
theorem held_on_no_output_after_it_draws (n : ℕ) (o : Rd n) (re : St n → St n) (x : St n) :
    ¬ HeldOnD (fun (o : Rd n) (x : St n) => readAgainst x.1 o) (fun (o : Rd n) x => readAgainst x.1 o = true)
      Finset.univ re o x :=
  nothing_is_held_on_a_recorded_distinction _ _ _ _ o o (Finset.mem_univ o) (fun _ h => h) x

/-- **8. Yet every ring stays held on its own outputs, even when every record is kept.** An output by itself is no
distinction of the context. Two common knocks turn each of them over, change no reading, and so are allowed by every
record. So "every ring at a place is held", and the raw form the carrier is, are not touched by leaving none out. -/
theorem every_ring_stays_held_on_its_own_outputs (n : ℕ) (K : Finset (Rd n)) (p : Fin (n + 1) × Bool) (x : St n)
    (kept : ∀ o ∈ K, readAgainst x.1 o = true) :
    HeldOnD (fun (p : Fin (n + 1) × Bool) (x : St n) => x.1 p) (fun (o : Rd n) x => readAgainst x.1 o = true) K
      (fun x => (cknock (cknock x.1), x.2)) p x := by
  have still : ∀ t : ℕ, readAgainst ((fun x : St n => (cknock (cknock x.1), x.2))^[t] x).1 = readAgainst x.1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        show readAgainst (cknock (cknock _)) = _
        rw [(read_against_one_more_ring_the_common_knock_changes_nothing _).1,
          (read_against_one_more_ring_the_common_knock_changes_nothing _).1, ih]
  refine ⟨fun t o ho => ?_, fun t => ?_⟩
  · show readAgainst _ o = true
    rw [still t]; exact kept o ho
  · have v : ∀ b : Bool, LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal b)) = !b := fun b => by
      cases b <;> rfl
    simp only [Function.iterate_succ_apply', v]
    exact two_common_knocks_turn_every_output_over _ p

open APFOne APFPaper6.TurnRule3 in
/-- **7. The occupant on file leaves the two ways' own sides out.** At its context each way's side, at the place where the
pair is tied, is a listed distinction, and it is not in the family the occupant carries. That is how the pair is joint
there. -/
theorem the_occupant_on_file_leaves_each_ways_side_out (p : V3) (w s : Bool) :
    ∃ d : Dist gTwo, d.val = gridSide gTwo (Sum.inl (w, p, s)) ∧ d ∉ heldTwo p := by
  refine ⟨⟨gridSide gTwo (Sum.inl (w, p, s)), Or.inl ⟨_, rfl⟩⟩, rfl, fun h => ?_⟩
  have off : gridSide gTwo (Sum.inl (w, p, s)) (occTwo p) = false := by
    show decide (APFPaper6.TiedGrid.wayRec w (0, 0) p s = APFPaper6.TiedGrid.pairRec (0, 0) p false) = false
    exact decide_eq_false (by simp [APFPaper6.TiedGrid.wayRec, APFPaper6.TiedGrid.pairRec])
  rcases Finset.mem_insert.1 h with h | h
  · have := congrFun (congrArg Subtype.val h) (occTwo p)
    have on : (dGridTwo p).val (occTwo p) = true := by
      show decide (APFPaper6.TiedGrid.pairRec (0, 0) p false = APFPaper6.TiedGrid.pairRec (0, 0) p false) = true
      exact decide_eq_true rfl
    rw [on] at this
    exact Bool.noConfusion (off.symm.trans this)
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
    have := congrFun (congrArg Subtype.val hi) (occTwo p)
    have on : (dMarksTwo i).val (occTwo p) = true := by
      have hs := Classical.choose_spec (APFMark.Inside.twoModulators.free
        (fun j => decide (j ∈ (Finset.univ : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1)))))) i
      exact hs.trans (decide_eq_true (Finset.mem_univ _))
    rw [on] at this
    exact Bool.noConfusion (off.symm.trans this.symm)

end APFSib.NoneLeftOutOnTheChain
