/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_in_the_mark_world_a_word_shuts_an_open_side_only_by_keeping_the_record_of_the_other_side_so_what_maintains_a_held_side_against_a_making_on_the_next_mark_draws_it
title: In the mark world a word shuts an open side of a mark only by keeping the record of that mark's other
 side. So what maintains a held side against a making on the next mark draws it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 11:58 Pacific: "proceed", on this seat's line before it: "The hinge
 against a making on another mark, in the mark world." The builder's files of the mark world: the kind of what is
 held at a mark (the kind after a turn, the kind after a making, two sides shut only where nothing is held) and a
 mark and a making at a place. His worked run of 2026-11-19 that after a gain on the next mark the other side of
 the first can be gained. His pass 184 (MaintainsAgainst).
status: PROVED, from the files named. The mark world is SUPPLIED. That the perturbations are the makings on the
 next mark, and that the distinction maintained is the held side, are typing CHOICES of this seat and are not
 ruled. No form of an input is typed or proposed. Theorems 1 to 3 rest on the builder's three lemmas on the kind
 and add the bookkeeping of which record a word keeps.
statement: in words.
 1. (a_fragment_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open) A fragment that runs,
    and does not keep the record of the other side of a mark, leaves an open side of that mark open.
 2. (a_word_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open) So does a word.
 3. (a_word_that_shuts_an_open_side_keeps_the_record_of_the_other_side) So a word that runs from a state where a
    side of a mark is open to one where it is shut keeps the record of that mark's other side.
 4. (a_making_on_the_next_mark_with_the_way_round_is_a_word_that_keeps_only_that_makings_record) The turn, a making
    on the next mark and two more turns are a word of the world. It keeps the record of that making and no other,
    and it leaves both sides of the first mark open.
 5. (the_next_mark_is_another_mark) The record it keeps is not a record of the first mark.
 6. (from_a_state_wholly_on_a_side_either_side_of_the_next_mark_can_be_made) From a state wholly on a side of a
    mark, either side of the next mark is open after the turn. So each of the two steps runs.
 7. (a_making_on_the_next_mark_opens_the_other_side_of_a_held_side) Each of the two steps takes a state wholly on
    a side to one where the other side is open.
 8. (the_making_of_a_side_runs_where_it_is_open_keeps_its_record_and_leaves_what_is_held_wholly_on_it) The making
    of a side runs where that side is open, keeps that side's record and no other, and leaves what is held
    wholly on it.
 9. (in_the_mark_world_what_maintains_a_held_side_against_the_makings_on_the_next_mark_keeps_its_record) THE HINGE
    HERE. Let each protocol answer a strike by running a word from the mark back to the mark. A protocol that
    maintains the held side, on all that is wholly on it, against the makings on the next mark, keeps that
    side's record.
 10. (some_state_is_wholly_on_each_side) Some state is wholly on each side.
 11. (counting_the_three_marks) Four facts of counting on the three marks, used above.
 12. (the_making_of_the_held_side_maintains_it_against_the_makings_on_the_next_mark) The hinge is not empty.
    The making of the held side runs after each strike and maintains the side. By 8 it keeps that side's
    record.
note: The answer's word is typed from the first mark, and the strike ends three turns on; that three turns on is
 the same mark is the builder's theorem and is used by reading the state there. The makings on the mark after
 next are not typed. Nothing here says the hinge holds of anything but a held side of the mark world, or that it
 follows from the six inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHeldSideAtAMarkOfTheMarkWorldAndWhatAMakingOnTheNextMarkWithTheWayRoundLeaves
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Theorems.Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind

set_option autoImplicit false

namespace APFSib.MakingHingeThm

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkWorld APFSib.MakingHinge

/-- Counting the three marks. -/
theorem counting_the_three_marks :
    (∀ g k : Fin 3, g - k = 0 → g = k) ∧ (∀ g k : Fin 3, g - (k + 1) + 1 = g - k) ∧
      (∀ g : Fin 3, g - g = 0) ∧ (∀ g : Fin 3, g ≠ g + 1) := by
  decide

/-- **A fragment that does not keep the record of the other side leaves an open side open.** -/
theorem a_fragment_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open
    (g : Fin 3) (u : Bool) {k h : Fin 3} (f : Fr k h) (x : St) (hrun : runs f x)
    (hk : (g, !u) ∉ kf f) (hopen : kindOf x.2 (g - k, u) = false) :
    kindOf (act f x).2 (g - h, u) = false := by
  cases f with
  | rd s => exact hopen
  | mk s =>
      have hs : SideOpen s x.2 := hrun
      show kindOf (partOn s x.2) (g - k, u) = false
      rw [the_kind_after_a_making s x.2 hs]
      show decide ((g - k, u) = ((0 : Fin 3), !s)) = false
      apply decide_eq_false
      intro e
      apply hk
      have e1 : g - k = 0 := congrArg Prod.fst e
      have e2 : u = !s := congrArg Prod.snd e
      have e3 : g = k := counting_the_three_marks.1 g k e1
      show (g, !u) ∈ ({(k, s)} : Finset Rc)
      rw [Finset.mem_singleton, e3, e2, Bool.not_not]
  | cross =>
      show kindOf (relay x.2) (g - (k + 1), u) = false
      rw [the_kind_after_a_turn_is_the_kind_moved_on_one_mark]
      rw [counting_the_three_marks.2.1 g k]
      exact hopen

/-- **A word that does not keep the record of the other side leaves an open side open.** -/
theorem a_word_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open (g : Fin 3) (u : Bool)
    (g0 : Fin 3) {k h : Fin 3} (W : Word Fr k h) :
    ∀ x y : St, Executes step W x y →
      (g, !u) ∉ keptByFragments (Rec := fun _ => Rc) keptFrag g0 W →
      kindOf x.2 (g - k, u) = false → kindOf y.2 (g - h, u) = false := by
  induction W with
  | nil k =>
      intro x y hex _ hopen
      have e : x = y := hex
      rw [← e]
      exact hopen
  | cons f w ih =>
      intro x y hex hk hopen
      obtain ⟨y1, hy1, hrest⟩ := hex
      have e1 : y1 = act f x := hy1.2
      have hk' : (g, !u) ∉ kf f ∪ keptByFragments (Rec := fun _ => Rc) keptFrag g0 w := hk
      rw [Finset.mem_union, not_or] at hk'
      refine ih y1 y hrest hk'.2 ?_
      rw [e1]
      exact a_fragment_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open g u f x hy1.1
        hk'.1 hopen

/-- **A word that shuts an open side keeps the record of the other side.** -/
theorem a_word_that_shuts_an_open_side_keeps_the_record_of_the_other_side (g : Fin 3) (u : Bool) (g0 : Fin 3)
    {k h : Fin 3} (W : Word Fr k h) (x y : St) (hex : Executes step W x y)
    (hopen : kindOf x.2 (g - k, u) = false) (hshut : kindOf y.2 (g - h, u) = true) :
    (g, !u) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag g0 W := by
  by_contra hk
  have h := a_word_that_does_not_keep_the_record_of_the_other_side_leaves_an_open_side_open g u g0 W x y hex hk
    hopen
  rw [h] at hshut
  exact Bool.noConfusion hshut

/-- **A making on the next mark, with the way round, is a word that keeps only that making's record.** It
leaves both sides of the first mark open. -/
theorem a_making_on_the_next_mark_with_the_way_round_is_a_word_that_keeps_only_that_makings_record
    (g : Fin 3) (t : Bool) (x : St) (hrun : SideOpen t (relay x.2)) :
    Executes step
        (Word.cons (Fr.cross g) (Word.cons (Fr.mk (g + 1) t) (Word.cons (Fr.cross (g + 1))
          (Word.cons (Fr.cross (g + 1 + 1)) (Word.nil (g + 1 + 1 + 1))))))
        x (afterAMakingOnTheNextMark g t x) ∧
      keptByFragments (Rec := fun _ => Rc) keptFrag g
        (Word.cons (Fr.cross g) (Word.cons (Fr.mk (g + 1) t) (Word.cons (Fr.cross (g + 1))
          (Word.cons (Fr.cross (g + 1 + 1)) (Word.nil (g + 1 + 1 + 1)))))) = {(g + 1, t)} ∧
      ∀ u : Bool, kindOf (afterAMakingOnTheNextMark g t x).2 (0, u) = false := by
  refine ⟨⟨(x.1, relay x.2), ⟨trivial, rfl⟩, made (g + 1) t (x.1, relay x.2), ⟨hrun, rfl⟩, _,
    ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, ?_, ?_⟩
  · simp [keptByFragments, keptFrag, kf]
  · intro u
    show kindOf (relay (relay (partOn t (relay x.2)))) (0, u) = false
    rw [the_kind_after_a_turn_is_the_kind_moved_on_one_mark,
      the_kind_after_a_turn_is_the_kind_moved_on_one_mark, the_kind_after_a_making t (relay x.2) hrun]
    show decide (((0 : Fin 3) + 1 + 1, u) = ((0 : Fin 3), !t)) = false
    apply decide_eq_false
    intro e
    have e1 : ((0 : Fin 3) + 1 + 1) = 0 := congrArg Prod.fst e
    exact absurd e1 (by decide)

/-- **The next mark is another mark.** -/
theorem the_next_mark_is_another_mark (g : Fin 3) (s t : Bool) : ((g, s) : Rc) ∉ ({(g + 1, t)} : Finset Rc) := by
  rw [Finset.mem_singleton]
  intro e
  have e1 : g = g + 1 := congrArg Prod.fst e
  exact counting_the_three_marks.2.2.2 g e1

/-- **From a state wholly on a side, either side of the next mark can be made.** -/
theorem from_a_state_wholly_on_a_side_either_side_of_the_next_mark_can_be_made (s t : Bool) (x : St)
    (hx : whollyOn s x) : SideOpen t (relay x.2) := by
  rw [← a_side_is_shut_iff_it_is_not_open]
  by_contra hne
  have h1 : kindOf x.2 (1, t) = true := by
    cases hb : shutOn t (relay x.2)
    · exact absurd hb hne
    · exact hb
  have h0 : kindOf x.2 (0, !s) = true := hx.2
  have hz : x.2 = ⟨0, 0, 0, 0⟩ :=
    two_sides_are_shut_only_where_nothing_is_held x.2 (0, !s) (1, t)
      (fun e => by
        have e1 : (0 : Fin 3) = 1 := congrArg Prod.fst e
        exact absurd e1 (by decide)) h0 h1
  have hs : SideOpen s x.2 := hx.1
  rw [hz] at hs
  cases s
  · exact hs.elim (fun h => h rfl) (fun h => h rfl)
  · exact hs.elim (fun h => h rfl) (fun h => h rfl)

/-- **A making on the next mark opens the other side of a held side.** -/
theorem a_making_on_the_next_mark_opens_the_other_side_of_a_held_side (g : Fin 3) (s t : Bool) (x : St)
    (hx : whollyOn s x) : otherShut s (afterAMakingOnTheNextMark g t x) = false :=
  (a_making_on_the_next_mark_with_the_way_round_is_a_word_that_keeps_only_that_makings_record g t x
    (from_a_state_wholly_on_a_side_either_side_of_the_next_mark_can_be_made s t x hx)).2.2 (!s)

/-- **The making of a side runs where it is open, keeps its record, and leaves what is held wholly on
it.** -/
theorem the_making_of_a_side_runs_where_it_is_open_keeps_its_record_and_leaves_what_is_held_wholly_on_it
    (g : Fin 3) (s : Bool) (y : St) (hy : SideOpen s y.2) :
    Executes step (Word.cons (Fr.mk g s) (Word.nil g)) y (made g s y) ∧
      keptByFragments (Rec := fun _ => Rc) keptFrag g (Word.cons (Fr.mk g s) (Word.nil g)) = {(g, s)} ∧
      whollyOn s (made g s y) := by
  refine ⟨⟨made g s y, ⟨hy, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · simp [keptByFragments, keptFrag, kf]
  · cases s
    · exact hy
    · exact hy
  · have h := congrFun (the_kind_after_a_making s y.2 hy) (0, !s)
    have h2 : kindOf (partOn s y.2) (0, !s) = true := by
      rw [h]
      exact decide_eq_true rfl
    exact h2

/-- **Some state is wholly on each side.** -/
theorem some_state_is_wholly_on_each_side (s : Bool) : ∃ x : St, whollyOn s x := by
  cases s
  · exact ⟨((fun _ => false), ⟨0, 0, 1, 0⟩), Or.inl (by decide), by decide⟩
  · exact ⟨((fun _ => false), ⟨1, 0, 0, 0⟩), Or.inl (by decide), by decide⟩

/-- **The hinge here: what maintains a held side against the makings on the next mark keeps its record.** -/
theorem in_the_mark_world_what_maintains_a_held_side_against_the_makings_on_the_next_mark_keeps_its_record
    {P : Type*} (g : Fin 3) (s : Bool) (word : P → Word Fr g g) (after : P → (St → St) → St → St)
    (hrun : ∀ p, ∀ t ∈ makingsOnTheNextMark g, ∀ x, whollyOn s x →
      Executes step (word p) (t x) (after p t x)) :
    ∀ p, APFPaper1.Enforce.MaintainsAgainst (makingsOnTheNextMark g) (whollyOn s) (otherShut s) (after p) →
      (g, s) ∈ keptByFragments (Rec := fun _ => Rc) keptFrag g (word p) := by
  intro p hp
  obtain ⟨x0, hx0⟩ := some_state_is_wholly_on_each_side s
  have ht : afterAMakingOnTheNextMark g true ∈ makingsOnTheNextMark g := ⟨true, rfl⟩
  have hm : otherShut s (after p (afterAMakingOnTheNextMark g true) x0) = otherShut s x0 :=
    hp _ ht x0 hx0
  have hbefore : otherShut s (afterAMakingOnTheNextMark g true x0) = false :=
    a_making_on_the_next_mark_opens_the_other_side_of_a_held_side g s true x0 hx0
  have hx0' : otherShut s x0 = true := hx0.2
  rw [hx0'] at hm
  have hex := hrun p _ ht x0 hx0
  have hkept := a_word_that_shuts_an_open_side_keeps_the_record_of_the_other_side g (!s) g (word p) _ _ hex
    (by
      rw [counting_the_three_marks.2.2.1 g]
      exact hbefore)
    (by
      rw [counting_the_three_marks.2.2.1 g]
      exact hm)
  rw [Bool.not_not] at hkept
  exact hkept

/-- **The making of the held side maintains it against the makings on the next mark.** So the hinge above is
not empty: there is a maintainer, its word runs after each strike, and by the hinge it keeps the record. -/
theorem the_making_of_the_held_side_maintains_it_against_the_makings_on_the_next_mark (g : Fin 3) (s : Bool) :
    (∀ t ∈ makingsOnTheNextMark g, ∀ x, whollyOn s x →
        Executes step (Word.cons (Fr.mk g s) (Word.nil g)) (t x) (made g s (t x))) ∧
      APFPaper1.Enforce.MaintainsAgainst (makingsOnTheNextMark g) (whollyOn s) (otherShut s)
        (fun t x => made g s (t x)) := by
  have hopen : ∀ t ∈ makingsOnTheNextMark g, ∀ x, whollyOn s x → SideOpen s (t x).2 := by
    intro t ht x hx
    obtain ⟨t', rfl⟩ := ht
    have h := (a_making_on_the_next_mark_with_the_way_round_is_a_word_that_keeps_only_that_makings_record g t' x
      (from_a_state_wholly_on_a_side_either_side_of_the_next_mark_can_be_made s t' x hx)).2.2 s
    exact (a_side_is_shut_iff_it_is_not_open s _).mp h
  constructor
  · intro t ht x hx
    exact (the_making_of_a_side_runs_where_it_is_open_keeps_its_record_and_leaves_what_is_held_wholly_on_it g s
      (t x) (hopen t ht x hx)).1
  · intro t ht x hx
    have h := (the_making_of_a_side_runs_where_it_is_open_keeps_its_record_and_leaves_what_is_held_wholly_on_it
      g s (t x) (hopen t ht x hx)).2.2
    have h1 : otherShut s (made g s (t x)) = true := h.2
    have h2 : otherShut s x = true := hx.2
    rw [h1, h2]

end APFSib.MakingHingeThm
