/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper5_K3_where_a_way_that_keeps_no_record_erases_nothing_and_has_such_a_way_back_no_such_way_joins_two_rooms_of_different_size_so_rooms_are_joined_only_by_ways_that_keep_a_record
title: Where a way that keeps no record erases nothing, and each such way of a family has such a way back, no such
 way joins two rooms of different size; so in a family whose room has no bound, rooms of different size are
 joined only by ways that keep a record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:43 Pacific: "yes", to this seat's offer of 14:42 to
 copy Sib's remaining gate-clean files into the tree and to type how his ruling of 18 November 16:58 HST meets row
 360, so that the call on a family can be put with Sib's missing clause in it. A direction; not a ruling. His
 rulings of 2026-11-18 by the pull-back seat's records: 14:37 HST, "a process that keeps no record erases
 nothing"; 15:17 HST, a context has finitely many held states and a continuum comes only through a family of
 finer resolutions; 15:39 HST, a family of finer resolutions is more contexts joined by ways between them;
 16:58 HST, every way in a family that keeps no record has a way back that keeps no record. The pull-back seat's
 pass 131 (Thm_APFPaper5_K3_a_family_of_contexts, IsRecordFreeWay and IsFamilyOfContexts) is NOT in this tree
 and is not imported; this file types its conclusion afresh on its own hypotheses. Record 106 (each held way
 uses epsilon of its context's capacity) and row 360 (a room of N ways holds on a heading exactly the
 differences of size at most N). Imported: Sib's file of 14:35 (APFSib.StatesAndTallies), whose statement 5 (a
 larger room holds more differences on a heading) is used and whose statements 6 to 8 this file builds on.
status: PROVED on named hypotheses. (herase) a way that keeps no record is one to one: the ruling of 14:37 HST,
 this seat's typing. (hback) every way of the family that keeps no record has a way back that keeps no record:
 one typed form of the ruling of 16:58 HST, NOT RULED as the form. (hS) a context's held states on a heading
 are as many as the differences its room allows: the reading this seat gave Sib at 14:42. Nothing is derived
 from the six inputs.
statement: in words.
 1. (no_way_that_keeps_no_record_joins_two_contexts_of_a_family_that_hold_different_numbers_of_states) Under
    herase and hback, no way that keeps no record runs between two contexts of a family that hold different
    numbers of states, in either direction.
 2. (no_way_that_keeps_no_record_joins_two_rooms_of_different_size) With hS, none runs between two contexts
    whose rooms differ.
 3. (where_the_room_has_no_bound_each_context_has_another_that_no_way_keeping_no_record_joins) Where the room
    across the family has no bound, each context has another, of larger room, that no way keeping no record
    joins to it, in either direction.
 4. (control_with_one_room_a_way_that_keeps_no_record_and_its_way_back_can_run) Control: between two contexts of
    one room, the identity on their states is one to one both ways, so the hypotheses do not forbid such ways.
note: What it shows. With the rulings of 14:37 and 16:58 as typed here, and with room as record 106 gives it, the
 ways that join a context to one of another room keep a record: going finer or coarser is a making, and by
 Sib's statement 7 a way down bills at least epsilon. So of Sib's three answers of 14:18 (nothing, a step that
 keeps a record, a way that keeps no record), the third is shut out by the rulings as typed, and the ruling of
 15:39 HST, that a family's contexts are joined by ways, shuts out the first wherever two rooms of a family are
 joined at all. What it does not show: that the family exists, that its room has no bound, or that any way
 joins two of its contexts. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_what_can_follow_in_a_room_tells_tallies_of_different_count_apart_one_tally_at_two_places_exchanged_is_one_state_and_a_way_from_a_finer_room_to_a_coarser_takes_two_states_to_one

set_option autoImplicit false

namespace APFPaper5.K3.RoomsJoinedByMakings

/-- **1. No way that keeps no record joins two contexts that hold different numbers of states.** -/
theorem no_way_that_keeps_no_record_joins_two_contexts_of_a_family_that_hold_different_numbers_of_states
    {Ctx : Type*} (S : Ctx → Type*) [∀ c, Fintype (S c)]
    (recordFree : ∀ {c c' : Ctx}, (S c → S c') → Prop)
    (herase : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → Function.Injective f)
    (hback : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → ∃ g : S c' → S c, recordFree g)
    (c c' : Ctx) (hcard : Fintype.card (S c) ≠ Fintype.card (S c')) :
    ¬ ∃ f : S c → S c', recordFree f := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := hback f hf
  have h1 := Fintype.card_le_of_injective f (herase f hf)
  have h2 := Fintype.card_le_of_injective g (herase g hg)
  omega

/-- **2. None runs between two contexts whose rooms differ.** -/
theorem no_way_that_keeps_no_record_joins_two_rooms_of_different_size
    {Ctx : Type*} (S : Ctx → Type*) [∀ c, Fintype (S c)] (room : Ctx → ℕ)
    (hS : ∀ c, Fintype.card (S c) =
      (((Finset.Icc (-(room c : ℤ)) (room c)) ×ˢ (Finset.Icc (-(room c : ℤ)) (room c))).filter
        (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ room c)).card)
    (recordFree : ∀ {c c' : Ctx}, (S c → S c') → Prop)
    (herase : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → Function.Injective f)
    (hback : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → ∃ g : S c' → S c, recordFree g)
    (c c' : Ctx) (hroom : room c ≠ room c') :
    ¬ ∃ f : S c → S c', recordFree f := by
  apply no_way_that_keeps_no_record_joins_two_contexts_of_a_family_that_hold_different_numbers_of_states
    S recordFree herase hback c c'
  rw [hS c, hS c']
  rcases lt_or_gt_of_ne hroom with h | h
  · exact (APFSib.StatesAndTallies.a_larger_room_holds_more_differences_on_a_heading _ _ h).ne
  · exact (APFSib.StatesAndTallies.a_larger_room_holds_more_differences_on_a_heading _ _ h).ne'

/-- **3. Where the room has no bound, each context has another of larger room that no way keeping no record
joins to it, in either direction.** -/
theorem where_the_room_has_no_bound_each_context_has_another_that_no_way_keeping_no_record_joins
    {Ctx : Type*} (S : Ctx → Type*) [∀ c, Fintype (S c)] (room : Ctx → ℕ)
    (hS : ∀ c, Fintype.card (S c) =
      (((Finset.Icc (-(room c : ℤ)) (room c)) ×ˢ (Finset.Icc (-(room c : ℤ)) (room c))).filter
        (fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs ≤ room c)).card)
    (recordFree : ∀ {c c' : Ctx}, (S c → S c') → Prop)
    (herase : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → Function.Injective f)
    (hback : ∀ {c c' : Ctx} (f : S c → S c'), recordFree f → ∃ g : S c' → S c, recordFree g)
    (hnobound : ∀ B : ℕ, ∃ c, B ≤ room c) (c : Ctx) :
    ∃ c' : Ctx, room c < room c' ∧ (¬ ∃ f : S c → S c', recordFree f) ∧ (¬ ∃ g : S c' → S c, recordFree g) := by
  obtain ⟨c', hc'⟩ := hnobound (room c + 1)
  have hlt : room c < room c' := by omega
  refine ⟨c', hlt, ?_, ?_⟩
  · exact no_way_that_keeps_no_record_joins_two_rooms_of_different_size S room hS recordFree herase hback c c'
      hlt.ne
  · exact no_way_that_keeps_no_record_joins_two_rooms_of_different_size S room hS recordFree herase hback c' c
      hlt.ne'

/-- **4. Control: between two contexts of one room, ways one to one both ways run.** -/
theorem control_with_one_room_a_way_that_keeps_no_record_and_its_way_back_can_run
    {A : Type*} [Fintype A] : ∃ f : A → A, ∃ g : A → A, Function.Injective f ∧ Function.Injective g :=
  ⟨id, id, Function.injective_id, Function.injective_id⟩

end APFPaper5.K3.RoomsJoinedByMakings
