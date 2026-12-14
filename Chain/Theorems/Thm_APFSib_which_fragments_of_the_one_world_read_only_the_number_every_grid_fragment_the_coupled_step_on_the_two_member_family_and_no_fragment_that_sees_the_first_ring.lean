/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_which_fragments_of_the_one_world_read_only_the_number_every_grid_fragment_the_coupled_step_on_the_two_member_family_and_no_fragment_that_sees_the_first_ring
title: Which fragments of the one world read only the number: every grid fragment, the coupled step on the
 two-member family, and no fragment that sees the first ring
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 15:37: "Proceed", to this seat's next step (check which fragments of the
 original world read only the number). Used: the one world (APFOne: Fr, step, act, turnField); the knock of both
 places (APFMark.Wired.the_two_parts_after_knocks_of_both_places; APFMark.Inside.with_the_ring_settled_one_knock_is
 _a_quarter_turn_of_the_two_outputs); Seeker 090's two-member family (Seeker.Families090.paired90, built from
 Seeker.Settled.familyOf and Seeker.Load084.left84 and right84; Seeker.RingTest.state, readD, J, rev), lifted to the
 master by the builder (passes 516 to 518); row 528 (a family's number is its members' sum); this packet's
 nineteenth (a ring's number), twenty-third (Move, runMoves) and twenty-fourth (ReadsOnlyTheNumber) files.
 Basis line: built against master 4612d19, BASIS 58; bears on call 7, row 538's record premise and F1; no counted
 end imports it.
status: PROVED for the definitions supplied. Nothing here is an input.
statement: in words. Read the one world's states on a sector given by the marks (P), with the family read from the
 marks (F) and the rest the grid's state.
 1. (every_grid_fragment_reads_only_the_number) Every grid fragment reads only the number: it reads and changes the
    grid alone, and leaves the family as it is (the empty run of moves).
 2. (the_coupled_step_reads_only_the_number_where_the_reading_turns_with_it) The coupled step reads only the number
    wherever the family read from the marks turns with it as the knock of every ring of every member, on a sector it
    keeps.
 3. (state_held, knock_state, rev_J, state_marks, the_coupled_knock_turns_both_ways, paired90_after_the_coupled_knock,
    paired90_held) On Seeker 090's two-member family, read from the two held rings' ways x and y as (x, y) and
    (rev x, J y): its members are held, and the coupled knock does to it the knock of every ring of every member.
 4. (the_coupled_step_reads_only_the_number_on_the_two_member_family) So the coupled step reads only the number on
    that family, with both rings held.
 5. (the_two_member_familys_number_does_not_see_the_first_ring, one_oriented_multiplicity_on_one_second_ring) The
    two-member family's number does not see the first ring: its first-ring members are x and rev x, which cancel.
    So two memories with one second ring have families of one oriented multiplicity, whatever their first rings.
 6. (a_fragment_whose_running_tells_apart_two_states_that_differ_only_in_the_first_ring_does_not_read_only_the
    _number) So a fragment that runs from one held state and not from another, the two alike in the grid and in the
    second ring, does not read only the number on that family.
note: What it shows. On the one world read through Seeker 090's family: every grid fragment and the coupled step
 pass packet 24's test (F1's shape holds for them); any fragment whose running sees the first ring fails it. The
 family's number is blind to the first ring altogether (its two first-ring members are a way and its reverse), so
 a read of the first ring's output cells is such a fragment, by hand: rev flips both marks. That is where Seeker
 090's word breaks D-OM. Not by this file: the read's running typed against the marks world's words; the other
 wires of the marks world; a sector closed under every fragment. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_step_by_step_a_profile_is_made_of_its_successors_so_where_every_fragment_reads_only_the_number_and_moves_members_alike_families_of_one_oriented_multiplicity_are_one_object
import Theorems.Thm_APFSib_F2_the_readout_hword_is_exactly_D_OM_on_held_families_so_a_word_telling_two_of_one_oriented_multiplicity_apart_refutes_it_and_on_a_sector_it_is_the_sector_ends_premise
import Definitions.Def_APFSeeker_SharedWordsFromPairing90
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed

set_option autoImplicit false

namespace APFSib.MobiusOccupant.WhichFragments

open APFOccupant.AnyRings APFSib.MobiusOccupant.Readout APFSib.MobiusOccupant.StepByStep APFPaper5.K1.SideAndRing
open APFMark.Inside (twoModulators knockFirst knockSecond firstOf secondOf readsCell)

/-! ## The one world, in general -/

/-- 1. Every grid fragment reads only the number. -/
theorem every_grid_fragment_reads_only_the_number {n : ℕ} (P : ∀ b : APFOne.MCtx, APFMark.Words.St b → Prop)
    (F : ∀ b : APFOne.MCtx, APFMark.Words.St b → FamilyN n) {a a' : APFOne.GCtx} (b : APFOne.MCtx)
    (f : APFPaper6.TiedGrid.Fr a a') :
    ReadsOnlyTheNumber APFOne.step (fun g x => P g.2 x.2) (fun g x => F g.2 x.2)
      (fun (g : APFOne.Ctx) (x : APFOne.St g) => x.1) (APFOne.Fr.grid b f) := by
  refine ⟨[], fun _ r => APFPaper6.TiedGrid.runs f r, fun r => APFPaper6.TiedGrid.act f r, fun x hx => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨y, hr, -⟩
      exact hr
    · intro hr
      exact ⟨_, hr, rfl⟩
  · rintro y ⟨-, rfl⟩
    refine ⟨hx, ?_, rfl⟩
    show F b x.2 = (F b x.2).map (runMoves [])
    rw [runMoves_nil, List.map_id]

/-- 2. The coupled step reads only the number wherever the reading turns with it as the knock of every ring. -/
theorem the_coupled_step_reads_only_the_number_where_the_reading_turns_with_it {n : ℕ}
    (P : ∀ b : APFOne.MCtx, APFMark.Words.St b → Prop) (F : ∀ b : APFOne.MCtx, APFMark.Words.St b → FamilyN n)
    (a : APFOne.GCtx)
    (hF : ∀ z, P twoModulators z → F twoModulators (knockFirst (knockSecond z)) =
      (F twoModulators z).map (runMoves [(Sum.inr (Sum.inl (fun _ => true)) : Move n)]))
    (hP : ∀ z, P twoModulators z → P twoModulators (knockFirst (knockSecond z))) :
    ReadsOnlyTheNumber APFOne.step (fun g x => P g.2 x.2) (fun g x => F g.2 x.2)
      (fun (g : APFOne.Ctx) (x : APFOne.St g) => x.1) (APFOne.Fr.knockBoth a) := by
  refine ⟨[(Sum.inr (Sum.inl (fun _ => true)) : Move n)], fun _ _ => True, fun r => (r.1, APFOne.turnField r.2), fun x hx => ⟨?_, ?_⟩⟩
  · exact ⟨fun _ => trivial, fun _ => ⟨_, trivial, rfl⟩⟩
  · rintro y ⟨-, rfl⟩
    exact ⟨hP x.2 hx, hF x.2 hx, rfl⟩

/-! ## Seeker 090's two-member family -/

theorem state_held (u : Seeker.RingTest.D) : held (Seeker.RingTest.state u) := by
  unfold held
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

theorem knock_state (u : Seeker.RingTest.D) : knock (Seeker.RingTest.state u) = Seeker.RingTest.state (Seeker.RingTest.J u) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

theorem rev_J (u : Seeker.RingTest.D) : Seeker.RingTest.rev (Seeker.RingTest.J u) = Seeker.RingTest.J (Seeker.RingTest.rev u) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rfl

theorem state_marks (u : Seeker.RingTest.D) :
    (Seeker.RingTest.state u).2 3 = u.1 ∧ (Seeker.RingTest.state u).2 7 = u.2 := by
  rcases u with ⟨_ | _, _ | _⟩ <;> decide

/-- 3. With both rings held, the coupled knock turns both rings' ways by J. -/
theorem the_coupled_knock_turns_both_ways (m : Seeker.Contact.Memory)
    (h1 : held (readsCell (firstOf m))) (h2 : held (readsCell (secondOf m))) :
    Seeker.Load084.left84 (knockFirst (knockSecond m)) = Seeker.RingTest.J (Seeker.Load084.left84 m) ∧
      Seeker.Load084.right84 (knockFirst (knockSecond m)) = Seeker.RingTest.J (Seeker.Load084.right84 m) := by
  have hp := APFMark.Wired.the_two_parts_after_knocks_of_both_places 1 1 m
  simp only [Function.iterate_one] at hp
  have k1 := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h1
  have k2 := APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h2
  simp only [Seeker.Load084.left84, Seeker.Load084.right84, Seeker.RingTest.readD, Seeker.RingTest.J, hp.1, hp.2,
    k1.2.1, k1.2.2, k2.2.1, k2.2.2]
  exact ⟨trivial, trivial⟩

/-- 3. With both rings held, the coupled knock does to the two-member family the knock of every ring of every
member. -/
theorem paired90_after_the_coupled_knock (m : Seeker.Contact.Memory)
    (h1 : held (readsCell (firstOf m))) (h2 : held (readsCell (secondOf m))) :
    Seeker.Families090.paired90 (knockFirst (knockSecond m)) =
      (Seeker.Families090.paired90 m).map (runMoves [(Sum.inr (Sum.inl (fun _ => true)) : Move 2)]) := by
  obtain ⟨e1, e2⟩ := the_coupled_knock_turns_both_ways m h1 h2
  simp only [Seeker.Families090.paired90, e1, e2, Seeker.Settled.familyOf, List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · funext k
    fin_cases k <;> simp [runMoves, toN, knock_state]
  · funext k
    fin_cases k <;> simp [runMoves, toN, knock_state, rev_J]

/-- 3. The two-member family's members are held. -/
theorem paired90_held (m : Seeker.Contact.Memory) : HeldFam (Seeker.Families090.paired90 m) := by
  intro c hc k
  simp only [Seeker.Families090.paired90, Seeker.Settled.familyOf, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> fin_cases k <;> simp [toN, state_held]

/-- 4. So the coupled step reads only the number on the two-member family, with both rings held. -/
theorem the_coupled_step_reads_only_the_number_on_the_two_member_family
    (P : ∀ b : APFOne.MCtx, APFMark.Words.St b → Prop) (F : ∀ b : APFOne.MCtx, APFMark.Words.St b → FamilyN 2)
    (hFeq : ∀ z, F twoModulators z = Seeker.Families090.paired90 z)
    (hPeq : ∀ z, P twoModulators z ↔ held (readsCell (firstOf z)) ∧ held (readsCell (secondOf z)))
    (a : APFOne.GCtx) :
    ReadsOnlyTheNumber APFOne.step (fun g x => P g.2 x.2) (fun g x => F g.2 x.2)
      (fun (g : APFOne.Ctx) (x : APFOne.St g) => x.1) (APFOne.Fr.knockBoth a) := by
  apply the_coupled_step_reads_only_the_number_where_the_reading_turns_with_it
  · intro z hz
    obtain ⟨h1, h2⟩ := (hPeq z).1 hz
    rw [hFeq, hFeq]
    exact paired90_after_the_coupled_knock z h1 h2
  · intro z hz
    obtain ⟨h1, h2⟩ := (hPeq z).1 hz
    rw [hPeq]
    have hp := APFMark.Wired.the_two_parts_after_knocks_of_both_places 1 1 z
    simp only [Function.iterate_one] at hp
    rw [hp.1, hp.2]
    exact ⟨(APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h1).1,
      (APFMark.Inside.with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs _ h2).1⟩

/-- 5. The two-member family's number does not see the first ring. -/
theorem the_two_member_familys_number_does_not_see_the_first_ring (x x' y : Seeker.RingTest.D) :
    numN (tallyN ((Seeker.Settled.familyOf x y).map toN)) = numN (tallyN ((Seeker.Settled.familyOf x' y).map toN)) := by
  rw [a_familys_number_is_its_members_sum, a_familys_number_is_its_members_sum]
  funext k
  simp only [Seeker.Settled.familyOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Pi.add_apply]
  rw [Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way,
    Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way,
    Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way,
    Calibration.a_contexts_ring_number_is_one_plus_i_times_the_raw_unit_of_its_way]
  fin_cases k
  · simp only [toN, Fin.zero_eta, Matrix.cons_val_zero, (state_marks _).1, (state_marks _).2]
    rcases x with ⟨_ | _, _ | _⟩ <;> rcases x' with ⟨_ | _, _ | _⟩ <;> decide
  · rfl

/-- 5. So two memories with one second ring have families of one oriented multiplicity. -/
theorem one_oriented_multiplicity_on_one_second_ring (m m' : Seeker.Contact.Memory)
    (h : Seeker.Load084.right84 m = Seeker.Load084.right84 m') :
    APFOriented.omult oppN (tallyN (Seeker.Families090.paired90 m)) =
      APFOriented.omult oppN (tallyN (Seeker.Families090.paired90 m')) := by
  apply (one_number_exactly_when_one_oriented_multiplicity _ _).1
  simp only [Seeker.Families090.paired90]
  rw [h]
  exact the_two_member_familys_number_does_not_see_the_first_ring _ _ _

/-- 6. A fragment that runs from one held state and not another, alike in the grid and the second ring, does not
read only the number on the two-member family. -/
theorem a_fragment_whose_running_tells_apart_two_states_that_differ_only_in_the_first_ring_does_not_read_only_the_number
    (P : ∀ b : APFOne.MCtx, APFMark.Words.St b → Prop) (F : ∀ b : APFOne.MCtx, APFMark.Words.St b → FamilyN 2)
    (hFeq : ∀ z, F twoModulators z = Seeker.Families090.paired90 z) {a : APFOne.GCtx} {h : APFOne.Ctx}
    (f : APFOne.Fr (a, twoModulators) h) (x x' : APFOne.St (a, twoModulators))
    (hx : P twoModulators x.2) (hx' : P twoModulators x'.2) (hrest : x.1 = x'.1)
    (hright : Seeker.Load084.right84 x.2 = Seeker.Load084.right84 x'.2)
    (hrun : (∃ y, APFOne.step _ _ f x y) ∧ ¬ (∃ y, APFOne.step _ _ f x' y)) :
    ¬ ReadsOnlyTheNumber APFOne.step (fun g x => P g.2 x.2) (fun g x => F g.2 x.2)
      (fun (g : APFOne.Ctx) (x : APFOne.St g) => x.1) f := by
  rintro ⟨run, G, T, hf⟩
  have g1 := ((hf x hx).1).1 hrun.1
  have hn : numN (tallyN (F twoModulators x.2)) = numN (tallyN (F twoModulators x'.2)) := by
    rw [hFeq, hFeq]
    exact (one_number_exactly_when_one_oriented_multiplicity _ _).2 (one_oriented_multiplicity_on_one_second_ring _ _ hright)
  have g1' : G (numN (tallyN (F twoModulators x'.2))) x'.1 := by
    rw [← hn, ← hrest]
    exact g1
  exact hrun.2 (((hf x' hx').1).2 g1')

end APFSib.MobiusOccupant.WhichFragments
