/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 737; research, record 196)
name: APFOne_B29d_the_bill_the_occupants_protocol_with_a_runs_word_appended_keeps_its_three_records_and_one_per_making_and_is_in_the_class_exactly_when_the_capacity_covers_that
title: B29d. The bill: the occupant's protocol with a run's word appended keeps its three records and the run's
 makings' records, at most one per hop; and it is in the class exactly when the capacity covers that
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 13:13 Pacific: "yes", to go on to B29d (TARGET by the builder, B29,
 12:01: step 4, (d) the whole bill). Used: B29a to B29c (rows 1595 to 1598); the one world's capacity and bill
 (APFOne: cap, calibration, resource, InClass); what a protocol of parts keeps where the coupled step lives; the two
 modulators' capacity is two.
status: PROVED for the one world as supplied; research row under record 196. No claim beyond the statement.
statement: (1) The occupant's protocol keeps three records: the pair's record at p0 and both modulators' places.
 (2) A run's word keeps only ways' records, so none of the three. (3) So the occupant's protocol with a run's carried
 word appended keeps three records plus the run's own, at most one per hop. (4) Its bill is three plus the number of
 the run's records; the capacity at gTwo is the grid's plus two. (5) For a run with every side open, the appended
 word is in the one world's class at gTwo from the occupant's state exactly when three plus the number of the run's
 records is at most the grid's capacity plus two. (6) So it is in the class when the grid's capacity is at least the
 run's length plus one; and only when the grid's capacity is at least the number of the run's records plus one.
 (7) With one hop appended, of either way on either side, it is in the class exactly when the grid's capacity is at
 least two.
note: This is B29d. With rows 1595 to 1598 it completes the four steps of the B29 target as typed: the moves as the
 one world's words at gTwo, from the occupant, with its full task (said of what the appended word keeps) and whole
 bill. Not by this file: the dictionary (record 197, A18) stays a choice; the field before the occupant's making is
 supplied; moving the world as a native fragment is not touched; whether this meets the Auditor's item on binding to
 the original occupant is the Auditor's to read. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_B29c_from_the_occupant_at_gTwo_the_families_are_the_runs_from_its_tied_joint_and_its_protocol_with_a_runs_word_appended_still_keeps_the_three_it_carries

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6
open APFSib.MobiusOccupant.JointRuns

namespace APFOne.TiedHops

/-- 1. The occupant's protocol keeps three records: the pair's record at `p0` and both modulators' places. -/
theorem the_occupants_protocol_keeps_the_pairs_record_and_both_places (p0 : V3) :
    keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo (APFOne.pKeepTwo p0).val.2 =
      insert (Sum.inl (TiedGrid.pairRec (0, 0) p0 false))
        ((Finset.univ : Finset (Fin (APFMark.Inside.twoModulators.dims.1 + 1))).map (APFOne.inrE APFOne.gTwo)) := by
  ext r
  refine (APFOne.what_a_protocol_of_parts_keeps_where_the_coupled_step_lives p0 true Finset.univ r).trans ?_
  simp [APFOne.inrE, eq_comm]

theorem the_occupants_protocol_keeps_three_records (p0 : V3) :
    (keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo (APFOne.pKeepTwo p0).val.2).card = 3 := by
  rw [the_occupants_protocol_keeps_the_pairs_record_and_both_places, Finset.card_insert_of_notMem,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · rfl
  · simp [APFOne.inrE]

/-- 2. A run's word keeps only ways' records. -/
theorem a_runs_word_keeps_only_ways_records (g0 : TiedGrid.Ctx) (h : List (Bool × Bool)) :
    ∀ (c : TiedGrid.Ctx) (o : V3 × V3),
      ∀ r ∈ keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0 (jointRunWord c o h).2,
        ∃ rw : TwoWaysGrid.Rc, r = Sum.inl rw := by
  induction h with
  | nil =>
    intro c o r hr
    simp [jointRunWord, keptByFragments] at hr
  | cons hd t ih =>
    intro c o r hr
    obtain ⟨w, s⟩ := hd
    have hr' : r ∈ TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) ∪
        (TiedGrid.keptFrag g0 (nextCtx w c) (nextCtx w c)
          (TiedGrid.Fr.mk (nextCtx w c) w (placeOf w (movePair w (axisAfter w c) s o)) s) ∪
        keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag g0
          (jointRunWord (nextCtx w c) (movePair w (axisAfter w c) s o) t).2) := hr
    have ht : TiedGrid.keptFrag g0 c (nextCtx w c) (tickOf w c) = ∅ := a_ways_tick_keeps_no_record w c
    rw [ht, Finset.empty_union, Finset.mem_union] at hr'
    rcases hr' with hm | hm
    · have hm' : r ∈ ({TiedGrid.wayRec w (nextCtx w c) (placeOf w (movePair w (axisAfter w c) s o)) s} :
          Finset TiedGrid.Rc) := hm
      exact ⟨_, Finset.mem_singleton.mp hm'⟩
    · exact ih _ _ r hm

/-- 3. So the occupant's protocol with a run's carried word appended keeps three records plus the run's own. -/
theorem the_appended_word_keeps_three_records_plus_the_runs_own (p0 : V3) (h : List (Bool × Bool)) :
    (keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
        ((APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2))).card =
      3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
        (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card := by
  rw [the_occupants_protocol_with_a_runs_word_appended_keeps_what_each_keeps,
    APFOne.a_carried_grid_word_keeps_what_it_keeps_alone, Finset.card_union_of_disjoint,
    the_occupants_protocol_keeps_three_records, Finset.card_map]
  rw [Finset.disjoint_left]
  intro r hr hr2
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hr2
  obtain ⟨rw, rfl⟩ := a_runs_word_keeps_only_ways_records APFOne.gTwo.1 h APFOne.gTwo.1 (p0, p0) g hg
  rw [the_occupants_protocol_keeps_the_pairs_record_and_both_places] at hr
  simp [APFOne.inlE, APFOne.inrE, TiedGrid.pairRec] at hr

/-- 3. The run's own records are at most one per hop. -/
theorem the_runs_own_records_are_at_most_one_per_hop (p0 : V3) (h : List (Bool × Bool)) :
    (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
      (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card ≤ h.length :=
  a_joint_runs_word_keeps_at_most_one_record_per_hop APFOne.gTwo.1 h APFOne.gTwo.1 (p0, p0)

/-- 4. The capacity at `gTwo` is the grid's plus two. -/
theorem the_capacity_at_gTwo_is_the_grids_plus_two (C : NNReal) : APFOne.cap C APFOne.gTwo = C + 2 := by
  show C + APFMark.Words.cap APFMark.Inside.twoModulators = C + 2
  rw [APFOne.the_two_modulators_capacity]

/-- 4. The appended word's bill is three plus the number of the run's records. -/
theorem the_appended_words_bill (p0 : V3) (h : List (Bool × Bool)) :
    APFOne.calibration APFOne.gTwo (APFOne.resource APFOne.gTwo
        ⟨((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2), (APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)⟩) =
      ((3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
        (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : ℕ) : NNReal) := by
  show (((keptByFragments (Rec := APFOne.Rec) APFOne.keptFrag APFOne.gTwo
      ((APFOne.pKeepTwo p0).val.2.append
        (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2))).card : ℕ) : NNReal) = _
  rw [the_appended_word_keeps_three_records_plus_the_runs_own]

/-- 5. For a run with every side open, the appended word is in the one world's class at `gTwo` from the occupant's
state exactly when three plus the number of the run's records is at most the grid's capacity plus two. -/
theorem the_appended_word_is_in_the_class_exactly_when_the_capacity_covers_its_bill (C : NNReal) (p0 : V3)
    (h : List (Bool × Bool)) (hall : AllOpenJ TwoWays.singlet h) :
    APFOne.InClass C APFOne.gTwo (APFOne.occTwo p0)
        ⟨((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2), (APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)⟩ ↔
      ((3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
        (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : ℕ) : NNReal) ≤ C + 2 := by
  rw [← the_appended_words_bill, ← the_capacity_at_gTwo_is_the_grids_plus_two]
  constructor
  · exact fun hc => hc.2
  · intro hb
    obtain ⟨⟨Z, hZ, -⟩, -⟩ := the_occupants_protocol_with_a_runs_word_appended_runs_and_still_keeps_the_three p0 h hall
    exact ⟨⟨Z, hZ⟩, hb⟩

/-- 6. So it is in the class when the grid's capacity is at least the run's length plus one. -/
theorem the_appended_word_is_in_the_class_when_the_capacity_is_at_least_the_runs_length_plus_one (C : NNReal)
    (p0 : V3) (h : List (Bool × Bool)) (hall : AllOpenJ TwoWays.singlet h) (hC : (h.length : NNReal) + 1 ≤ C) :
    APFOne.InClass C APFOne.gTwo (APFOne.occTwo p0)
      ⟨((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2), (APFOne.pKeepTwo p0).val.2.append
        (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)⟩ := by
  refine (the_appended_word_is_in_the_class_exactly_when_the_capacity_covers_its_bill C p0 h hall).2 ?_
  have hk := the_runs_own_records_are_at_most_one_per_hop p0 h
  have h1 : ((3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
      (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : ℕ) : NNReal) ≤ (h.length : NNReal) + 1 + 2 := by
    have : 3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
        (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card ≤ h.length + 1 + 2 := by omega
    exact_mod_cast this
  exact h1.trans (add_le_add hC le_rfl)

/-- 6. And only when the grid's capacity is at least the number of the run's records plus one. -/
theorem the_appended_word_is_in_the_class_only_when_the_capacity_is_at_least_the_runs_records_plus_one
    (C : NNReal) (p0 : V3) (h : List (Bool × Bool))
    (hc : APFOne.InClass C APFOne.gTwo (APFOne.occTwo p0)
      ⟨((jointRunWord APFOne.gTwo.1 (p0, p0) h).1, APFOne.gTwo.2), (APFOne.pKeepTwo p0).val.2.append
        (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) h).2)⟩) :
    ((keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
      (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : NNReal) + 1 ≤ C := by
  have hb := hc.2
  rw [the_appended_words_bill, the_capacity_at_gTwo_is_the_grids_plus_two] at hb
  have e : ((3 + (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
      (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : ℕ) : NNReal) =
        ((keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
          (jointRunWord APFOne.gTwo.1 (p0, p0) h).2).card : NNReal) + 1 + 2 := by
    push_cast; ring
  rw [e] at hb
  exact le_of_add_le_add_right hb

theorem one_hops_word_keeps_one_record (w s : Bool) (p0 : V3) :
    (keptByFragments (Rec := fun _ => TiedGrid.Rc) TiedGrid.keptFrag APFOne.gTwo.1
      (jointRunWord APFOne.gTwo.1 (p0, p0) [(w, s)]).2).card = 1 := by
  show (TiedGrid.keptFrag APFOne.gTwo.1 APFOne.gTwo.1 (nextCtx w APFOne.gTwo.1) (tickOf w APFOne.gTwo.1) ∪
    (TiedGrid.keptFrag APFOne.gTwo.1 _ _ (TiedGrid.Fr.mk (nextCtx w APFOne.gTwo.1) w
      (placeOf w (movePair w (axisAfter w APFOne.gTwo.1) s (p0, p0))) s) ∪ ∅)).card = 1
  have ht : TiedGrid.keptFrag APFOne.gTwo.1 APFOne.gTwo.1 (nextCtx w APFOne.gTwo.1) (tickOf w APFOne.gTwo.1) = ∅ :=
    a_ways_tick_keeps_no_record w _
  rw [ht, Finset.empty_union, Finset.union_empty]
  exact Finset.card_singleton _

/-- 7. With one hop appended, of either way on either side, the occupant's protocol is in the class exactly when the
grid's capacity is at least two. -/
theorem with_one_hop_appended_the_occupants_protocol_is_in_the_class_exactly_when_the_capacity_is_at_least_two
    (C : NNReal) (p0 : V3) (w s : Bool) :
    APFOne.InClass C APFOne.gTwo (APFOne.occTwo p0)
        ⟨((jointRunWord APFOne.gTwo.1 (p0, p0) [(w, s)]).1, APFOne.gTwo.2), (APFOne.pKeepTwo p0).val.2.append
          (APFOne.liftGrid APFOne.gTwo.2 (jointRunWord APFOne.gTwo.1 (p0, p0) [(w, s)]).2)⟩ ↔ 2 ≤ C := by
  rw [the_appended_word_is_in_the_class_exactly_when_the_capacity_covers_its_bill C p0 [(w, s)]
    ⟨each_ways_hop_on_either_side_carries_the_tied_joint_to_something w s, trivial⟩,
    one_hops_word_keeps_one_record]
  have e : ((3 + 1 : ℕ) : NNReal) = 2 + 2 := by norm_num
  rw [e]
  exact ⟨le_of_add_le_add_right, fun hC => add_le_add hC le_rfl⟩

end APFOne.TiedHops
