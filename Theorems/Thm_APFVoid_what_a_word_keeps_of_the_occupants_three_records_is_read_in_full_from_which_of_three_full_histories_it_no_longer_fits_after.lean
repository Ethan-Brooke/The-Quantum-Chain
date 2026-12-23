/-
name: APFVoid_what_a_word_keeps_of_the_occupants_three_records_is_read_in_full_from_which_of_three_full_histories_it_no_longer_fits_after
title: What a word keeps of the occupant's three records is read in full from which of three full histories it no longer fits after
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a word that fits after the occupant's own history, and after each of the three that miss one record when one unit more is given.
 1. failed_iff_kept, recovered_charge, recovered_count, recognize_unit: it fails after the history that misses a record exactly when it keeps that record; so all its records and their number are read.
 2. parts_eligible, all_parts_responses, every_response: the eight original part protocols give all eight answers.
 3. append_responses, compose_parts, empty_responses: the answers of two words in a row are put together.
 4. same_pair_class: two different words with one answer.
note: No record is named in the test. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWordTriedAfterTheOccupantsHistoryAndAfterThreeThatMissOneRecord
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories

set_option autoImplicit false

namespace Astra.RecognizeProbe097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

private theorem cap_one : cap 1 gTwo = 3 := by
  change (1 : NNReal) + ((1 + 1 : ℕ) : NNReal) = 3
  norm_num

private theorem cap_two : cap 2 gTwo = 4 := by
  change (2 : NNReal) + ((1 + 1 : ℕ) : NNReal) = 4
  norm_num

private theorem budget {k : Ctx} (c : NNReal) (m : Option Carried) (q : Word Fr gTwo k) :
    fits c m q ↔ raw m q ∧ (((charge (history m) ∪ charge q).card : ℕ) : NNReal) ≤ cap c gTwo := by
  change (_ ∧ ((charge ((history m).append q)).card : NNReal) ≤ _) ↔ _
  rw [charge_append]
  rfl

private theorem at_three {k : Ctx} (m : Option Carried) (q : Word Fr gTwo k) (run : raw m q) :
    fits 1 m q ↔ charge q ⊆ charge (history m) := by
  rw [budget, and_iff_right run, cap_one]
  change (((charge (history m) ∪ charge q).card : ℕ) : NNReal) ≤ ((3 : ℕ) : NNReal) ↔ _
  rw [Nat.cast_le, ← history_full m]
  constructor
  · intro bound
    have eq := Finset.eq_of_subset_of_card_le Finset.subset_union_left bound
    exact Finset.Subset.trans Finset.subset_union_right eq.symm.subset
  · intro h
    rw [Finset.union_eq_left.mpr h]

private theorem base_contains {r : Rec gTwo} (h : r ∈ charge (history none)) :
    ∃ i, r = record i := by
  have keys : charge (history none) = {record .pair, record .first, record .second} := by
    rw [history_charge]; decide
  rw [keys] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with e | e | e
  · exact ⟨.pair, e⟩
  · exact ⟨.first, e⟩
  · exact ⟨.second, e⟩

private theorem omitted (j i : Carried) :
    record j ∈ charge (history (some i)) ↔ j ≠ i := by
  rw [history_charge]; cases j <;> cases i <;> decide

private theorem baseline_bound {k : Ctx} {q : Word Fr gTwo k} (yes : fits 1 none q) :
    charge q ⊆ charge (history none) :=
  (at_three none q ((budget _ _ _).mp yes).1).mp yes

/-- A failed omission with a positive higher-budget control reports membership
    in the candidate's own original whole-word charge. -/
theorem failed_iff_kept {k : Ctx} {q : Word Fr gTwo k} (ok : eligible q) (i : Carried) :
    ¬ fits 1 (some i) q ↔ record i ∈ charge q := by
  classical
  have rawRun := ((budget _ _ _).mp (ok.2 i)).1
  rw [at_three _ _ rawRun]
  have sub : charge q ⊆ charge (history (some i)) ↔ record i ∉ charge q := by
    constructor
    · intro incl mem
      exact ((omitted i i).mp (incl mem)) rfl
    · intro absent r mem
      obtain ⟨j, rfl⟩ := base_contains (baseline_bound ok.1 mem)
      exact (omitted j i).mpr (fun eq => absent (eq ▸ mem))
  rw [sub, not_not]

private theorem failure_mem {k : Ctx} (q : Word Fr gTwo k) (i : Carried) :
    i ∈ failures q ↔ ¬ fits 1 (some i) q := by
  classical
  have listed : i ∈ trials := by cases i <;> decide
  simp [failures, listed]

/-- On the eligible sector the omission responses recover the entire charge,
    including its size. Physical addresses occur only in the validation. -/
theorem recovered_charge {k : Ctx} {q : Word Fr gTwo k} (ok : eligible q) :
    (failures q).image record = charge q := by
  ext r
  constructor
  · intro mem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp mem
    exact (failed_iff_kept ok i).mp ((failure_mem q i).mp hi)
  · intro mem
    obtain ⟨i, rfl⟩ := base_contains (baseline_bound ok.1 mem)
    exact Finset.mem_image_of_mem _ ((failure_mem q i).mpr ((failed_iff_kept ok i).mpr mem))

theorem recovered_count {k : Ctx} {q : Word Fr gTwo k} (ok : eligible q) :
    (failures q).card = (charge q).card := by
  have inj : Function.Injective record := by intro a b; cases a <;> cases b <;> decide
  rw [← recovered_charge ok, Finset.card_image_of_injective _ inj]

theorem recognize_unit {k : Ctx} (q : Word Fr gTwo k) :
    unitProbe q ↔ eligible q ∧ (charge q).card = 1 := by
  constructor <;> rintro ⟨ok, count⟩
  · exact ⟨ok, (recovered_count ok).symm.trans count⟩
  · exact ⟨ok, (recovered_count ok).trans count⟩

-- Certify the observable domain for physically runnable words on the three
-- carried keys. The higher allowance changes only the whole-word budget.

private theorem pool_bound (m : Option Carried) : charge (history m) ⊆ pool := by
  rw [history_charge]
  cases m with
  | none => decide
  | some i => cases i <;> decide

private theorem controlled {k : Ctx} {q : Word Fr gTwo k}
    (bound : charge q ⊆ charge (history none)) (runs : ∀ m, raw m q) : eligible q := by
  refine ⟨(at_three _ _ (runs none)).mpr bound, ?_⟩
  intro i
  apply (budget 2 _ _).mpr
  refine ⟨runs _, ?_⟩
  have sub := Finset.union_subset (pool_bound (some i)) (Finset.Subset.trans bound (pool_bound none))
  have count := Finset.card_le_card sub
  have four : pool.card = 4 := by decide
  rw [four] at count
  rw [cap_two]
  exact_mod_cast count

private theorem parts_member (g : Bool) (H : Finset Place) (r : Rec gTwo) :
    r ∈ charge (parts g H) ↔
      (g = true ∧ r = Sum.inl pairAddress) ∨ (∃ i ∈ H, r = Sum.inr i) := by
  cases g
  · exact what_a_protocol_of_parts_keeps_where_the_coupled_step_lives site false H r
  · exact what_a_protocol_of_parts_keeps_where_the_coupled_step_lives site true H r

private theorem parts_bound (g : Bool) (H : Finset Place) :
    charge (parts g H) ⊆ charge (history none) := by
  intro r mem
  rcases (parts_member g H r).mp mem with ⟨_, rfl⟩ | ⟨i, _, rfl⟩
  · rw [history_charge]; decide
  · rw [history_charge]; fin_cases i <;> decide

private theorem run_parts_from (g : Bool) (H : Finset Place) (z : St gTwo)
    (book : z.1.1 pairAddress = true) :
    ∃ y, Executes step (parts g H) z y ∧ y.1.1 pairAddress = true := by
  cases g
  · exact ⟨_, ⟨_, ⟨trivial, rfl⟩, rfl⟩, book⟩
  · exact ⟨_, ⟨z, ⟨book, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, book⟩

private theorem parts_raw (g : Bool) (H : Finset Place) (m : Option Carried) : raw m (parts g H) := by
  obtain ⟨z, prior, book⟩ := history_runs m
  obtain ⟨y, next, _⟩ := run_parts_from g H z book
  exact ⟨y, (executes_append step _ _ _ _).mpr ⟨z, prior, next⟩⟩

theorem parts_eligible (g : Bool) (H : Finset Place) : eligible (parts g H) :=
  controlled (parts_bound g H) (parts_raw g H)

/-- Applies to all eight original parts protocols. This is a validation of the
    recovered answers against the independent physical choice of parts. -/
theorem all_parts_responses (g : Bool) (H : Finset Place) :
    failures (parts g H) = selectedParts g H := by
  ext i
  rw [failure_mem, failed_iff_kept (parts_eligible _ _), parts_member]
  simp only [selectedParts, Finset.mem_filter]
  cases i <;> simp [trials, record]

/-- Every subset of the three omission responses occurs in that grammar. -/
theorem every_response (S : Finset Carried) :
    ∃ (g : Bool) (H : Finset Place), eligible (parts g H) ∧ failures (parts g H) = S := by
  let H : Finset Place := Finset.univ.filter (fun i => (if i = 0 then Carried.first else .second) ∈ S)
  refine ⟨decide (.pair ∈ S), H, parts_eligible _ _, ?_⟩
  rw [all_parts_responses]
  ext t
  have dims : APFMark.Inside.twoModulators.dims.1 ≠ 0 := by decide
  cases t <;> simp [selectedParts, trials, H, dims]

/-- The observed response sets compose by union whenever the three whole
    words pass the controls. This conclusion speaks only about admissions. -/
theorem append_responses (p q : LocalWord) (hp : eligible p) (hq : eligible q)
    (hpq : eligible (p.append q)) :
    failures (p.append q) = failures p ∪ failures q := by
  ext i
  simp only [Finset.mem_union, failure_mem, failed_iff_kept hp, failed_iff_kept hq,
    failed_iff_kept hpq, charge_append, Finset.mem_union]

/-- On actual parts words the original executions supply the controls even
    for the concatenation. No compatibility assumption is passed by callers. -/
theorem compose_parts (g h : Bool) (A B : Finset Place) :
    eligible ((parts g A).append (parts h B)) ∧
    failures ((parts g A).append (parts h B)) = selectedParts g A ∪ selectedParts h B := by
  have bound : charge ((parts g A).append (parts h B)) ⊆ charge (history none) := by
    rw [charge_append]; exact Finset.union_subset (parts_bound _ _) (parts_bound _ _)
  have whole := controlled bound (by
    intro m
    obtain ⟨z, prior, book⟩ := history_runs m
    obtain ⟨y, p, kept⟩ := run_parts_from g A z book
    obtain ⟨v, q, _⟩ := run_parts_from h B y kept
    exact ⟨v, (executes_append step _ _ _ _).mpr
      ⟨z, prior, (executes_append step _ _ _ _).mpr ⟨y, p, q⟩⟩⟩)
  refine ⟨whole, ?_⟩
  rw [append_responses _ _ (parts_eligible _ _) (parts_eligible _ _) whole,
    all_parts_responses, all_parts_responses]

theorem empty_responses : failures (Word.nil gTwo) = ∅ := by
  have rawNil (m : Option Carried) : raw m (Word.nil gTwo) := by
    obtain ⟨z, run, _⟩ := history_runs m
    exact ⟨z, (executes_append step _ _ _ _).mpr ⟨z, run, rfl⟩⟩
  have ok : eligible (Word.nil gTwo) := controlled (Finset.empty_subset _) rawNil
  apply Finset.card_eq_zero.mp
  exact (recovered_count ok).trans rfl

-- A second native word is a bare pair read. The original pair probe also
-- contains a mark wire for the empty subset. Their syntax differs.

theorem same_pair_class :
    barePair ≠ probe .pair ∧ unitProbe barePair ∧ unitProbe (probe .pair) ∧
      failures barePair = failures (probe .pair) := by
  have price : charge barePair = {record .pair} := by
    change {record .pair} ∪ ∅ = _
    rw [Finset.union_empty]
  have rawRead (m : Option Carried) : raw m barePair := by
    obtain ⟨z, prior, book⟩ := history_runs m
    exact ⟨z, (executes_append step _ _ _ _).mpr ⟨z, prior, z, ⟨book, rfl⟩, rfl⟩⟩
  have bound : charge barePair ⊆ charge (history none) := by rw [price, history_charge]; decide
  have ok := controlled bound rawRead
  have okOther : eligible (probe .pair) := parts_eligible true ∅
  have distinct : barePair ≠ probe .pair := by intro eq; cases eq
  refine ⟨distinct, (recognize_unit _).mpr ⟨ok, ?_⟩,
    (recognize_unit _).mpr ⟨okOther, ?_⟩, ?_⟩
  · rw [price, Finset.card_singleton]
  · rw [probe_charge, Finset.card_singleton]
  · ext i
    rw [failure_mem, failure_mem, failed_iff_kept ok, failed_iff_kept okOther, price, probe_charge]

end Astra.RecognizeProbe097
