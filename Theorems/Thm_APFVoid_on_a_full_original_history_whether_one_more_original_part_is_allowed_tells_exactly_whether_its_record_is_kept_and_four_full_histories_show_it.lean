/-
name: APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it
title: On a full original history, whether one more original part is allowed tells exactly whether its record is kept, and four full histories show it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. probe_charge, probe_runs, admission_reads_record: with the three units spent, each of three original one-record parts can still run exactly when its record is among those kept.
 2. history_charge, history_runs, history_full, history_admitted, complete_count, four_histories_three_probes: four histories that each spend three units, the first the occupant's own and each other one record short; twelve
    answers. A refusal is by the bill alone, for the word itself can run.
 3. baseline_is_occupant, original_097_probes: the first is the original keeper, and on both served launches all three parts are allowed.
note: So at the full bill the records kept are read from what is still allowed. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories

set_option autoImplicit false

namespace Astra.SaturatedHistories

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper6

open APFMark.Inside (twoModulators)

private theorem parts_charge (g : Bool) (H : Finset Place) :
    charge (parts g H) = (if g then {Sum.inl pairAddress} else ∅) ∪ H.map (inrE gTwo) := by
  ext r
  cases g
  · change (r ∈ maint gTwo (pPartTwo site false H)) ↔ _
    rw [what_a_protocol_of_parts_keeps_where_the_coupled_step_lives]
    simp [inrE, eq_comm]
  · change (r ∈ maint gTwo (pPartTwo site true H)) ↔ _
    rw [what_a_protocol_of_parts_keeps_where_the_coupled_step_lives]
    simp [inrE, eq_comm]

private theorem parts_run (g : Bool) (H : Finset Place) {s : St gTwo} (book : lit s) :
    ∃ z, Executes step (parts g H) s z ∧ lit z := by
  cases g
  · exact ⟨_, ⟨_, ⟨trivial, rfl⟩, rfl⟩, book⟩
  · exact ⟨_, ⟨s, ⟨book, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, book⟩

theorem probe_charge (t : Carried) : charge (probe t) = {record t} := by
  cases t <;> unfold probe <;> rw [parts_charge] <;> decide

theorem probe_runs (t : Carried) {z : St gTwo} (book : lit z) :
    ∃ y, Executes step (probe t) z y := by
  cases t <;> exact (parts_run _ _ book).imp (fun _ h => h.1)

private theorem capacity : cap 1 gTwo = 3 := by
  change (1 : NNReal) + ((1 + 1 : ℕ) : NNReal) = 3
  norm_num

/-- Recovery on every saturated executed history in this context whose final
    grid book still permits the pair read. No particular kept set is supplied. -/
theorem admission_reads_record {s z : St gTwo} {p : LocalWord}
    (run : Executes step p s z) (full : (charge p).card = 3) (book : lit z) (t : Carried) :
    InClass 1 gTwo s ⟨gTwo, p.append (probe t)⟩ ↔ record t ∈ charge p := by
  obtain ⟨y, suffix⟩ := probe_runs t book
  have raw : ∃ y, Executes step (p.append (probe t)) s y :=
    ⟨y, (executes_append step _ _ _ _).mpr ⟨z, run, suffix⟩⟩
  change ((∃ y, Executes step _ s y) ∧ ((charge _).card : NNReal) ≤ cap 1 gTwo) ↔ _
  rw [and_iff_right raw, charge_append, probe_charge, capacity]
  change (((charge p ∪ {record t}).card : ℕ) : NNReal) ≤ ((3 : ℕ) : NNReal) ↔ _
  rw [Nat.cast_le, ← full]
  constructor
  · intro bound
    have same := Finset.eq_of_subset_of_card_le Finset.subset_union_left bound
    rw [same]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · intro kept
    rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr kept)]

-- none selects the original three. Each omission replaces that address with
-- the first way's positive grid record, distinct from the grid-pair record.

theorem history_charge (missing : Option Carried) : charge (history missing) = expected missing := by
  cases missing with
  | none => simpa [history, expected] using parts_charge (usePair none) (places none)
  | some t =>
    change charge ((Word.single makeSpare).append (parts _ _)) = _
    rw [charge_append, parts_charge]
    change ({Sum.inl spareAddress} ∪ ∅) ∪ _ = _
    rw [Finset.union_empty]
    rfl

private theorem spare_runs : runs makeSpare (occTwo site) := by
  change ∃ q, APFPaper6.TwoWays.firstOpen true (APFPaper6.TwoWaysGrid.tiedAt site site q)
  refine ⟨site, ?_⟩
  simp only [APFPaper6.TwoWaysGrid.tiedAt, APFPaper6.TwoWaysGrid.onlyAtJ, and_self, if_true]
  unfold APFPaper6.TwoWays.firstOpen
  decide

theorem history_runs (missing : Option Carried) :
    ∃ z, Executes step (history missing) (occTwo site) z ∧ lit z := by
  have book : lit (occTwo site) := by
    change decide (pairAddress = pairAddress) = true
    simp
  cases missing with
  | none => exact parts_run (usePair none) (places none) book
  | some t =>
    have preserved : lit (act makeSpare (occTwo site)) := by
      change (Function.update (occTwo site).1.1 spareAddress true) pairAddress = true
      rw [Function.update_of_ne (by decide : pairAddress ≠ spareAddress)]
      exact book
    obtain ⟨z, tail, finalBook⟩ := parts_run (usePair (some t)) (places (some t)) preserved
    exact ⟨z, ⟨_, ⟨spare_runs, rfl⟩, tail⟩, finalBook⟩

theorem history_full (missing : Option Carried) : (charge (history missing)).card = 3 := by
  rw [history_charge]
  cases missing with
  | none => decide
  | some t => cases t <;> decide

theorem history_admitted (missing : Option Carried) :
    InClass 1 gTwo (occTwo site) ⟨gTwo, history missing⟩ := by
  refine ⟨(history_runs missing).imp (fun _ h => h.1), ?_⟩
  change ((charge (history missing)).card : NNReal) ≤ cap 1 gTwo
  rw [history_full, capacity]
  norm_num

theorem baseline_is_occupant : history none = (pKeepTwo site).val.2 := by
  change parts true {0, 1} = _
  have both : ({0, 1} : Finset Place) = Finset.univ := by decide
  rw [both]
  rfl

/-- All twelve responses use fixed probes and whole-history budgets. Negative
    entries retain an executable probe from the ending of the actual prefix. -/
theorem four_histories_three_probes (missing : Option Carried) (t : Carried) :
    (∃ z y, Executes step (history missing) (occTwo site) z ∧ Executes step (probe t) z y) ∧
    (InClass 1 gTwo (occTwo site) ⟨gTwo, (history missing).append (probe t)⟩ ↔ missing ≠ some t) := by
  obtain ⟨z, run, book⟩ := history_runs missing
  obtain ⟨y, suffix⟩ := probe_runs t book
  refine ⟨⟨z, y, run, suffix⟩, ?_⟩
  rw [admission_reads_record run (history_full missing) book, history_charge]
  cases missing with
  | none => cases t <;> decide
  | some k => cases k <;> cases t <;> decide

theorem complete_count (missing : Option Carried) (t : Carried) :
    (charge ((history missing).append (probe t))).card =
      if missing = some t then 4 else 3 := by
  rw [charge_append, probe_charge, history_charge]
  cases missing with
  | none => cases t <;> decide
  | some k => cases k <;> cases t <;> decide

/-- On the original served 097 launches, every one of these probes is admitted.
    Those histories all pay for the baseline keys. -/
theorem original_097_probes (b : Bool) (m : Seeker.Contact.Memory) (x y : Seeker.RingTest.D)
    (t : Carried) : InClass 1 gTwo (FirstPairRecord.start site b m)
      ⟨gTwo, (Seeker.Chain097.history97 x y).append (probe t)⟩ := by
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  obtain ⟨_, _, run, _, _, paid, _⟩ := Seeker.Chain097.physical97 1 le_rfl hr b m x y
  have same : charge (Seeker.Chain097.history97 x y) = charge (history none) := by
    rw [baseline_is_occupant]
    exact paid
  have full : (charge (Seeker.Chain097.history97 x y)).card = 3 := by rw [same, history_full]
  have book : lit (Seeker.Derivation.flatFinish (Seeker.Five097.packed97 x y)) := by
    change decide (pairAddress = pairAddress) = true
    simp
  apply (admission_reads_record run full book t).mpr
  rw [same, history_charge]
  cases t <;> decide

end Astra.SaturatedHistories
