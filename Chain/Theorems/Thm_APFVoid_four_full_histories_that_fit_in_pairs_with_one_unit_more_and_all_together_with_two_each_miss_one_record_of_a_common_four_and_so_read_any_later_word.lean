/-
name: APFVoid_four_full_histories_that_fit_in_pairs_with_one_unit_more_and_all_together_with_two_each_miss_one_record_of_a_common_four_and_so_read_any_later_word
title: Four full histories that fit in pairs with one unit more, and all together with two, each miss one record of a common four, and so read any later word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exact_threshold, exchange_iff: a word that first fits at a given allowance keeps so many records; and two full histories that fit in a row with one unit more differ by one record each way.
 2. identifies_omissions, selected_family_reads: for four such, with all four fitting at two units more, there is one missing record for each, and a later word keeps it exactly when it no longer fits after that history.
 3. original_quartet: the four original histories are such. hidden_probe_profile, hidden_exchange: two histories that the three parts do not tell apart, and this does.
 4. pairwise_alone: fitting in pairs alone is not enough.
note: It uses three allowances and no name of a record. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FullHistoriesThatFirstFitAtAnAllowanceAndFourThatEachMissOneRecord
import Theorems.Thm_APFVoid_on_a_full_original_history_whether_one_more_original_part_is_allowed_tells_exactly_whether_its_record_is_kept_and_four_full_histories_show_it
import Definitions.Def_APFVoid_TheThreeRecordsOfTheOccupantAsOneRecordPartsAndFourFullHistories

set_option autoImplicit false

namespace Astra.Exchange097

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFPaper6

open APFPaper6.TurnRule3

open APFOne.TicksBeforePair (site)

open Astra.SaturatedHistories

private theorem cost {k : Ctx} (n : ℕ) (w : Word Fr gTwo k) :
    admits n w ↔ runsWord w ∧ (charge w).card ≤ n+2 := by
  change (_ ∧ ((charge w).card : NNReal) ≤ _) ↔ _
  have capEq : cap (n : NNReal) gTwo = ((n + 2 : ℕ) : NNReal) := by
    change (n : NNReal) + ((1+1 : ℕ) : NNReal) = _
    push_cast
    ring
  rw [capEq, Nat.cast_le]
  rfl

theorem exact_threshold {k : Ctx} (n : ℕ) (w : Word Fr gTwo k) :
    enters n w ↔ runsWord w ∧ (charge w).card = n+3 := by
  unfold enters
  rw [cost, cost]
  constructor
  · rintro ⟨no, run, high⟩
    have low : ¬ (charge w).card ≤ n+2 := fun h => no ⟨run, h⟩
    exact ⟨run, by omega⟩
  · rintro ⟨run, eq⟩
    exact ⟨fun h => by omega, run, by omega⟩

/-- One record leaves and one enters. The exact-limit test checks whether
    the ordered replay executes as well as the two individual histories. -/
theorem exchange_iff (p q : LocalWord) :
    exchange p q ↔
      (runsWord p ∧ (charge p).card = 3) ∧ (runsWord q ∧ (charge q).card = 3) ∧
      runsWord (p.append q) ∧
      (charge p \ charge q).card = 1 ∧ (charge q \ charge p).card = 1 := by
  simp only [exchange, exact_threshold, charge_append]
  have u := Finset.card_union_add_card_inter (charge p) (charge q)
  have l := Finset.card_sdiff_add_card_inter (charge p) (charge q)
  have r := Finset.card_sdiff_add_card_inter (charge q) (charge p)
  rw [Finset.inter_comm (charge q) (charge p)] at r
  constructor
  · rintro ⟨⟨rp, cp⟩, ⟨rq, cq⟩, run, total⟩
    exact ⟨⟨rp, cp⟩, ⟨rq, cq⟩, run, by omega, by omega⟩
  · rintro ⟨⟨rp, cp⟩, ⟨rq, cq⟩, run, lp, _⟩
    exact ⟨⟨rp, cp⟩, ⟨rq, cq⟩, run, by omega⟩

private theorem pool_eq (h : Family) : charge (allFour h) =
    ((charge (h 0) ∪ charge (h 1)) ∪ charge (h 2)) ∪ charge (h 3) := by
  simp only [allFour, charge_append]

private theorem in_pool (h : Family) (i : Fin 4) : charge (h i) ⊆ charge (allFour h) := by
  rw [pool_eq]
  fin_cases i <;> intro r hr <;> simp only [Finset.mem_union] <;> tauto

/-- Four calibrated candidates omit four distinct elements of their common
    pool. The omitted-address map is recovered in the conclusion. -/
theorem identifies_omissions {h : Family} (ok : calibrationFamily h) :
    ∃ key : Fin 4 → Rec gTwo, Function.Injective key ∧
      (Finset.univ.image key = charge (allFour h)) ∧
      ∀ i, charge (allFour h) \ charge (h i) = {key i} := by
  have individual (i : Fin 4) : (charge (h i)).card = 3 :=
    ((exact_threshold _ _).mp (ok.1 i)).2
  have pair (i j : Fin 4) (ne : i ≠ j) : (charge (h i) ∪ charge (h j)).card = 4 := by
    have m := ((exact_threshold _ _).mp (ok.2.1 i j ne)).2
    rwa [charge_append] at m
  have top : (charge (allFour h)).card = 4 := by
    have lower := Finset.card_le_card (Finset.union_subset (in_pool h 0) (in_pool h 1))
    rw [pair 0 1 (by decide)] at lower
    have upper := ((cost _ _).mp ok.2.2).2
    omega
  have one (i : Fin 4) : ∃ r, charge (allFour h) \ charge (h i) = {r} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset (in_pool h i), top, individual]
  choose key omitted using one
  have inj : Function.Injective key := by
    intro i j eq
    by_contra diff
    have equalDiff := (omitted i).trans ((congrArg (fun k => ({k} : Finset (Rec gTwo))) eq).trans (omitted j).symm)
    have same : charge (h i) = charge (h j) := by
      ext r
      have ei := in_pool h i (x := r)
      have ej := in_pool h j (x := r)
      have m := Finset.ext_iff.mp equalDiff r
      simp only [Finset.mem_sdiff] at m
      tauto
    have count := pair i j diff
    rw [same, Finset.union_self, individual] at count
    contradiction
  refine ⟨key, inj, ?_, omitted⟩
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    have mem : key i ∈ charge (allFour h) \ charge (h i) := by rw [omitted]; simp
    exact (Finset.mem_sdiff.mp mem).1
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, top]

private theorem fits_full {k : Ctx} {p : LocalWord} {w : Word Fr gTwo k} (full : (charge p).card = 3)
    (run : runsWord (p.append w)) :
    admits 1 (p.append w) ↔ charge w ⊆ charge p := by
  rw [cost, and_iff_right run, charge_append]
  change (charge p ∪ charge w).card ≤ 3 ↔ _
  rw [← full]
  constructor
  · intro fits
    have eq := Finset.eq_of_subset_of_card_le Finset.subset_union_left fits
    exact Finset.Subset.trans Finset.subset_union_right eq.symm.subset
  · intro sub; rw [Finset.union_eq_left.mpr sub]

/-- The same omission experiment works for a family selected by replay.
    The input h can be supplied in any order; row zero serves as baseline. -/
theorem selected_family_reads {h : Family} (ok : calibrationFamily h) :
    ∃ key : Fin 4 → Rec gTwo, Function.Injective key ∧
      Finset.univ.image key = charge (allFour h) ∧
      ∀ {k : Ctx} (w : Word Fr gTwo k), controlled h w → ∀ i,
        ¬ admits 1 ((h i).append w) ↔ key i ∈ charge w := by
  classical
  obtain ⟨key, inj, covers, omissions⟩ := identifies_omissions ok
  refine ⟨key, inj, covers, ?_⟩
  intro k w controls i
  have full (j : Fin 4) := ((exact_threshold _ _).mp (ok.1 j)).2
  have base := (fits_full (full 0) (((cost _ _).mp controls.1).1)).mp controls.1
  have inTop := Finset.Subset.trans base (in_pool h 0)
  rw [fits_full (full i) (((cost _ _).mp (controls.2 i)).1)]
  have sub : charge w ⊆ charge (h i) ↔ key i ∉ charge w := by
    have missing : key i ∈ charge (allFour h) \ charge (h i) := by rw [omissions]; simp
    constructor
    · exact fun incl mem => (Finset.mem_sdiff.mp missing).2 (incl mem)
    · intro absent r mem
      by_contra no
      have diff := Finset.mem_sdiff.mpr ⟨inTop mem, no⟩
      rw [omissions, Finset.mem_singleton] at diff
      exact absent (diff ▸ mem)
  rw [sub, not_not]

-- These two properties suffice for the original parts protocols, the first
-- way's positive making, and the second way's negative making at the site.

private theorem initial_good : good (occTwo site) := by
  constructor
  · change decide (pairAddress = pairAddress) = true; simp
  · change (TwoWaysGrid.tiedAt site site site).1.y = 1
    simp [TwoWaysGrid.tiedAt, TwoWaysGrid.onlyAtJ, TwoWays.singlet]

private theorem executable {w : LocalWord} (safe : preserves w) : runsWord w :=
  (safe _ initial_good).imp (fun _ h => h.1)

private theorem combine {p q : LocalWord} (hp : preserves p) (hq : preserves q) :
    preserves (p.append q) := by
  intro s goodS
  obtain ⟨y, runP, goodY⟩ := hp s goodS
  obtain ⟨z, runQ, goodZ⟩ := hq y goodY
  exact ⟨z, (executes_append step _ _ _ _).mpr ⟨y, runP, runQ⟩, goodZ⟩

private theorem parts_preserve (g : Bool) (H : Finset Place) : preserves (parts g H) := by
  intro s hs
  cases g
  · exact ⟨_, ⟨_, ⟨trivial, rfl⟩, rfl⟩, hs⟩
  · exact ⟨_, ⟨s, ⟨hs.1, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, hs⟩

private theorem make_preserves (way : Bool) : preserves (.single (maker way)) := by
  intro s hs
  have run : runs (maker way) s := by
    cases way
    · change ∃ p, TwoWays.secondOpen false (s.1.2 p site)
      exact ⟨site, Or.inl (Or.inl (by rw [hs.2]; decide))⟩
    · change ∃ q, TwoWays.firstOpen true (s.1.2 site q)
      refine ⟨site, fun e => ?_⟩
      have v := congrArg Num4.y e
      rw [hs.2] at v
      contradiction
  refine ⟨_, ⟨_, ⟨run, rfl⟩, rfl⟩, ?_, ?_⟩
  · change (Function.update s.1.1 (TiedGrid.wayRec way (0,0) site way) true) pairAddress = true
    have distinct : pairAddress ≠ TiedGrid.wayRec way (0,0) site way := by intro e; cases e
    rw [Function.update_of_ne distinct]
    exact hs.1
  · cases way
    · change (TwoWaysGrid.madeSecondF site false s.1.2 site site).1.y = 1
      simpa [TwoWaysGrid.madeSecondF, TwoWays.gainSecond, MarkWorld.partOn] using hs.2
    · change (TwoWaysGrid.madeFirstF site true s.1.2 site site).1.y = 1
      simpa [TwoWaysGrid.madeFirstF, TwoWays.gainFirst] using hs.2

private theorem histories_preserve (m : Option Carried) : preserves (history m) := by
  cases m with
  | none => exact parts_preserve true {0,1}
  | some i =>
    cases i <;> first
      | exact combine (make_preserves true) (parts_preserve false {0,1})
      | exact combine (make_preserves true) (parts_preserve true {1})
      | exact combine (make_preserves true) (parts_preserve true {0})

theorem original_quartet : calibrationFamily originalFamily := by
  have safe (i : Fin 4) := histories_preserve (index i)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (exact_threshold _ _).mpr ⟨executable (safe i), history_full _⟩
  · intro i j diff
    apply (exact_threshold _ _).mpr
    refine ⟨executable (combine (safe i) (safe j)), ?_⟩
    rw [charge_append]
    simp only [originalFamily, history_charge]
    fin_cases i <;> fin_cases j <;> first | exact (diff rfl).elim | decide
  · apply (cost _ _).mpr
    refine ⟨executable (combine (combine (combine (safe 0) (safe 1)) (safe 2)) (safe 3)), ?_⟩
    rw [pool_eq]
    simp only [originalFamily, history_charge]
    decide

-- Both keep the two modulator addresses, and each makes a different
-- one-way grid record. Both makings remain executable in either order.

private theorem hidden_safe (way : Bool) : preserves (hidden way) :=
  combine (make_preserves way) (parts_preserve false {0,1})

private theorem hidden_charge (way : Bool) : charge (hidden way) =
    {Sum.inl (TiedGrid.wayRec way (0,0) site way), record .first, record .second} := by
  have marks : charge (parts false {0,1}) = {record .first, record .second} := by
    ext r
    change r ∈ maint gTwo (pPartTwo site false {0,1}) ↔ _
    rw [what_a_protocol_of_parts_keeps_where_the_coupled_step_lives]
    simp [record]
  unfold hidden
  rw [charge_append, marks]
  have makes : charge (Word.single (maker way)) = {Sum.inl (TiedGrid.wayRec way (0,0) site way)} := by
    change {_} ∪ ∅ = _; rw [Finset.union_empty]; rfl
  rw [makes, Finset.singleton_union]

theorem hidden_probe_profile (way : Bool) (t : Carried) :
    (∃ z y, Executes step (hidden way) (occTwo site) z ∧ Executes step (probe t) z y) ∧
    (admits 1 ((hidden way).append (probe t)) ↔ t ≠ .pair) := by
  obtain ⟨z, run, hz⟩ := hidden_safe way _ initial_good
  obtain ⟨y, probeRun⟩ := probe_runs t hz.1
  have three : (charge (hidden way)).card = 3 := by rw [hidden_charge]; cases way <;> decide
  refine ⟨⟨z, y, run, probeRun⟩, ?_⟩
  have membership : record t ∈ charge (hidden way) ↔ t ≠ .pair := by
    rw [hidden_charge]; cases way <;> cases t <;> decide
  simpa only [admits, Nat.cast_one] using (admission_reads_record run three hz.1 t).trans membership

theorem hidden_exchange (way : Bool) : exchange (hidden way) (hidden (!way)) := by
  have saturates (b : Bool) : enters 0 (hidden b) := by
    apply (exact_threshold _ _).mpr
    refine ⟨executable (hidden_safe b), ?_⟩
    rw [hidden_charge]; cases b <;> decide
  refine ⟨saturates _, saturates _, (exact_threshold _ _).mpr ⟨?_, ?_⟩⟩
  · exact executable (combine (hidden_safe _) (hidden_safe _))
  · rw [charge_append, hidden_charge, hidden_charge]; cases way <;> decide

-- Ordinary finite-set control: pairwise exchanges do not force four
-- complementary omissions from a four-element union.

theorem pairwise_alone :
    (∀ i, (star i).card = 3) ∧
    (∀ i j, i ≠ j → (star i ∪ star j).card = 4) ∧
    (((star 0 ∪ star 1) ∪ star 2) ∪ star 3).card = 6 := by
  decide

end Astra.Exchange097
