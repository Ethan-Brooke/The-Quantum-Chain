/-
name: APFSib_A_price_for_kept_records_that_is_read_by_oriented_multiplicity_and_that_no_hold_changes_is_one_charge_for_the_run_and_the_same_for_each_record_and_such_a_price_is_so_read
title: A price for kept records that is read by oriented multiplicity and that no hold changes is one charge for the run and the same for each record, and such a price is so read
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, B06 tested (Closet sib/Research/B06_tested_2026-12-23), 23 December 2026, 18:54. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 read_by_its_number_it_adds, holds_make_it_one_price, flat_is_read_by_its_number, the_price_is_forced, the_fixed_charge_is_never_seen, a_merged_familys_reading_is_its_members_bills.
 the_square_fails, one_dear_record_fails, if_every_question_counted_no_bill_would_tell: the controls.
note: That each listed output has one record is supposed. B06 and oriented multiplicity both stay in the count. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoReadingsKeepAlikeAPriceOnKeptRecordsAndThreeThingsSaidOfSuchAPrice
import Theorems.Thm_APFSib_The_table_of_K1_is_the_bill_of_what_two_readings_have_alike_and_a_step_on_held_rings_that_keeps_the_table_and_goes_with_the_common_knock_is_a_hold
import Theorems.Thm_APFSib_A_context_in_one_piece_under_a_finite_group_of_its_holds_with_one_reading_that_two_knocks_do_not_bring_back_is_held_rings_and_its_holds_span_all_that_goes_with_the_knock
import Definitions.Def_APFSib_AStepOnTheReadingsThatKeepsTheTableOfK1
import Definitions.Def_APFSib_AStepOnAListOfOutputsAsATableAndAFiniteGroupOfHoldsThatGoWithOneCommonKnock

set_option autoImplicit false

namespace APFSib.PriceOfARecord

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable Matrix

open APFSib.RingsFromTheKnock APFSib.SaidInBills

variable {n : ℕ}

theorem kept_mark (D : Finset (Fin n × Bool)) : kept (fun _ => true) (mark D) = D := by
  ext x; simp [kept, mark]

/-- One output more, beside nothing marked, has the same number as the two apart. -/
theorem one_more (D : Finset (Fin n × Bool)) (x : Fin n × Bool) (h : x ∉ D) :
    famNum [mark (insert x D), mark ∅] = famNum [mark D, mark {x}] := by
  have two : ∀ a b : Outs n, famNum [a, b] = phases a + phases b := fun a b => by simp [famNum]
  rw [two, two]
  funext r
  obtain ⟨r0, b0⟩ := x
  simp only [Pi.add_apply, phases, mark, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, Prod.mk.injEq, decide_false]
  by_cases hr : r = r0
  · subst hr
    cases b0 <;> by_cases h1 : (r, false) ∈ D <;> by_cases h2 : (r, true) ∈ D <;>
      first
      | exact absurd h1 h
      | exact absurd h2 h
      | (simp [h1, h2, ph]; done)
      | (simp [h1, h2, ph]; ring)
  · simp [hr]

/-- **1. Read only through oriented multiplicity, a price adds.** Each record has a price of its own, and a set of records costs the sum. -/
theorem read_by_its_number_it_adds (κ : Finset (Fin n × Bool) → ℝ) (h : ReadByItsNumber κ) (D : Finset (Fin n × Bool)) :
    κ D = κ ∅ + ∑ x ∈ D, (κ {x} - κ ∅) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert x D hx ih =>
    have := h (fun _ => true) [mark (insert x D), mark ∅] [mark D, mark {x}] rfl (one_more D x hx)
    simp only [pays, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, kept_mark, add_zero] at this
    rw [Finset.sum_insert hx]
    linarith

theorem kept_turn (ρ : Equiv.Perm (Fin n × Bool)) (t : Fin n × Bool → Bool) (o p : Outs n) (x : Fin n × Bool) :
    x ∈ kept (turn ρ t o) (turn ρ t p) ↔ ρ x ∈ kept o p := by
  unfold kept
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [turn, Finset.mem_univ, true_and]
  generalize o (ρ x) = a; generalize p (ρ x) = b; generalize t x = c
  cases a <;> cases b <;> cases c <;> simp

/-- **2. And if holds change no bill, every record has one price.** -/
theorem holds_make_it_one_price (κ : Finset (Fin n × Bool) → ℝ) (h : HoldsChangeNoBill κ) (x y : Fin n × Bool) : κ {x} = κ {y} := by
  obtain ⟨ρ, t, e, hk⟩ := h x y
  have := hk (fun _ => true) (mark {y})
  rw [kept_mark] at this
  rw [← this]
  congr 1
  ext z
  rw [kept_turn, kept_mark, Finset.mem_singleton, Finset.mem_singleton, ← e]
  exact ρ.injective.eq_iff.symm

/-- Epsilon for each record: such a price reads a family only through its number. -/
theorem flat_is_read_by_its_number (κ : Finset (Fin n × Bool) → ℝ) (h : Flat κ) : ReadByItsNumber κ := by
  obtain ⟨eps, h⟩ := h
  have one : ∀ o p : Outs n, κ (kept o p) = κ ∅ + eps * n + eps * twoEnded (phases p) (phases o) 1 := fun o p => by
    have h1 : (kept o p).card = HoldFromTheBill.alike o p := rfl
    rw [h, h1, two_readings_as_numbers, HoldFromTheBill.score_is_alike_less_unlike]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have all : ∀ (o : Outs n) (P : List (Outs n)), pays κ o P = P.length * (κ ∅ + eps * n) + eps * twoEnded (famNum P) (phases o) 1 := fun o P => by
    induction P with
    | nil => simp [pays, famNum, twoEnded]
    | cons p P ih =>
      have e1 : pays κ o (p :: P) = κ (kept o p) + pays κ o P := by simp [pays]
      have e2 : twoEnded (famNum (p :: P)) (phases o) 1 = twoEnded (phases p) (phases o) 1 + twoEnded (famNum P) (phases o) 1 := by
        have : famNum (p :: P) = phases p + famNum P := by simp [famNum]
        rw [this]; simp [twoEnded, dotProduct_add]
      rw [e1, ih, one, e2, List.length_cons]; push_cast; ring
  intro o P Q hl hq
  rw [all, all, hl, hq]

/-- **3. The price in B06 is forced, and it is all that is forced.** Take any price for any set of records. A family is read only through its oriented
multiplicity and holds change no bill, exactly when a run pays a fixed charge and the same amount for each record it keeps. -/
theorem the_price_is_forced (κ : Finset (Fin n × Bool) → ℝ) : (ReadByItsNumber κ ∧ HoldsChangeNoBill κ) ↔ Flat κ := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases isEmpty_or_nonempty (Fin n × Bool) with he | ⟨⟨x0⟩⟩
    · exact ⟨0, fun D => by rw [Finset.eq_empty_of_isEmpty D]; simp⟩
    · refine ⟨κ {x0} - κ ∅, fun D => ?_⟩
      rw [read_by_its_number_it_adds κ h1 D, Finset.sum_congr rfl fun x _ => by rw [holds_make_it_one_price κ h2 x x0],
        Finset.sum_const, nsmul_eq_mul]
      ring
  · intro h
    refine ⟨flat_is_read_by_its_number κ h, fun x y => ⟨Equiv.swap x y, fun _ => false, Equiv.swap_apply_left x y, fun o p => ?_⟩⟩
    obtain ⟨eps, h⟩ := h
    have : (kept (turn (Equiv.swap x y) (fun _ => false) o) (turn (Equiv.swap x y) (fun _ => false) p)).card = (kept o p).card :=
      Finset.card_bij (fun z _ => Equiv.swap x y z) (fun z hz => (kept_turn _ _ o p z).1 hz) (fun a _ b _ e => (Equiv.swap x y).injective e)
        fun z hz => ⟨(Equiv.swap x y).symm z, (kept_turn _ _ o p _).2 (by rw [Equiv.apply_symm_apply]; exact hz), Equiv.apply_symm_apply _ _⟩
    rw [h, h (kept o p), this]

/-- **4. The fixed charge is never seen.** A score is a bill less half of what nothing and everything pay together, and the charge drops out. -/
theorem the_fixed_charge_is_never_seen (κ : Finset (Fin n × Bool) → ℝ) (eps : ℝ) (h : ∀ D, κ D = κ ∅ + eps * D.card) (D : Finset (Fin n × Bool)) :
    κ D - (κ ∅ + κ Finset.univ) / 2 = eps * (D.card - n) := by
  rw [h D, h Finset.univ, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **5. And back again.** Where the tree says what a merged family pays, "read through its oriented multiplicity alone", it says what its
members pay in all, at epsilon for each record, less half the whole bill for each. So with B06's price the line on oriented
multiplicity is no second thing there. -/
theorem a_merged_familys_reading_is_its_members_bills (eps : ℝ) (L : List (Outs n)) :
    familyReading eps L = (L.map fun o => eps * ((marked o).card : ℝ) - eps * n).sum := by
  have one : ∀ o : Outs n, ∑ i : Rd n, (if o i then (1 : ℤ) else -1) = 2 * ((marked o).card : ℤ) - 2 * n := fun o => by
    have h1 : ∀ i : Rd n, (if o i then (1 : ℤ) else -1) = 2 * (if o i = true then 1 else 0) - 1 := fun i => by cases o i <;> rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [marked, Fintype.card_prod, mul_comm]
  have all : (∑ i, oriented L i) = (L.map fun o => 2 * ((marked o).card : ℤ) - 2 * n).sum := by
    induction L with
    | nil => simp [oriented]
    | cons o L ih =>
      have h1 : ∀ i, oriented (o :: L) i = (if o i then (1 : ℤ) else -1) + oriented L i := fun i => by simp [oriented]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ih, one]; simp
  unfold familyReading
  rw [← Int.cast_sum, all]
  clear all
  induction L with
  | nil => simp
  | cons o L ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [← ih]; push_cast; ring

/-- **6. Each half is needed.** The square of how many: holds change no bill, and a family is not read by its number. One record that costs and
the rest free: a family is read by its number, and a hold changes a bill. -/
theorem the_square_fails : HoldsChangeNoBill (fun D : Finset (Fin 1 × Bool) => (D.card : ℝ) ^ 2) ∧
    ¬ ReadByItsNumber (fun D : Finset (Fin 1 × Bool) => (D.card : ℝ) ^ 2) := by
  constructor
  · obtain ⟨-, h⟩ := (the_price_is_forced (n := 1) fun D => (D.card : ℝ)).2 ⟨1, fun D => by simp⟩
    intro x y
    obtain ⟨ρ, t, e, hk⟩ := h x y
    exact ⟨ρ, t, e, fun o p => by have := hk o p; simp only at this ⊢; rw [this]⟩
  · intro h
    have h1 := read_by_its_number_it_adds _ h Finset.univ
    simp at h1
    norm_num at h1

theorem one_dear_record_fails : ReadByItsNumber (fun D : Finset (Fin 1 × Bool) => if (0, false) ∈ D then (1 : ℝ) else 0) ∧
    ¬ HoldsChangeNoBill (fun D : Finset (Fin 1 × Bool) => if (0, false) ∈ D then (1 : ℝ) else 0) := by
  constructor
  · intro o P Q hl hq
    have key : ∀ p : Outs 1, (if ((0 : Fin 1), false) ∈ kept o p then (1 : ℝ) else 0) =
        1 / 2 + twoEnded (phases p) (phases fun x => if x.2 then !(o (0, false)) else o (0, false)) 1 / 2
          + twoEnded (phases p) (phases fun x => o (0, false)) 1 / 2 := fun p => by
      rw [two_readings_as_numbers, two_readings_as_numbers]
      simp only [HoldFromTheBill.score, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, kept,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.default_eq_zero, Fin.isValue]
      cases o (0, false) <;> cases p (0, false) <;> cases p (0, true) <;> norm_num [sg]
    have all : ∀ P : List (Outs 1), pays (fun D : Finset (Fin 1 × Bool) => if (0, false) ∈ D then (1 : ℝ) else 0) o P =
        P.length * (1 / 2) + twoEnded (famNum P) (phases fun x => if x.2 then !(o (0, false)) else o (0, false)) 1 / 2
          + twoEnded (famNum P) (phases fun x => o (0, false)) 1 / 2 := fun P => by
      induction P with
      | nil => simp [pays, famNum, twoEnded]
      | cons p P ih =>
        have e1 : ∀ κ : Finset (Fin 1 × Bool) → ℝ, pays κ o (p :: P) = κ (kept o p) + pays κ o P := fun κ => by simp [pays]
        have e2 : ∀ y, twoEnded (famNum (p :: P)) y 1 = twoEnded (phases p) y 1 + twoEnded (famNum P) y 1 := fun y => by
          have : famNum (p :: P) = phases p + famNum P := by simp [famNum]
          rw [this]; simp [twoEnded, dotProduct_add]
        rw [e1, ih, key, e2, e2, List.length_cons]; push_cast; ring
    rw [all, all, hl, hq]
  · intro h
    have := holds_make_it_one_price _ h (0, false) (0, true)
    simp at this

/-- **7. Nor at K1.** There the line on oriented multiplicity is said as "a member by itself reads as it does, and two families drawn side by
side add". One score of families meets that, and it is the members' scores added up. -/
theorem side_by_side_is_the_members_added_up {Q : Type*} (s : Q → Q → ℝ) (S : List Q → List Q → ℝ) :
    APFBuilder.K1Families.ReadsSideBySide s S ↔ S = APFBuilder.K1Families.sumScore s := by
  constructor
  · intro h
    have nl : ∀ M, S [] M = 0 := fun M => by have := h.tests [] [] M; simp only [List.append_nil] at this; linarith
    have nr : ∀ L, S L [] = 0 := fun L => by have := h.preps L [] []; simp only [List.append_nil] at this; linarith
    have one : ∀ e M, S [e] M = (M.map (s e)).sum := fun e M => by
      induction M with
      | nil => simp [nr]
      | cons p M ih => rw [show p :: M = [p] ++ M from rfl, h.preps, h.member, ih]; simp
    funext L M
    induction L with
    | nil => simp [nl, APFBuilder.K1Families.sumScore]
    | cons e L ih => rw [show e :: L = [e] ++ L from rfl, h.tests, one, ih]; simp [APFBuilder.K1Families.sumScore]
  · rintro rfl
    refine ⟨fun e p => by simp [APFBuilder.K1Families.sumScore], fun L L' M => by simp [APFBuilder.K1Families.sumScore], fun L M M' => ?_⟩
    induction L with
    | nil => simp [APFBuilder.K1Families.sumScore]
    | cons e L ih => simp only [APFBuilder.K1Families.sumScore, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢; rw [ih]; ring

/-- **8. Which distinctions have a record matters.** Suppose every yes or no question that can be asked of a reading were a distinction with a
record of its own. Then any two readings that differ at all would have exactly half of the questions alike, and no bill would tell how far
apart they are. So B06 needs the list of outputs, and cannot be read of every question. -/
theorem if_every_question_counted_no_bill_would_tell {X : Type*} [Fintype X] [DecidableEq X] (o p : X) (h : o ≠ p) :
    2 * (Finset.univ.filter fun q : X → Bool => q o = q p).card = Fintype.card (X → Bool) := by
  have e : (Finset.univ.filter fun q : X → Bool => q o = q p).card = (Finset.univ.filter fun q : X → Bool => ¬ q o = q p).card := by
    refine Finset.card_bij (fun q _ => Function.update q o (!(q o))) (fun q hq => ?_) (fun a _ b _ hab => ?_) fun q hq => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Function.update_self, Function.update_of_ne h.symm, ← hq]; cases q o <;> decide
    · funext x
      have := congrFun hab x
      by_cases hx : x = o
      · subst hx; simpa using this
      · simpa [Function.update_of_ne hx] using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨Function.update q o (!(q o)), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Function.update_self, Function.update_of_ne h.symm]
      revert hq; cases q o <;> cases q p <;> decide
  rw [two_mul]; nth_rewrite 2 [e]
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

end APFSib.PriceOfARecord
