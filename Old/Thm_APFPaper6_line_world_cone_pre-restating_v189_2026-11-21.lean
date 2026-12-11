/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_line_world_cone
title: On a line of contexts where a way carries one context a record, the order of records alone picks out that rate as its cone from two records on; at one record it cannot tell waiting from moving; and a clock that reads the interval reads less when carried out and back
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LineWorld, Def_APFPaper6_OrderCone, Thm_APFPaper6_cone_from_the_order,
 Thm_APFPaper6_two_way_cone. The author, 2026-11-18 23:14 PST ("its an artifact of the refresh rate of
 distinction - its C") and 23:20 PST ("moving observers get the same c is special relativity"). Paper 3
 v3.23:1693; Paper 6 v3.20:536-552.
consumes_inputs: none. The line world is SUPPLIED.
statement: (toTwoWay_le_iff) the line world's order is the order of two ways. (line_onCone_iff) y is on the
 cone of x exactly when x is before y and either y is as many contexts away as it is records later, to one
 side or the other, or y is at most one record later. (line_cone_is_the_hops_from_two_records_on) from two
 records later on, the cone is exactly the records reached at one context a record.
 (waiting_one_record_is_on_the_cone, waiting_two_records_is_inside) the next record of the same context is
 on the cone; the one after is inside. (toTwoWay_does_not_hold_all_between,
 waiting_is_on_the_cone_for_want_of_a_record_between) the line's records do not fill the grid of its two
 ways, and that is why waiting one record reads as on the cone. (interval_eq_cells, interval_nonneg_of_le,
 interval_zero_iff_on_the_hops) the interval is the cells of the two ways, is not negative between ordered
 records, and is nothing exactly on the hops. (records_later_add) the records later add over any record
 between. (moving_clock_reads_less) if three clocks read numbers whose squares are the intervals of two legs
 and of the straight stretch, the two legs together read no more. (out_three_contexts_and_back) out three
 contexts in five records and back in five: each leg has interval 16, the stay has interval 100, so the
 carried clock reads 8 where the one that stays reads 10; the records later are ten on both routes.
reading: this is the author's sentence as data, and it does what he said in one respect: the rate at which a
 way carries is not a speed laid over the order, it is the edge of the order, and any observer reading
 which records are before which finds the same edge. The floor shows as one record: nearer than that the
 order cannot tell waiting from moving. The rate itself is put in by hand, and so is the choice that a
 clock reads the interval. Counting records later, the "refresh" count, gives ten on both routes.
not_claimed: that the rate is derived; that a clock reads the interval; that the contexts of the framework
 stand on a line or make records at one rate; more than one dimension of space; any declared form.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_LineWorld
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.LineWorld

open APFPaper6.OrderCone

theorem le_iff (x y : LineRecord) :
    x ≤ y ↔ x.ctx - y.ctx ≤ y.count - x.count ∧ y.ctx - x.ctx ≤ y.count - x.count :=
  Iff.rfl

/-- The line world's order is the order of two ways. -/
theorem toTwoWay_le_iff (x y : LineRecord) : toTwoWay x ≤ toTwoWay y ↔ x ≤ y := by
  rw [le_iff, Prod.le_def]
  simp only [toTwoWay]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem line_onCone_iff (x y : LineRecord) :
    OnCone x y ↔ x ≤ y ∧ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count ∨ y.count - x.count ≤ 1) := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨hle, ?_⟩
    by_contra hcon
    have hA : y.ctx - x.ctx ≠ y.count - x.count := fun h => hcon (Or.inl h)
    have hB : x.ctx - y.ctx ≠ y.count - x.count := fun h => hcon (Or.inr (Or.inl h))
    have hC : ¬ y.count - x.count ≤ 1 := fun h => hcon (Or.inr (Or.inr h))
    obtain ⟨h1, h2⟩ := (le_iff x y).mp hle
    have hb : (⟨x.count + 1, x.ctx⟩ : LineRecord) ∈ Set.Icc x y := by
      constructor
      · rw [le_iff]
        dsimp only
        constructor <;> omega
      · rw [le_iff]
        dsimp only
        constructor <;> omega
    by_cases hpos : 0 ≤ y.ctx - x.ctx
    · have ha : (⟨x.count + 1, x.ctx + 1⟩ : LineRecord) ∈ Set.Icc x y := by
        constructor
        · rw [le_iff]
          dsimp only
          constructor <;> omega
        · rw [le_iff]
          dsimp only
          constructor <;> omega
      have hne : (⟨x.count + 1, x.ctx + 1⟩ : LineRecord) ≠ ⟨x.count + 1, x.ctx⟩ := by
        intro h
        have h' := congrArg LineRecord.ctx h
        dsimp only at h'
        omega
      rcases hch ha hb hne with h | h
      · rw [le_iff] at h
        dsimp only at h
        omega
      · rw [le_iff] at h
        dsimp only at h
        omega
    · have ha : (⟨x.count + 1, x.ctx - 1⟩ : LineRecord) ∈ Set.Icc x y := by
        constructor
        · rw [le_iff]
          dsimp only
          constructor <;> omega
        · rw [le_iff]
          dsimp only
          constructor <;> omega
      have hne : (⟨x.count + 1, x.ctx - 1⟩ : LineRecord) ≠ ⟨x.count + 1, x.ctx⟩ := by
        intro h
        have h' := congrArg LineRecord.ctx h
        dsimp only at h'
        omega
      rcases hch ha hb hne with h | h
      · rw [le_iff] at h
        dsimp only at h
        omega
      · rw [le_iff] at h
        dsimp only at h
        omega
  · rintro ⟨hle, hcase⟩
    refine ⟨hle, ?_⟩
    intro a ha b hb _
    obtain ⟨hxa, hay⟩ := ha
    obtain ⟨hxb, hby⟩ := hb
    rw [le_iff] at hxa hay hxb hby hle
    show a ≤ b ∨ b ≤ a
    rw [le_iff, le_iff]
    omega

/-- From two records later on, the cone is exactly the records reached at one context a record. -/
theorem line_cone_is_the_hops_from_two_records_on (x y : LineRecord)
    (h2 : 2 ≤ y.count - x.count) :
    OnCone x y ↔ x ≤ y ∧ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count) := by
  rw [line_onCone_iff]
  constructor
  · rintro ⟨hle, h | h | h⟩
    · exact ⟨hle, Or.inl h⟩
    · exact ⟨hle, Or.inr h⟩
    · omega
  · rintro ⟨hle, h | h⟩
    · exact ⟨hle, Or.inl h⟩
    · exact ⟨hle, Or.inr (Or.inl h)⟩

theorem waiting_one_record_is_on_the_cone (x : LineRecord) :
    OnCone x ⟨x.count + 1, x.ctx⟩ := by
  rw [line_onCone_iff]
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · rw [le_iff]
    dsimp only
    constructor <;> omega
  · dsimp only
    omega

theorem waiting_two_records_is_inside (x : LineRecord) :
    InsideCone x ⟨x.count + 2, x.ctx⟩ := by
  have hle : x ≤ (⟨x.count + 2, x.ctx⟩ : LineRecord) := by
    rw [le_iff]
    dsimp only
    constructor <;> omega
  refine ⟨hle, fun hch => ?_⟩
  have h := ((line_onCone_iff _ _).mp ⟨hle, hch⟩).2
  dsimp only at h
  omega

/-- The line's records do not fill the grid of its two ways. -/
theorem toTwoWay_does_not_hold_all_between : ¬ HoldsAllBetween toTwoWay := by
  intro hall
  have hlo : toTwoWay ⟨0, 0⟩ ≤ ((1, 0) : ℤ × ℤ) := by
    rw [Prod.le_def]
    simp [toTwoWay]
  have hhi : ((1, 0) : ℤ × ℤ) ≤ toTwoWay ⟨1, 0⟩ := by
    rw [Prod.le_def]
    simp [toTwoWay]
  obtain ⟨z, hz⟩ := hall ⟨0, 0⟩ ⟨1, 0⟩ ((1, 0) : ℤ × ℤ) hlo hhi
  have h1 := (Prod.ext_iff.mp hz).1
  have h2 := (Prod.ext_iff.mp hz).2
  simp only [toTwoWay] at h1 h2
  omega

/-- Waiting one record reads as on the cone in the line world, and not in the grid of its two ways. -/
theorem waiting_is_on_the_cone_for_want_of_a_record_between :
    OnCone (⟨0, 0⟩ : LineRecord) ⟨1, 0⟩ ∧
    ¬ OnCone (toTwoWay ⟨0, 0⟩) (toTwoWay ⟨1, 0⟩) := by
  refine ⟨waiting_one_record_is_on_the_cone ⟨0, 0⟩, ?_⟩
  intro h
  have h' := ((APFPaper6.TwoWayWorld.onCone_iff_one_way _ _).mp h).2
  simp [toTwoWay] at h'

theorem interval_eq_cells (x y : LineRecord) :
    interval x y =
      ((toTwoWay y).1 - (toTwoWay x).1) * ((toTwoWay y).2 - (toTwoWay x).2) := by
  simp only [interval, toTwoWay]
  ring

theorem interval_nonneg_of_le (x y : LineRecord) (h : x ≤ y) : 0 ≤ interval x y := by
  obtain ⟨h1, h2⟩ := (le_iff x y).mp h
  rw [interval_eq_cells]
  apply mul_nonneg
  · simp only [toTwoWay]
    omega
  · simp only [toTwoWay]
    omega

theorem interval_zero_iff_on_the_hops (x y : LineRecord) :
    interval x y = 0 ↔ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count) := by
  rw [interval_eq_cells, mul_eq_zero]
  simp only [toTwoWay]
  constructor
  · rintro (h | h)
    · right
      omega
    · left
      omega
  · rintro (h | h)
    · right
      omega
    · left
      omega

/-- The records later add over any record between. -/
theorem records_later_add (x z y : LineRecord) :
    (z.count - x.count) + (y.count - z.count) = y.count - x.count := by
  omega

/-- A clock that reads the interval reads no more on two legs than on the straight stretch. -/
theorem moving_clock_reads_less (x z y : LineRecord) (hxz : x ≤ z) (hzy : z ≤ y) (s t r : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs2 : s ^ 2 = ((interval x z : ℤ) : ℝ))
    (ht2 : t ^ 2 = ((interval z y : ℤ) : ℝ)) (hr2 : r ^ 2 = ((interval x y : ℤ) : ℝ)) :
    s + t ≤ r := by
  obtain ⟨h1, h2⟩ := (le_iff x z).mp hxz
  obtain ⟨h3, h4⟩ := (le_iff z y).mp hzy
  have ia : (0 : ℤ) ≤ (z.count - x.count) + (z.ctx - x.ctx) := by omega
  have ib : (0 : ℤ) ≤ (z.count - x.count) - (z.ctx - x.ctx) := by omega
  have ic : (0 : ℤ) ≤ (y.count - z.count) + (y.ctx - z.ctx) := by omega
  have id' : (0 : ℤ) ≤ (y.count - z.count) - (y.ctx - z.ctx) := by omega
  have ha : (0 : ℝ) ≤ (((z.count - x.count) + (z.ctx - x.ctx) : ℤ) : ℝ) := by exact_mod_cast ia
  have hb : (0 : ℝ) ≤ (((z.count - x.count) - (z.ctx - x.ctx) : ℤ) : ℝ) := by exact_mod_cast ib
  have hc : (0 : ℝ) ≤ (((y.count - z.count) + (y.ctx - z.ctx) : ℤ) : ℝ) := by exact_mod_cast ic
  have hd : (0 : ℝ) ≤ (((y.count - z.count) - (y.ctx - z.ctx) : ℤ) : ℝ) := by exact_mod_cast id'
  refine APFPaper6.TwoWayWorld.sum_le_of_squares_eq_cells _ _ _ _ s t r ha hb hc hd hs ht hr ?_ ?_ ?_
  · rw [hs2]
    simp only [interval]
    push_cast
    ring
  · rw [ht2]
    simp only [interval]
    push_cast
    ring
  · rw [hr2]
    simp only [interval]
    push_cast
    ring

/-- Out three contexts in five records and back in five. -/
theorem out_three_contexts_and_back :
    interval ⟨0, 0⟩ ⟨5, 3⟩ = 16 ∧ interval ⟨5, 3⟩ ⟨10, 0⟩ = 16 ∧ interval ⟨0, 0⟩ ⟨10, 0⟩ = 100 ∧
    (⟨0, 0⟩ : LineRecord) ≤ ⟨5, 3⟩ ∧ (⟨5, 3⟩ : LineRecord) ≤ ⟨10, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [interval]
  · simp [interval]
  · simp [interval]
  · rw [le_iff]
    dsimp only
    constructor <;> omega
  · rw [le_iff]
    dsimp only
    constructor <;> omega

end APFPaper6.LineWorld
