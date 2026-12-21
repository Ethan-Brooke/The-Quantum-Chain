/-
APF Foundation Ledger — theorem node (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; research, record 196)
name: APFBuilder_the_occupant_from_the_void_to_saturation_on_the_B06_tariff_the_record_count_is_at_most_the_floor_of_C_over_epsilon_saturation_is_that_count_and_the_void_step_always_fits
title: The occupant from the void to saturation, on B06's tariff: the record count is at most the floor of C over
 epsilon, saturation is exactly that count, and the void step always fits
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-21 12:57 Pacific ("Good - let's get out a tall shovel and dig in here"),
 answering this seat's offer of 12:54 to restate the saturation bound on today's B06 tariff beside row 3745, and
 12:58 ("See latest from void and coordinate efforts"). Void's two-bound investigation (Drive
 void_occupant_saturation: INVESTIGATION_01, 15 December; UPDATE_2026-12-19_epsilon_and_multiplicity), which gives
 the accounting by hand: bill = epsilon |K| <= C, so |K| <= floor (C / epsilon), and no room for one more record
 when the remainder is under epsilon. The older typing on file is APFB05's no_room_for_new_record (B05 vocabulary,
 inputs 2026-10-04.1, not joined to the chain). Auditors 243 and 244: the empty bill is said of a step that keeps no
 record, not of one that draws no individual distinction. Used: row 330's forms (cost, PaysEpsilon,
 SomeStepDrawsNothing) and row 3745 (the_bill_as_a_sum, control_one_kept_record_of_two_distinctions).
status: RESEARCH. Theorems on row 330's forms and row 3745; no definitions.
statement: A step g of a context keeps the records keeps g; its bill is row 330's cost, epsilon for each; C is the
 context's capacity. With epsilon positive and the bill at most C:
 1. The void rung: a step that keeps no record bills nothing.
 2. The ceiling: the number of kept records is at most the floor of C over epsilon.
 3. Room for one more: a record not yet kept can be added at a cost of at most C exactly when the remainder C less the bill is at
    least epsilon.
 4. Saturation: the remainder is under epsilon exactly when the number of kept records is the floor of C over
    epsilon.
 5. Every rung fits: each count from nought to the floor of C over epsilon costs no more than C.
 6. The void step always fits: adding the kept set of a step that keeps no record changes no bill, so at every
    rung, saturation included, a record-free step is never priced out.
 7. Saturation does not bound K1: with C equal to epsilon, one kept record of two distinctions saturates the
    context, and the form of K1's table on the all-ones vector is four times C.
note: The void (no record kept) and saturation (no room for one more record) are the two ends of one count, the
 number of kept records, from nought to floor (C / epsilon), in steps of epsilon. A record-free step is priced at
 nought, so saturation stops new records and not continuation. A singularity in the general-relativistic sense is
 an end of continuation (an incomplete, inextendible causal geodesic); saturation is not one on this tariff. This
 file does not show that any rung is attained by an admissible protocol, that one protocol's parts give the rungs
 (each part is its own execution with its own bill), that saturation is a horizon or a black hole, or any density.
 No count change is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFBuilder_B06_and_K1_occupant_first_the_kept_records_give_the_bill_and_K1s_table_the_own_record_gives_K1_and_the_bill_is_the_tables_form_exactly_when_no_kept_record_is_joint
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFBuilder.VoidToSaturation

open APFB06.FormsAtRevision1128 APFBuilder.OccupantFirstK1

variable {Rec : Type*} {G : Type*}

/-- The bill of a step, in the reals: epsilon times the number of records it keeps. -/
theorem the_bill_in_the_reals (eps : ℚ) (keeps : G → Finset Rec) (g : G) :
    ((cost eps keeps g : ℚ) : ℝ) = (eps : ℝ) * (keeps g).card := by
  unfold cost
  push_cast
  ring

/-- 1. **The void rung.** A step that keeps no record bills nothing. -/
theorem the_void_bills_nothing (eps : ℚ) (keeps : G → Finset Rec) (g : G) (h : keeps g = ∅) :
    cost eps keeps g = 0 := by
  unfold cost
  rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- 1. Row 330's witness that some step draws nothing is a step that keeps no record, so it bills nothing. -/
theorem some_step_bills_nothing (eps : ℚ) (keeps : G → Finset Rec) (h : SomeStepDrawsNothing keeps) :
    ∃ g, cost eps keeps g = 0 := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, the_void_bills_nothing eps keeps g hg⟩

/-- 2. **The ceiling.** With epsilon positive and the bill at most C, the number of kept records is at most the
floor of C over epsilon. -/
theorem the_record_count_is_at_most_the_floor (eps : ℚ) (heps : PaysEpsilon eps) (C : ℝ)
    (keeps : G → Finset Rec) (g : G) (hC : ((cost eps keeps g : ℚ) : ℝ) ≤ C) :
    (keeps g).card ≤ ⌊C / (eps : ℝ)⌋₊ := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  rw [the_bill_in_the_reals] at hC
  apply Nat.le_floor
  rw [le_div_iff₀ hpos]
  linarith

/-- 3. **Room for one more.** A record not yet kept can be added at a cost of at most C exactly when the remainder, C less the
bill, is at least epsilon. -/
theorem room_for_one_more_iff [DecidableEq Rec] (eps : ℚ) (C : ℝ) (keeps : G → Finset Rec) (g : G) (r : Rec)
    (hr : r ∉ keeps g) :
    (eps : ℝ) * (insert r (keeps g)).card ≤ C ↔ (eps : ℝ) ≤ C - ((cost eps keeps g : ℚ) : ℝ) := by
  rw [Finset.card_insert_of_notMem hr, the_bill_in_the_reals]
  push_cast
  constructor <;> intro h <;> linarith

/-- 4. **Saturation.** With epsilon positive and the bill at most C, the remainder is under epsilon exactly when
the number of kept records is the floor of C over epsilon. -/
theorem saturated_iff_the_count_is_the_floor (eps : ℚ) (heps : PaysEpsilon eps) (C : ℝ)
    (keeps : G → Finset Rec) (g : G) (hC : ((cost eps keeps g : ℚ) : ℝ) ≤ C) :
    C - ((cost eps keeps g : ℚ) : ℝ) < eps ↔ (keeps g).card = ⌊C / (eps : ℝ)⌋₊ := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  have hle := the_record_count_is_at_most_the_floor eps heps C keeps g hC
  rw [the_bill_in_the_reals] at hC ⊢
  have hk0 : (0 : ℝ) ≤ (keeps g).card := Nat.cast_nonneg _
  have hC0 : 0 ≤ C / (eps : ℝ) := by
    apply div_nonneg _ hpos.le
    nlinarith
  constructor
  · intro h
    have hlt : C / (eps : ℝ) < ((keeps g).card : ℝ) + 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    have hfl : ⌊C / (eps : ℝ)⌋₊ < (keeps g).card + 1 := by
      rw [Nat.floor_lt hC0]
      exact_mod_cast hlt
    omega
  · intro h
    have hlt : C / (eps : ℝ) < (⌊C / (eps : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← h, div_lt_iff₀ hpos] at hlt
    linarith

/-- 5. **Every rung fits.** Each count from nought to the floor of C over epsilon costs no more than C, for C not
negative. -/
theorem every_rung_fits (eps : ℚ) (heps : PaysEpsilon eps) (C : ℝ) (hC0 : 0 ≤ C) (n : ℕ)
    (hn : n ≤ ⌊C / (eps : ℝ)⌋₊) :
    (eps : ℝ) * n ≤ C := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  have h1 : (n : ℝ) ≤ C / (eps : ℝ) :=
    le_trans (by exact_mod_cast hn) (Nat.floor_le (div_nonneg hC0 hpos.le))
  rw [le_div_iff₀ hpos] at h1
  linarith

/-- 6. **The void step always fits.** Joining the kept set of a step that keeps no record changes no bill: at
every rung, saturation included, a record-free step is never priced out. -/
theorem the_void_step_always_fits [DecidableEq Rec] (eps : ℚ) (C : ℝ) (keeps : G → Finset Rec) (g g₀ : G)
    (h₀ : keeps g₀ = ∅) (hC : ((cost eps keeps g : ℚ) : ℝ) ≤ C) :
    (eps : ℝ) * (keeps g ∪ keeps g₀).card = ((cost eps keeps g : ℚ) : ℝ) ∧
      (eps : ℝ) * (keeps g ∪ keeps g₀).card ≤ C := by
  have h : (eps : ℝ) * (keeps g ∪ keeps g₀).card = ((cost eps keeps g : ℚ) : ℝ) := by
    rw [h₀, Finset.union_empty, the_bill_in_the_reals]
  exact ⟨h, h ▸ hC⟩

/-- 7. **Saturation does not bound K1.** With C equal to epsilon, one kept record of two distinctions saturates the
context, and the form of K1's table on the all-ones vector is four times C. -/
theorem saturation_does_not_bound_K1 (eps : ℚ) (heps : PaysEpsilon eps) (joint : Unit → Bool) :
    ((cost eps (fun _ : Unit => ({()} : Finset Unit)) () : ℚ) : ℝ) = eps ∧
      (eps : ℝ) - ((cost eps (fun _ : Unit => ({()} : Finset Unit)) () : ℚ) : ℝ) < eps ∧
      APFPaper5.K1.tableForm
          (APFPaper5.K1.partyScore (fun a => if a ∈ ({()} : Finset Unit) then (eps : ℝ) else 0)
            (APFPaper5.K1.keepsB (fun (d : Bool) (_a : Unit) => decide (d ∈ (Finset.univ : Finset Bool))) joint))
          (fun _ => 1) (fun _ => 1) = 4 * eps := by
  have hpos : (0 : ℝ) < eps := by exact_mod_cast heps
  obtain ⟨h1, h2, _⟩ := control_one_kept_record_of_two_distinctions eps joint
  refine ⟨h1, ?_, h2⟩
  rw [h1]
  linarith

end APFBuilder.VoidToSaturation
