/-
name: APFSib_the_share_of_whole_bills_that_an_event_returns_on_families_kept_apart_is_a_trace_and_the_bills_say_which_events_are_questions_and_which_are_changes
title: The share of whole bills that an event returns on families kept apart is a trace, and the bills say which events are questions and which are changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem on the rebuilt occupant, Closet d8a13b846, 22 December 2026, on the author's word to him of 15:37, "It's discharged what's next";
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings.
 1. the_share_is_a_trace: the share is the trace of the state's matrix times the event's effect.
 2. the_bills_say: the share is at most one on every state just when the effect is at most the unit, and one on every state just when it is the unit.
 3. a_change_carries_states_on: an event that returns just what was there takes a state to a state, by its map.
note: A share of whole bills compares several fresh launches. It is not said to be how often an answer comes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_StatesAsFamiliesKeptApartTheShareOfWholeBillsAndQuestionsQuestionsAskedTogetherAndChangesSaidInBills
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Definitions.Def_APFSib_OneEventAfterAnother

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Kronecker

variable {m n : ℕ}

theorem pos_iff (A : Matrix (Fin n) (Fin n) ℂ) : APFTarget.Pos A ↔ A.PosSemidef := by
  rw [states_determine_the_order]
  have f : ∀ v : Fin n → ℂ, (∑ i, ∑ j, star (v i) * A i j * v j) = star v ⬝ᵥ (A *ᵥ v) := fun v => by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]
  constructor
  · rintro ⟨h, p⟩
    exact ⟨by ext i j; rw [conjTranspose_apply]; exact (h j i).symm, fun y => by have := p y; rw [f] at this; exact this⟩
  · rintro ⟨h, p⟩
    exact ⟨fun i j => (congrFun (congrFun h j) i).symm, fun y => by rw [f]; exact p y⟩

theorem outerOf_cons (P : List (Outs n)) (F : List (List (Outs n))) :
    outerOf (P :: F) = vecMulVec (famNum P) (star (famNum P)) + outerOf F := by simp [outerOf]

theorem outerOf_append (F G : List (List (Outs n))) : outerOf (F ++ G) = outerOf F + outerOf G := by simp [outerOf]

theorem outerOf_pos (F : List (List (Outs n))) : (outerOf F).PosSemidef := by
  induction F with
  | nil => simpa [outerOf] using PosSemidef.zero
  | cons P F ih => rw [outerOf_cons]; exact (posSemidef_vecMulVec_self_star _).add ih

theorem outerOf_trace_real (F : List (List (Outs n))) : (outerOf F).trace = ((outerOf F).trace.re : ℂ) :=
  Complex.ext rfl ((Complex.le_def.1 (outerOf_pos F).trace_nonneg).2).symm

theorem outerOf_big {F : List (List (Outs n))} (h : ∃ P ∈ F, famNum P ≠ 0) : 0 < (outerOf F).trace.re := by
  induction F with
  | nil => simp at h
  | cons P F ih =>
      rw [outerOf_cons, trace_add, Complex.add_re, trace_vecMulVec, dotProduct_comm]
      have a : 0 ≤ (outerOf F).trace.re := (Complex.le_def.1 (outerOf_pos F).trace_nonneg).1
      by_cases hP : famNum P = 0
      · obtain ⟨Q, hQ, h0⟩ := h
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact absurd hP h0
        · have := ih ⟨Q, hQ, h0⟩; rw [hP]; simpa using this
      · have := (Complex.lt_def.1 (dotProduct_star_self_pos_iff.2 hP)).1
        simp only [Complex.zero_re] at this; linarith

theorem some_is_kept {F : List (List (Outs n))} (h : outerOf F ≠ 0) : ∃ P ∈ F, famNum P ≠ 0 := by
  by_contra c
  push Not at c
  refine h ?_
  rw [outerOf, List.map_congr_left fun P hP => show vecMulVec (famNum P) (star (famNum P)) = 0 by rw [c P hP]; simp]
  simp

theorem rho_pos (F : List (List (Outs n))) : (rho F).PosSemidef := by
  have h : (0 : ℝ) ≤ (outerOf F).trace.re := (Complex.le_def.1 (outerOf_pos F).trace_nonneg).1
  rw [rho, ← Complex.ofReal_inv, Complex.coe_smul]
  exact (outerOf_pos F).smul (inv_nonneg.2 h)

theorem rho_trace (F : Kept n) : (rho F.1).trace = 1 := by
  have h := (outerOf_big F.2).ne'
  rw [rho, trace_smul, smul_eq_mul]
  conv_lhs => rw [outerOf_trace_real F.1]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 h)

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

theorem share_of_one_family (N L : ℕ) (E : Event n) (P : List (Outs n)) : share eps T N L E [P] = returnedBy eps T N L E P := by
  simp [share, paid, returnedBy]

include hT in
theorem paid_eq (S : Branch n) (F : List (List (Outs n))) : paid eps T S F = eps * (outerOf F * ((runNum S)ᴴ * runNum S)).trace.re := by
  induction F with
  | nil => simp [paid, outerOf]
  | cons P F ih =>
      rw [paid, List.map_cons, List.sum_cons, ← paid, ih, ownScore_eq eps T hT, outerOf_cons, add_mul, trace_add, Complex.add_re, trace_against]
      simp only [twoEnded, LinearMap.coe_mk, AddHom.coe_mk]; ring

include heps hT in
/-- **1. The share is the trace rule:** the trace of the state's matrix times the event's effect, and the trace of what the
event makes of the state's matrix. -/
theorem the_share_is_a_trace (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : Kept n) :
    share eps T N L E F.1 = (rho F.1 * backOf N L E).trace.re ∧ share eps T N L E F.1 = (actOf N L E (rho F.1)).trace.re := by
  have big := outerOf_big F.2
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have num : (E.map fun S => paid eps T S F.1).sum = eps * (outerOf F.1 * (E.map fun S => (runNum S)ᴴ * runNum S).sum).trace.re := by
    induction E with
    | nil => simp
    | cons S E ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, paid_eq eps T hT, mul_add, trace_add, Complex.add_re]; ring
  have den : paid eps T (reference n L) F.1 = eps * (L ^ 2 * (outerOf F.1).trace.re) := by
    rw [paid_eq eps T hT, reference_num, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, mul_smul_comm, trace_smul, mul_one,
      Complex.smul_re, star_trivial, smul_eq_mul]; ring
  have st : share eps T N L E F.1 = (rho F.1 * backOf N L E).trace.re := by
    rw [share, num, den, rho, backOf, smul_mul_smul_comm, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    field_simp
  exact ⟨st, by rw [st, the_trace_of_what_it_makes]⟩

theorem backOf_pos (N L : ℕ) (E : Event n) : (backOf N L E).PosSemidef := by
  have l : ((E.map fun S => (runNum S)ᴴ * runNum S).sum).PosSemidef := by
    induction E with
    | nil => simpa using PosSemidef.zero
    | cons S E ih => rw [List.map_cons, List.sum_cons]; exact (posSemidef_conjTranspose_mul_self _).add ih
  rw [backOf, Complex.coe_smul]; exact l.smul (by positivity)

theorem trace_of_two_positive {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨v, hv⟩ := a_positive_matrix_is_a_sum_of_outer_products hA
  rw [hv, Finset.sum_mul, trace_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun α _ => by rw [trace_against]; exact (Complex.le_def.1 (hB.dotProduct_mulVec_nonneg _)).1

include heps hT in
theorem share_nonneg (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : Kept n) : 0 ≤ share eps T N L E F.1 := by
  rw [(the_share_is_a_trace eps heps T hT N L hN hL E F).1]; exact trace_of_two_positive (rho_pos _) (backOf_pos N L E)

include heps hT in
/-- **2. The bills say when an event is a question, and when it is a change.** -/
theorem the_bills_say (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) :
    ((∀ F : Kept n, share eps T N L E F.1 ≤ 1) ↔ (1 - backOf N L E).PosSemidef) ∧ ((∀ F : Kept n, share eps T N L E F.1 = 1) ↔ backOf N L E = 1) := by
  have acc := the_bills_keep_the_account eps heps T hT N L hN hL E
  have sh := fun F => (the_share_is_a_trace eps heps T hT N L hN hL E F).1
  refine ⟨⟨fun h => acc.1.1 fun P => ?_, fun h F => ?_⟩, ⟨fun h => acc.2.2.1.1 fun P => ?_, fun h F => ?_⟩⟩
  · rw [← share_of_one_family]; exact h (alone P)
  · have := trace_of_two_positive (rho_pos F.1) h
    rw [mul_sub, mul_one, trace_sub, Complex.sub_re, rho_trace F, Complex.one_re] at this
    rw [sh]; linarith
  · rw [← share_of_one_family]; exact h (alone P)
  · rw [sh, h, mul_one, rho_trace F, Complex.one_re]

theorem outerOf_ends (E : Event n) (F : List (List (Outs n))) : outerOf (endsKept E F) = (E.map fun S => runNum S * outerOf F * (runNum S)ᴴ).sum := by
  have one : ∀ (E : Event n) (P : List (Outs n)), outerOf (E.map fun S => endsAfter S P) =
      (E.map fun S => runNum S * vecMulVec (famNum P) (star (famNum P)) * (runNum S)ᴴ).sum := by
    intro E P
    induction E with
    | nil => simp [outerOf]
    | cons S E ih => rw [List.map_cons, outerOf_cons, ih, List.map_cons, List.sum_cons, endsAfter_num, mul_vecMulVec, vecMulVec_mul, star_mulVec]
  induction F with
  | nil => simp [endsKept, outerOf]
  | cons P F ih =>
      rw [show endsKept E (P :: F) = (E.map fun S => endsAfter S P) ++ endsKept E F from rfl, outerOf_append, ih, one, outerOf_cons]
      clear ih
      induction E with
      | nil => simp
      | cons S E ih =>
          rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ← ih, mul_add, add_mul]; abel

theorem outerOf_ends_act (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (F : List (List (Outs n))) :
    outerOf (endsKept E F) = ((N * L ^ 2 : ℝ) : ℂ) • actOf N L E (outerOf F) := by
  have : ((N * L ^ 2 : ℝ) : ℂ) * ((1 / (N * L ^ 2) : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity)]; simp
  rw [actOf_apply, smul_smul, this, one_smul, outerOf_ends]

/-- **3. A change takes states to states,** and the matrix of the ends is what the event's map makes of the state's matrix. -/
theorem a_change_carries_states_on (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (E : Event n) (h : backOf N L E = 1) (F : Kept n) :
    (∃ P ∈ endsKept E F.1, famNum P ≠ 0) ∧ rho (endsKept E F.1) = actOf N L E (rho F.1) := by
  have c0 : (0 : ℝ) < N * L ^ 2 := by positivity
  have c1 : ((N * L ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have big := outerOf_big F.2
  have tr : (outerOf (endsKept E F.1)).trace.re = N * L ^ 2 * (outerOf F.1).trace.re := by
    rw [outerOf_ends_act N L hN hL, trace_smul, the_trace_of_what_it_makes, h, mul_one, smul_eq_mul, Complex.re_ofReal_mul]
  constructor
  · refine some_is_kept fun z => ?_
    rw [z] at tr; simp only [trace_zero, Complex.zero_re] at tr
    exact (mul_pos c0 big).ne tr
  · rw [rho, tr, outerOf_ends_act N L hN hL, rho, map_smul, smul_smul, Complex.ofReal_mul, mul_inv, mul_comm _ (((outerOf F.1).trace.re : ℝ) : ℂ)⁻¹,
      mul_assoc, inv_mul_cancel₀ c1, mul_one]

end APFSib.ClosingOnTheOccupant
