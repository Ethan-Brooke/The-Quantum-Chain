/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_the_K5_reading_checked_a_ways_records_forget_every_nonzero_gaussian_multiple_so_numbers_with_one_rank_one_matrix_are_one_B01_object
title: The K5 reading checked: a way's records forget every nonzero Gaussian multiple, so numbers with one rank-one
 matrix are one B01 object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 12:01 Pacific: "C first then a", on the TEE_UP by Sib of 08:26, call K5-R
 (c): check what the world's kept records tell apart among a way's numbers, before (a) comes back to him.
status: PROVED (standard axioms).
statement: in words. The mark world (Paper 6): a state is its six records and a way's number; its fragments are a
 reading, a making of a side (it runs where that side's part is not nought) and the turn to the next axis (the
 relay). B01's object of a state is its continuation profile at capacity six.
 1. The relay and a making each commute with multiplying the number by a Gaussian integer.
 2. After multiplying by a nonzero Gaussian integer, a side is open exactly where it was.
 3. So every fragment runs on the multiplied state exactly where it runs on the state, and leaves the multiplied
    state of what it leaves.
 4. So a word runs from the multiplied state exactly when it runs from the state.
 5. So a state and the state with its number times any nonzero Gaussian integer have one profile: one B01 object.
 6. Two of the world's numbers with one rank-one matrix, under the same records, are one B01 object. (By the K5
    step's statement 2 they differ by a phase c; read off a part of the number that is not nought, c is a ratio
    of Gaussian integers, and statement 5 applies to both sides.)
 7. The records forget the weight too: (1, 0) and (2, 0) are one B01 object, yet their rank-one matrices differ.
note: What it shows for the K5 reading (call K5-R). Everything the rank-one matrix forgets, a way's own records
 forget too: no two numbers the world's records tell apart have one rank-one matrix. So reading (a) identifies
 nothing the world sees. What (a) adds runs the other way: the rank-one matrix keeps the weight, which a way's
 records forget (statement 7); whether they also merge some rays is not typed here. Records here are the mark world's kept records,
 B06's, read through B01's profile; record 153's records (any proposition a common knock leaves alone, as typed in
 side pass 16) are a wider class and are not what is checked. This packet imports the K5 step (Closet 3f19f48),
 not yet carried. Research packet, Closet; not a count change. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged. Nothing here says a trace, a weight or a share is a probability.
-/
import Definitions.Def_APFSib_AWaysNumberTimesAGaussianIntegerAndAStateOfTheMarkWorldWithItsNumberSoMultiplied
import Theorems.Thm_APFSib_the_K5_step_a_ways_number_read_up_to_a_common_phase_is_its_rank_one_matrix_and_a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation

set_option autoImplicit false

namespace APFSib.KFiveReading

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkWorld Matrix Complex

/-- **1a.** The relay commutes with a Gaussian multiple. -/
theorem the_relay_commutes_with_a_gaussian_multiple (a b : ℤ) (q : Num4) :
    relay (gmul a b q) = gmul a b (relay q) := by
  ext <;> simp only [relay, gmul] <;> ring

/-- **1b.** A making commutes with a Gaussian multiple. -/
theorem a_making_commutes_with_a_gaussian_multiple (a b : ℤ) (s : Bool) (q : Num4) :
    partOn s (gmul a b q) = gmul a b (partOn s q) := by
  cases s <;> ext <;> simp [partOn, gmul]

/-- A part times a nonzero Gaussian integer is nought exactly when the part is. -/
theorem a_part_times_a_nonzero_gaussian_integer_is_nought_exactly_when_it_is (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (r x : ℤ) : (r * a - x * b = 0 ∧ r * b + x * a = 0) ↔ (r = 0 ∧ x = 0) := by
  have hn : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg b]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg a]
  constructor
  · rintro ⟨h1, h2⟩
    have e : (r * a - x * b) ^ 2 + (r * b + x * a) ^ 2 = (r ^ 2 + x ^ 2) * (a ^ 2 + b ^ 2) := by ring
    rw [h1, h2] at e
    have hsum : r ^ 2 + x ^ 2 = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact h
      · exact absurd h (ne_of_gt hn)
    have hr : r ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg x]
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg x]
    exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 hr, pow_eq_zero_iff (two_ne_zero) |>.1 hx⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- **2.** After multiplying by a nonzero Gaussian integer, a side is open exactly where it was. -/
theorem a_side_is_open_after_a_nonzero_multiple_exactly_when_before (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (s : Bool)
    (q : Num4) : SideOpen s (gmul a b q) ↔ SideOpen s q := by
  cases s
  · show (q.y * a - q.z * b ≠ 0 ∨ q.y * b + q.z * a ≠ 0) ↔ (q.y ≠ 0 ∨ q.z ≠ 0)
    rw [← not_and_or, ← not_and_or, a_part_times_a_nonzero_gaussian_integer_is_nought_exactly_when_it_is a b hab]
  · show (q.r * a - q.x * b ≠ 0 ∨ q.r * b + q.x * a ≠ 0) ↔ (q.r ≠ 0 ∨ q.x ≠ 0)
    rw [← not_and_or, ← not_and_or, a_part_times_a_nonzero_gaussian_integer_is_nought_exactly_when_it_is a b hab]

/-- **3.** Every fragment runs on the multiplied state exactly where it runs on the state, and leaves the
multiplied state of what it leaves. -/
theorem a_fragment_runs_and_acts_alike_on_a_multiple (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) {g h : Fin 3} (f : Fr g h)
    (x : St) : (runs f (gmulSt a b x) ↔ runs f x) ∧ act f (gmulSt a b x) = gmulSt a b (act f x) := by
  cases f with
  | rd s => exact ⟨Iff.rfl, rfl⟩
  | mk s =>
    exact ⟨a_side_is_open_after_a_nonzero_multiple_exactly_when_before a b hab s x.2,
      Prod.ext rfl (a_making_commutes_with_a_gaussian_multiple a b s x.2)⟩
  | cross => exact ⟨Iff.rfl, Prod.ext rfl (the_relay_commutes_with_a_gaussian_multiple a b x.2)⟩

/-- **4.** A word runs from the multiplied state exactly when it runs from the state. -/
theorem a_word_runs_from_a_multiple_exactly_when_it_runs (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ {g h : Fin 3} (w : Word Fr g h) (x : St),
      (∃ z : St, Executes step w (gmulSt a b x) z) ↔ ∃ z : St, Executes step w x z
  | _, _, Word.nil _, x => ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨gmulSt a b x, rfl⟩⟩
  | _, _, Word.cons f w, x => by
    obtain ⟨hr, ha⟩ := a_fragment_runs_and_acts_alike_on_a_multiple a b hab f x
    have ih := a_word_runs_from_a_multiple_exactly_when_it_runs a b hab w (act f x)
    constructor
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2, ha] at hz
      obtain ⟨z', hz'⟩ := ih.1 ⟨z, hz⟩
      exact ⟨z', act f x, ⟨hr.1 hy1, rfl⟩, hz'⟩
    · rintro ⟨z, y, ⟨hy1, hy2⟩, hz⟩
      rw [hy2] at hz
      obtain ⟨z', hz'⟩ := ih.2 ⟨z, hz⟩
      refine ⟨z', act f (gmulSt a b x), ⟨hr.2 hy1, rfl⟩, ?_⟩
      rw [ha]
      exact hz'

/-- **5.** A state and the state with its number times a nonzero Gaussian integer have one profile. -/
theorem a_state_and_its_number_times_a_nonzero_gaussian_integer_have_one_profile (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (g : Fin 3) (x : St) : InClass g (gmulSt a b x) = InClass g x := by
  funext w
  apply propext
  show Cont step resource calibration cap g (gmulSt a b x) w ↔ Cont step resource calibration cap g x w
  unfold Cont
  rw [a_word_runs_from_a_multiple_exactly_when_it_runs a b hab w.2 x]

/-- **5.** So they are one B01 object. -/
theorem a_state_and_its_number_times_a_nonzero_gaussian_integer_are_one_object (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (g : Fin 3) (x : St) :
    APFB01.physicalClass (InClass g) (gmulSt a b x) = APFB01.physicalClass (InClass g) x :=
  Quot.sound (a_state_and_its_number_times_a_nonzero_gaussian_integer_have_one_profile a b hab g x)

/-- A Gaussian multiple read in complex numbers. -/
theorem a_gaussian_multiple_read_in_complex_numbers (a b : ℤ) (q : Num4) :
    APFSib.Place.cpart (gmul a b q) = (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) • APFSib.Place.cpart q := by
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [APFSib.Place.cpart, gmul] <;> ring

/-- A way's number is fixed by its two complex parts. -/
theorem a_number_is_fixed_by_its_complex_parts {u v : Num4}
    (h : APFSib.Place.cpart u = APFSib.Place.cpart v) : u = v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [APFSib.Place.cpart, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mk.injEq,
    Int.cast_inj] at h0 h1
  exact Num4.ext h0.1 h0.2 h1.1 h1.2

/-- A Gaussian integer read as a complex number is nought exactly when it is. -/
theorem a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is (a b : ℤ) :
    (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) = 0 ↔ (a = 0 ∧ b = 0) := by
  rw [Complex.ext_iff]
  simp

/-- **6.** Two of the world's numbers with one rank-one matrix, under the same records, have one profile. -/
theorem numbers_with_one_rank_one_matrix_have_one_profile (g : Fin 3) (rec : Rc → Bool) (u v : Num4)
    (h : vecMulVec (APFSib.Place.cpart u) (star (APFSib.Place.cpart u)) =
      vecMulVec (APFSib.Place.cpart v) (star (APFSib.Place.cpart v))) :
    InClass g (rec, u) = InClass g (rec, v) := by
  obtain ⟨c, hc, huv⟩ :=
    APFSib.TheKFiveStep.the_rank_one_matrix_reads_a_number_up_to_a_common_phase _ _ h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  -- the common step: a part `j` of v not nought gives Gaussian integers α (of u) and β (of v)
  have via : ∀ (a b a' b' : ℤ),
      (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) ≠ 0 →
      (⟨(a' : ℝ), (b' : ℝ)⟩ : ℂ) = c * ⟨(a : ℝ), (b : ℝ)⟩ →
      InClass g (rec, u) = InClass g (rec, v) := by
    intro a b a' b' hβ hα
    have hβ' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hβ ((a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is a b).2 hn)
    have hα' : a' ≠ 0 ∨ b' ≠ 0 := by
      by_contra hn
      push Not at hn
      have h0 := (a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is a' b').2 hn
      rw [hα] at h0
      exact hβ ((mul_eq_zero.1 h0).resolve_left hc0)
    have e : gmul a b u = gmul a' b' v := by
      apply a_number_is_fixed_by_its_complex_parts
      rw [a_gaussian_multiple_read_in_complex_numbers, a_gaussian_multiple_read_in_complex_numbers, huv, hα,
        smul_smul, mul_comm]
    calc InClass g (rec, u) = InClass g (gmulSt a b (rec, u)) :=
          (a_state_and_its_number_times_a_nonzero_gaussian_integer_have_one_profile a b hβ' g (rec, u)).symm
      _ = InClass g (gmulSt a' b' (rec, v)) := by
          show InClass g (rec, gmul a b u) = InClass g (rec, gmul a' b' v)
          rw [e]
      _ = InClass g (rec, v) :=
          a_state_and_its_number_times_a_nonzero_gaussian_integer_have_one_profile a' b' hα' g (rec, v)
  have hu0 := congrFun huv 0
  have hu1 := congrFun huv 1
  simp only [APFSib.Place.cpart, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    smul_eq_mul] at hu0 hu1
  by_cases h0 : (⟨(v.r : ℝ), (v.x : ℝ)⟩ : ℂ) = 0
  · by_cases h1 : (⟨(v.y : ℝ), (v.z : ℝ)⟩ : ℂ) = 0
    · have hv := (a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is _ _).1 h0
      have hv' := (a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is _ _).1 h1
      have hu := (a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is u.r u.x).1
        (by rw [hu0, h0, mul_zero])
      have hu' := (a_gaussian_integer_is_nought_in_complex_numbers_exactly_when_it_is u.y u.z).1
        (by rw [hu1, h1, mul_zero])
      have : u = v := Num4.ext (by rw [hu.1, hv.1]) (by rw [hu.2, hv.2]) (by rw [hu'.1, hv'.1])
        (by rw [hu'.2, hv'.2])
      rw [this]
    · exact via v.y v.z u.y u.z h1 hu1
  · exact via v.r v.x u.r u.x h0 hu0

/-- **6.** So they are one B01 object. -/
theorem numbers_with_one_rank_one_matrix_are_one_object (g : Fin 3) (rec : Rc → Bool) (u v : Num4)
    (h : vecMulVec (APFSib.Place.cpart u) (star (APFSib.Place.cpart u)) =
      vecMulVec (APFSib.Place.cpart v) (star (APFSib.Place.cpart v))) :
    APFB01.physicalClass (InClass g) (rec, u) = APFB01.physicalClass (InClass g) (rec, v) :=
  Quot.sound (numbers_with_one_rank_one_matrix_have_one_profile g rec u v h)

/-- **7.** The records forget the weight too: (1, 0) and (2, 0) are one B01 object, yet their rank-one matrices
differ. -/
theorem the_records_forget_the_weight_the_rank_one_matrix_keeps (g : Fin 3) (rec : Rc → Bool) :
    APFB01.physicalClass (InClass g) (rec, (⟨1, 0, 0, 0⟩ : Num4)) =
        APFB01.physicalClass (InClass g) (rec, (⟨2, 0, 0, 0⟩ : Num4)) ∧
      vecMulVec (APFSib.Place.cpart ⟨1, 0, 0, 0⟩) (star (APFSib.Place.cpart ⟨1, 0, 0, 0⟩)) ≠
        vecMulVec (APFSib.Place.cpart ⟨2, 0, 0, 0⟩) (star (APFSib.Place.cpart ⟨2, 0, 0, 0⟩)) := by
  refine ⟨?_, ?_⟩
  · have e : gmulSt 2 0 (rec, (⟨1, 0, 0, 0⟩ : Num4)) = (rec, ⟨2, 0, 0, 0⟩) := by
      simp [gmulSt, gmul]
    have := a_state_and_its_number_times_a_nonzero_gaussian_integer_are_one_object 2 0 (Or.inl two_ne_zero) g
      (rec, ⟨1, 0, 0, 0⟩)
    rw [e] at this
    exact this.symm
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [vecMulVec_apply, APFSib.Place.cpart, Complex.ext_iff] at h00
    norm_num at h00

end APFSib.KFiveReading
