/-
APF Foundation Ledger — theorem node (Sib, 2026-12-11; proposed for landing as the circle's end of record under R 177)
name: APFSib_the_circles_end_needs_only_respect_for_the_common_knock_when_walking_back_is_the_mirror_and_the_sense_or_a_walking_back_that_changes_something_must_stay
title: The circle's end needs only respect for the common knock when walking back is the mirror; the sense, or a
 walking back that changes something, must stay
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: R 177 (the author to the builder, 2026-12-11 19:57, "sibs"): Sib's sentence (a), a crossing sends numbers no
 record tells apart to numbers no record tells apart, is a case of B01 (an object is its continuation profile) and
 call 7 (records tell profiles apart), counted under them; its form at the circle's end is hsize, statement 4 here;
 when statement 4 lands as the circle's end of record, hk (record 143) leaves. MSG builder 321 asks for this file in
 master form. Made on the author's word of 19:23 ("do both"; MSG builder 318). Built on row 777 (counting pass 18,
 which splits hk into respect for the common knock and a kept sense), row 757 (the turn of a number), row 531 (the
 integer powers of a turn that never comes back are dense), and one Mathlib module.
status: PROVED (standard axioms). Proposed for landing; statement 4 is proposed as the circle's end of record.
statement: in words.
 1. An additive crossing that sends z and i z, which no phase-blind record tells apart (one size), to numbers of one
    size keeps the knock or reverses it. (Stronger than row 777's statement 1, which assumed the images differ by a
    power of i.)
 2. A crossing that keeps the knock is multiplication by its value at one; one that reverses it is that value times
    the mirror.
 3. The turn of a power is the power of the turn; the turns of the powers of a number that never comes back come
    near every point.
 4. (The circle's end with the knock respected.) With each crossing keeping sizes under the knock (hsize), walking
    back a ring map that changes something (hσ), hread and J3: the turns runs carry come near every point. Neither hk
    nor the sense is a premise. A reversing link reaches every point forward then back, by the powers of its number
    squared.
 5. (Nothing is lost.) Row 550's end follows from 4.
 6. The real-part link does not respect the common knock: it sends i to nought and one to a.
 7. (Control.) Without walking back that changes something, respect for the knock is not enough: a reversing link
    z ↦ a · (mirror of z), a the J3 example's number, keeps sizes, reads a at one and meets J3; walking back the
    identity, the turns take two values.
note: What it does to the count, under R 177. hsize is counted under B01 and call 7 (a crossing then a continuation
 is a continuation, so one object crossed gives one object; records are phase-blind by the counted K2 end, so on one
 number they see its size). hσ stays (statement 7 shows it, or the sense, is needed). hread stays under call 8 (R 171)
 and hJ3 under call 30. With statement 4 as the circle's end, hk is reached by no end. hk is not derived: its content
 is carried by hsize under R 177's reading. Statements 6 and 7 are kept as the evidence that hsize is needed and that
 hσ stays. Row 879 (atom pass 8) is an alternative at the circle's end, not an addition. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_a_crossing_that_keeps_side_by_side_drawing_and_respects_the_common_knock_keeps_it_or_reverses_it_so_hk_is_respect_for_the_common_knock_and_a_kept_sense
import Theorems.Thm_APFSib_call_29_by_theorem_every_turn_is_a_rotation_and_the_two_senses_of_the_counters_forced_quarter_turn_are_the_turns_of_one_plus_and_one_minus_i
import Theorems.Thm_APFOccupant_a_link_whose_number_never_comes_back_against_its_mirror_gives_the_circle_so_every_raw_link_of_three_and_every_raw_link_of_unequal_counts_does
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

set_option autoImplicit false
namespace APFSib.TheKnockRespected
open APFOccupant.AnyRings APFOccupant.Crossings APFOriented APFSib.CrossingKeepsTheKnock

/-- 1. An additive crossing that sends numbers no phase-blind record tells apart (z and i z, of one size) to numbers
of one size keeps the knock or reverses it. -/
theorem a_crossing_keeping_sizes_under_the_knock_keeps_it_or_reverses_it (f : GaussianInt →+ GaussianInt)
    (hsize : ∀ z, (f (iG * z)).norm = (f z).norm) :
    (∀ z, f (iG * z) = iG * f z) ∨ (∀ z, f (iG * z) = -iG * f z) := by
  set a := f 1 with ha
  set b := f iG with hb
  have h1 := hsize 1
  have h2 := hsize (1 + iG)
  rw [mul_one, ← hb] at h1
  have e2 : iG * (1 + iG) = -1 + iG := by ext <;> simp [iG]
  rw [e2, map_add, map_neg, map_add, ← ha, ← hb] at h2
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_neg, Zsqrtd.im_neg, ← ha] at h1 h2
  have hN : b.re ^ 2 + b.im ^ 2 = a.re ^ 2 + a.im ^ 2 := by nlinarith
  have horth : a.re * b.re + a.im * b.im = 0 := by nlinarith
  have hsq : (b.re * a.im - b.im * a.re) ^ 2 = (a.re ^ 2 + a.im ^ 2) ^ 2 := by nlinarith
  have key : b = iG * a ∨ b = -iG * a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · right
      have e1 : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by nlinarith
      have r1 : b.re - a.im = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
      have r2 : b.im + a.re = 0 := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
      ext <;> simp [iG] <;> omega
    · left
      have e1 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by nlinarith
      have r1 : b.re + a.im = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
      have r2 : b.im - a.re = 0 := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
      ext <;> simp [iG] <;> omega
  rcases key with hk | hk
  · left
    intro z
    rw [additive_decomp f (iG * z), additive_decomp f z, ← ha, ← hb, hk]
    ext <;> (simp [iG]; try ring)
  · right
    intro z
    rw [additive_decomp f (iG * z), additive_decomp f z, ← ha, ← hb, hk]
    ext <;> (simp [iG]; try ring)

/-- 2. A crossing that keeps the knock is multiplication by its value at one; one that reverses it is that value
times the mirror. -/
theorem keeping_is_multiplication (f : GaussianInt →+ GaussianInt) (h : ∀ z, f (iG * z) = iG * f z) (z : GaussianInt) :
    f z = f 1 * z := by
  have hb : f iG = iG * f 1 := by simpa using h 1
  rw [additive_decomp f z, hb]
  ext <;> (simp [iG]; try ring)

theorem reversing_is_multiplication_of_the_mirror (f : GaussianInt →+ GaussianInt)
    (h : ∀ z, f (iG * z) = -iG * f z) (z : GaussianInt) : f z = f 1 * star z := by
  have hb : f iG = -iG * f 1 := by simpa using h 1
  rw [additive_decomp f z, hb]
  ext <;> (simp [iG]; try ring)

/-- 3. The turn of a power is the power of the turn, and the turns of the powers of a number that never comes back
come near every point. -/
theorem turnOf_pow (b : GaussianInt) (hb : (b : ℂ) ≠ 0) (n : ℕ) : turnOf (b ^ n) = turnOf b ^ n := by
  have hbn : ((b ^ n : GaussianInt) : ℂ) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hb
  apply Circle.ext
  rw [APFSib.TurnFromCounting.turnOf_eq _ hbn, Circle.coe_pow, APFSib.TurnFromCounting.turnOf_eq _ hb, map_pow,
    map_pow, div_pow]

theorem the_turns_of_the_powers_are_dense (b : GaussianInt) (inf : ∀ n : ℕ, 0 < n → b ^ n ≠ star b ^ n) :
    DenseRange (fun n : ℕ => turnOf (b ^ n)) := by
  have hb : (b : ℂ) ≠ 0 := by
    intro h
    have h0 : b = 0 := GaussianInt.toComplex_injective (h.trans (map_zero _).symm)
    exact inf 1 one_pos (by simp [h0])
  have e : (fun n : ℕ => turnOf (b ^ n)) = fun n : ℕ => turnOf b ^ n := funext (turnOf_pow b hb)
  rw [e]
  apply denseRange_zpow_iff_pow.1
  apply APFOccupant.LinkCircle.powers_of_a_turn_that_never_comes_back_are_dense
  intro n hn h1
  apply inf n hn
  apply GaussianInt.toComplex_injective
  have hc := congrArg (fun c : Circle => (c : ℂ)) h1
  simp only [Circle.coe_pow, APFSib.TurnFromCounting.turnOf_eq _ hb, Circle.coe_one, div_pow] at hc
  have hs : (starRingEnd ℂ) (b : ℂ) ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).2 hb)
  rw [div_eq_one_iff_eq hs] at hc
  rw [map_pow, map_pow, hc]
  simp

/-- 4. **The circle's end with the knock respected and walking back the mirror:** `hk` replaced by respect for the
common knock (sizes kept, (a) of row 777); the sense is not assumed. A link that keeps the knock gives the powers of
its number going forward; one that reverses it gives the powers of its number squared, forward then back. -/
theorem the_circles_end_with_the_knock_respected_and_walking_back_the_mirror {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hsize : ∀ l z, (cross l (iG * z)).norm = (cross l z).norm)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) := by
  have hm := APFOccupant.Test.a_walk_back_that_changes_something_is_the_mirror σ hσ
  have inf := (APFOccupant.J3.J3_exactly_when_the_number_never_comes_back _).1 hJ3
  have step : ∀ h w, runNum cross σ (h :: w) = hopMap cross σ h (runNum cross σ w) := fun _ _ => rfl
  rcases a_crossing_keeping_sizes_under_the_knock_keeps_it_or_reverses_it (cross l₀) (hsize l₀) with hk | hr
  · have hmul := keeping_is_multiplication (cross l₀) hk
    have hrun : ∀ n, runNum cross σ (List.replicate n (l₀, true)) = numN (carried l₀) 0 ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, step, ih, pow_succ]
        simp only [hopMap, if_true]
        rw [hmul, hread, mul_comm]
    refine Dense.mono ?_ (the_turns_of_the_powers_are_dense _ inf)
    rintro _ ⟨n, rfl⟩
    exact ⟨List.replicate n (l₀, true), by simp only [hrun]⟩
  · have hmul := reversing_is_multiplication_of_the_mirror (cross l₀) hr
    have hrun : ∀ n, runNum cross σ ((List.replicate n [(l₀, true), (l₀, false)]).flatten) =
        (numN (carried l₀) 0 ^ 2) ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, List.flatten_cons, List.cons_append, List.cons_append, List.nil_append, step,
          step, ih]
        have e : ∀ z, cross l₀ z = numN (carried l₀) 0 * star z := fun z => by rw [hmul, hread]
        simp only [hopMap, if_true, Bool.false_eq_true, if_false, hm, e, star_mul, star_star]
        ring
    have inf2 : ∀ n : ℕ, 0 < n → (numN (carried l₀) 0 ^ 2) ^ n ≠ star (numN (carried l₀) 0 ^ 2) ^ n := by
      intro n hn
      rw [star_pow, ← pow_mul, ← pow_mul]
      exact inf (2 * n) (by omega)
    refine Dense.mono ?_ (the_turns_of_the_powers_are_dense _ inf2)
    rintro _ ⟨n, rfl⟩
    exact ⟨(List.replicate n [(l₀, true), (l₀, false)]).flatten, by simp only [hrun]⟩

/-- 5. Nothing is lost: row 550's end follows, since keeping the knock keeps sizes. -/
theorem the_circles_end_under_record_143_follows {L : Type*}
    (cross : L → GaussianInt →+ GaussianInt) (hk : ∀ l z, cross l (iG * z) = iG * cross l z)
    (σ : GaussianInt →+* GaussianInt) (hσ : ∃ z, σ z ≠ z) (carried : L → WayN 1 → ℤ)
    (hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
    (hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
      omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
      omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)) :
    DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) :=
  the_circles_end_with_the_knock_respected_and_walking_back_the_mirror cross
    (fun l z => by rw [hk, Zsqrtd.norm_mul]; simp [iG, Zsqrtd.norm_def]) σ hσ carried hread l₀ hJ3

/-- 6. The real-part link, which keeps the real part and drops the other (`b65e513`), does not respect the common
knock: it sends i to nought and one to a. -/
theorem the_real_part_link_does_not_respect_the_common_knock (a : GaussianInt) (ha : a ≠ 0) :
    ¬ ∀ z : GaussianInt, (((iG * z).re : GaussianInt) * a).norm = ((z.re : GaussianInt) * a).norm := by
  intro h
  have h1 := h 1
  simp only [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at h1
  have hi : (iG * 1).re = 0 := by simp [iG]
  rw [hi] at h1
  simp only [Zsqrtd.re_one, mul_zero, zero_mul, one_mul] at h1
  apply ha
  have hn : a.re * a.re + a.im * a.im = 0 := by rw [Zsqrtd.norm_def] at h1; linarith
  ext <;> simp <;> nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]

/-- The circle has infinitely many points, and a range of finitely many turns does not come near every point. -/
theorem the_circle_is_infinite : (Set.univ : Set Circle).Infinite := by
  have hinj : Set.InjOn Circle.exp (Set.Icc 0 Real.pi) := by
    intro x hx y hy e
    have h := congrArg (fun c : Circle => ((c : ℂ)).re) e
    simp only [Circle.coe_exp] at h
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h
    exact Real.injOn_cos hx hy h
  exact ((Set.Icc_infinite Real.pi_pos).image hinj).mono (Set.subset_univ _)

theorem not_dense_of_finite_range {X : Type*} (f : X → Circle) (h : (Set.range f).Finite) : ¬ DenseRange f := by
  intro hd
  have hcl : closure (Set.range f) = Set.range f := h.isClosed.closure_eq
  rw [hd.closure_range] at hcl
  exact the_circle_is_infinite (hcl ▸ h)

theorem turnOf_intCast_mul (r : ℤ) (hr : r ≠ 0) (z : GaussianInt) (hz : ((z : GaussianInt) : ℂ) ≠ 0) :
    turnOf ((r : GaussianInt) * z) = turnOf z := by
  have hr' : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hc : (((r : GaussianInt) * z : GaussianInt) : ℂ) = (r : ℂ) * (z : ℂ) := by rw [map_mul, map_intCast]
  have hrz : (((r : GaussianInt) * z : GaussianInt) : ℂ) ≠ 0 := by rw [hc]; exact mul_ne_zero hr' hz
  apply Circle.ext
  rw [APFSib.TurnFromCounting.turnOf_eq _ hrz, APFSib.TurnFromCounting.turnOf_eq _ hz, hc, map_mul, map_intCast]
  have hcz : (starRingEnd ℂ) (z : ℂ) ≠ 0 := (map_ne_zero _).mpr hz
  field_simp

theorem the_J3_example_number :
    numN (n := 1) (fun v => if v = (0, false, true) then 32 else if v = (0, true, true) then 64 else 0) 0 =
      ⟨-32, -96⟩ := by
  decide

theorem the_J3_example_meets_J3 :
    let w : WayN 1 → ℤ := fun v => if v = (0, false, true) then 32 else if v = (0, true, true) then 64 else 0
    omult oppN w (0, false, false) ≠ 0 ∧ omult oppN w (0, false, true) ≠ 0 ∧
      omult oppN w (0, false, false) ≠ omult oppN w (0, false, true) ∧
      omult oppN w (0, false, false) ≠ -omult oppN w (0, false, true) := by
  decide

/-- 7. **Control: without walking back that changes something, respect for the knock is not enough.** A link that
reverses the knock, z ↦ a · (mirror of z) with a the J3 example's number, keeps sizes and reads a at one, and J3
holds; with walking back the identity every run's number is a whole multiple of one or of a, so the turns take two
values. So the end needs the sense kept, or walking back that changes something: one of the two stays. -/
theorem without_walking_back_that_changes_something_respect_for_the_knock_is_not_enough :
    ¬ ∀ (L : Type) (cross : L → GaussianInt →+ GaussianInt)
      (_hsize : ∀ l z, (cross l (iG * z)).norm = (cross l z).norm)
      (σ : GaussianInt →+* GaussianInt) (carried : L → WayN 1 → ℤ)
      (_hread : ∀ l, cross l 1 = numN (carried l) 0) (l₀ : L)
      (_hJ3 : omult oppN (carried l₀) (0, false, false) ≠ 0 ∧ omult oppN (carried l₀) (0, false, true) ≠ 0 ∧
        omult oppN (carried l₀) (0, false, false) ≠ omult oppN (carried l₀) (0, false, true) ∧
        omult oppN (carried l₀) (0, false, false) ≠ -omult oppN (carried l₀) (0, false, true)),
      DenseRange (fun w : List (L × Bool) => turnOf (runNum cross σ w)) := by
  intro H
  let a : GaussianInt := ⟨-32, -96⟩
  let c : GaussianInt →+ GaussianInt := AddMonoidHom.mk' (fun z => a * star z) (fun x y => by
    simp only [star_add, mul_add])
  have hna : a.norm ≠ 0 := by decide
  have hd := H Unit (fun _ => c)
    (fun _ z => by
      simp only [c, AddMonoidHom.mk'_apply, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
      have : (iG : GaussianInt).norm = 1 := by decide
      rw [this, one_mul])
    (RingHom.id GaussianInt)
    (fun _ v => if v = (0, false, true) then 32 else if v = (0, true, true) then 64 else 0)
    (fun _ => by
      show a * star 1 = _
      rw [the_J3_example_number, star_one, mul_one]) () the_J3_example_meets_J3
  have ha : ((a : GaussianInt) : ℂ) ≠ 0 := by
    intro h; exact absurd (GaussianInt.toComplex_injective (h.trans (map_zero _).symm)) (by decide)
  have inv : ∀ w : List (Unit × Bool), ∃ r : ℤ, r ≠ 0 ∧
      (runNum (fun _ => c) (RingHom.id GaussianInt) w = (r : GaussianInt) ∨
        runNum (fun _ => c) (RingHom.id GaussianInt) w = (r : GaussianInt) * a) := by
    intro w
    induction w with
    | nil => exact ⟨1, one_ne_zero, Or.inl (by simp; rfl)⟩
    | cons h w ih =>
      obtain ⟨r, hr, e | e⟩ := ih
      · refine ⟨r, hr, Or.inr ?_⟩
        show hopMap (fun _ => c) (RingHom.id GaussianInt) h (runNum (fun _ => c) (RingHom.id GaussianInt) w) = _
        unfold hopMap
        split_ifs <;> simp only [RingHom.id_apply, c, AddMonoidHom.mk'_apply, e, star_intCast] <;> ring
      · refine ⟨r * a.norm, mul_ne_zero hr hna, Or.inl ?_⟩
        show hopMap (fun _ => c) (RingHom.id GaussianInt) h (runNum (fun _ => c) (RingHom.id GaussianInt) w) = _
        have hn : ((a.norm : ℤ) : GaussianInt) = a * star a := Zsqrtd.norm_eq_mul_conj a
        unfold hopMap
        split_ifs <;> simp only [RingHom.id_apply, c, AddMonoidHom.mk'_apply, e, star_mul, star_intCast,
          Int.cast_mul, hn] <;> ring
  apply not_dense_of_finite_range _ ((Set.toFinite ({1, turnOf a} : Set Circle)).subset ?_) hd
  rintro _ ⟨w, rfl⟩
  obtain ⟨r, hr, e | e⟩ := inv w
  · have : turnOf (r : GaussianInt) = 1 := by
      have := turnOf_intCast_mul r hr 1 (by simp)
      rw [mul_one] at this
      rw [this]
      apply Circle.ext
      rw [APFSib.TurnFromCounting.turnOf_eq _ (by simp)]
      simp
    simp [e, this]
  · simp only [e, turnOf_intCast_mul r hr a ha]; simp

end APFSib.TheKnockRespected
