/-
name: APFSib_on_any_state_numbers_that_sum_to_one_over_questions_asked_together_and_are_equal_where_the_shares_are_equal_are_the_shares_of_whole_bills
title: On any state, numbers that sum to one over questions asked together and are equal where the shares are equal are the shares of whole bills
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, equal shares and equal chances, Closet b9420d2c0 and a0afe6743, 22 December 2026, on the author's words to him of 16:35, "So one sentence left to born?",
 and 16:45, "There is a proof for this - check math lit."; research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings.
 1. every_share_is_a_fraction: every share on every state is a fraction, from nought to one.
 2. equal_shares_equal_chances: on any state, numbers given to the questions sum to one over questions asked together, and are equal wherever the shares are, just when
    they are the shares.
note: What is left of a question is cut into equal pieces, exactly. The conditions on chances are hypotheses. No input gives them (Auditor 292), and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

/-- Every share on every state is a fraction, from nought to one. -/
theorem every_share_is_a_fraction (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (q : Question eps T) (F : Kept n) :
    ∃ a b : ℕ, 1 ≤ b ∧ a ≤ b ∧ share eps T q.N q.L q.E F.1 = (a : ℝ) / b := by
  obtain ⟨x, _, hx, -⟩ : (rho F.1 * backOf q.N q.L q.E).trace ∈ ratParts :=
    Subring.sum_mem _ fun i _ => ((states_are_rational F.1).mul (effects_are_rational q.N q.L q.E)) i i
  have e : share eps T q.N q.L q.E F.1 = x := by rw [(the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E F).1, hx]
  have x0 : 0 ≤ x := by have := share_nonneg eps heps T hT q.N q.L q.hN q.hL q.E F; rw [e] at this; exact_mod_cast this
  have x1 : x ≤ 1 := by have := q.most F; rw [e] at this; exact_mod_cast this
  have a0 : ((x.num.toNat : ℤ) : ℝ) = x.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 x0)
  rw [Int.cast_natCast] at a0
  have b0 : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have r : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by rw [a0]; exact_mod_cast (Rat.num_div_den x).symm
  refine ⟨x.num.toNat, x.den, x.pos, ?_, by rw [e, r]⟩
  have : (x : ℝ) ≤ 1 := by exact_mod_cast x1
  rw [r, div_le_one b0] at this; exact_mod_cast this

/-- **22. Equal shares, equal chances.** On any state, numbers given to the questions sum to one over questions asked together, and
are equal wherever the shares are equal, exactly when they are the shares of whole bills. -/
theorem equal_shares_equal_chances (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) (F : Kept n)
    (chance : Question eps T → ℝ) :
    ((∀ M : Asked eps T, ∑ o, chance (part eps heps T hT M o) = 1) ∧
      ∀ q q' : Question eps T, share eps T q.N q.L q.E F.1 = share eps T q'.N q'.L q'.E F.1 → chance q = chance q') ↔
      ∀ q, chance q = share eps T q.N q.L q.E F.1 := by
  constructor
  swap
  · intro h
    exact ⟨fun M => (Finset.sum_congr rfl fun o _ => h _).trans (M.all F), fun q q' e => by rw [h, h, e]⟩
  rintro ⟨together, tie⟩
  have sh : ∀ q : Question eps T, share eps T q.N q.L q.E F.1 = (rho F.1 * backOf q.N q.L q.E).trace.re := fun q =>
    (the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E F).1
  -- a question whose rest is cut into `c` equal pieces, each with the share `s`, when a question of share `s` has the number `s`
  have cut : ∀ (q : Question eps T) (c : ℕ) (s : ℝ), 1 ≤ c → 1 - share eps T q.N q.L q.E F.1 = c * s →
      ∃ q' : Question eps T, share eps T q'.N q'.L q'.E F.1 = s ∧ chance q + c * chance q' = 1 := by
    intro q c s hc hs
    have c0 : (0 : ℝ) < c := by exact_mod_cast hc
    let A := backOf q.N q.L q.E
    have Apos : A.PosSemidef := backOf_pos _ _ _
    have Rpos : (1 - A).PosSemidef := (the_bills_say eps heps T hT q.N q.L q.hN q.hL q.E).1.1 q.most
    have Arat : Rational A := effects_are_rational _ _ _
    let R : Matrix (Fin n) (Fin n) ℂ := ((c⁻¹ : ℝ) : ℂ) • (1 - A)
    have Rat : Rational R := (Rational.one.sub Arat).times (by simpa using real_rat ((c : ℚ)⁻¹))
    have cR : (c : ℂ) • R = 1 - A := by
      simp only [R]; rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ c0.ne', Complex.ofReal_one, one_smul]
    obtain ⟨L, E, hL, all, hE⟩ := every_rational_measurement_is_asked eps heps T hT (c + 1) (Fin.cons A fun _ => R)
      (fun o => by refine Fin.cases ?_ (fun _ => ?_) o; exacts [Apos, scaled_pos Rpos (by positivity)])
      (fun o => by refine Fin.cases ?_ (fun _ => ?_) o; exacts [Arat, Rat])
      (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [← Nat.cast_smul_eq_nsmul ℂ, cR]; abel)
    let M : Asked eps T := ⟨c + 1, 1, L, E, le_rfl, hL, all⟩
    have piece : ∀ i : Fin c, share eps T (part eps heps T hT M (Fin.succ i)).N (part eps heps T hT M (Fin.succ i)).L (part eps heps T hT M (Fin.succ i)).E F.1 = s := fun i => by
      rw [sh, show backOf (part eps heps T hT M (Fin.succ i)).N (part eps heps T hT M (Fin.succ i)).L (part eps heps T hT M (Fin.succ i)).E = R from hE (Fin.succ i)]
      simp only [R]
      rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, mul_sub, mul_one, trace_sub, Complex.sub_re, rho_trace F, Complex.one_re, ← sh q, hs]
      field_simp
    have first : chance (part eps heps T hT M 0) = chance q := tie _ _ (by
      rw [sh, sh, show backOf (part eps heps T hT M 0).N (part eps heps T hT M 0).L (part eps heps T hT M 0).E = A from hE 0])
    refine ⟨part eps heps T hT M (Fin.succ ⟨0, hc⟩), piece _, ?_⟩
    have t := together M
    rw [show (∑ o, chance (part eps heps T hT M o)) = ∑ o : Fin (c + 1), chance (part eps heps T hT M o) from rfl, Fin.sum_univ_succ, first,
      Finset.sum_congr rfl fun i _ => tie _ (part eps heps T hT M (Fin.succ ⟨0, hc⟩)) ((piece i).trans (piece _).symm)] at t
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  -- the empty question, and a question of share `1 / b`
  let none : Question eps T := ⟨1, 1, [], le_rfl, le_rfl, fun G => by simp [share]⟩
  have none0 : share eps T none.N none.L none.E F.1 = 0 := by simp [none, share]
  -- twice over, the empty question's number is seen to be nought
  have zero : chance none = 0 := by
    obtain ⟨q1, h1, e1⟩ := cut none 1 1 le_rfl (by rw [none0]; norm_num)
    obtain ⟨q2, h2, e2⟩ := cut q1 1 0 le_rfl (by rw [h1]; norm_num)
    have z := tie q2 none (by rw [h2, none0])
    -- the rest of nothing, in two halves, and one of the halves with its own rest in one
    obtain ⟨q3, h3, e3⟩ := cut none 2 (1 / 2) (by norm_num) (by rw [none0]; norm_num)
    obtain ⟨q4, h4, e4⟩ := cut q3 1 (1 / 2) le_rfl (by rw [h3]; norm_num)
    have w := tie q4 q3 (by rw [h4, h3])
    rw [w] at e4; push_cast at e3 e4; linarith
  have unit : ∀ b : ℕ, 1 ≤ b → ∀ q : Question eps T, share eps T q.N q.L q.E F.1 = 1 / b → chance q = 1 / b := fun b hb q hq => by
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    obtain ⟨q', h', e'⟩ := cut none b (1 / b) hb (by rw [none0]; field_simp; ring)
    rw [zero, zero_add, tie q' q (h'.trans hq.symm)] at e'
    field_simp; linarith
  intro q
  obtain ⟨a, b, hb, hab, e⟩ := every_share_is_a_fraction eps heps T hT q F
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rcases hab.eq_or_lt with h | h
  · -- a question that returns everything
    have one : share eps T q.N q.L q.E F.1 = 1 := by rw [e, h, div_self b0]
    rw [one]; simpa using unit 1 le_rfl q (by rw [one]; simp)
  · obtain ⟨q', h', e'⟩ := cut q (b - a) (1 / b) (by omega) (by rw [e, Nat.cast_sub hab]; field_simp)
    rw [unit b hb q' h', Nat.cast_sub hab] at e'
    rw [e]; field_simp at e' ⊢; linarith

end APFSib.ClosingOnTheOccupant
