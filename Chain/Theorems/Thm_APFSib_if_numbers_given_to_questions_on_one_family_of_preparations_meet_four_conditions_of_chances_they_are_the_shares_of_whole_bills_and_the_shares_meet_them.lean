/-
name: APFSib_if_numbers_given_to_questions_on_one_family_of_preparations_meet_four_conditions_of_chances_they_are_the_shares_of_whole_bills_and_the_shares_meet_them
title: If numbers given to questions on one family of preparations meet four conditions of chances they are the shares of whole bills, and the shares meet them
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the closing theorem whole on the rebuilt occupant, Closet eeb3f3892, 22 December 2026, on the author's word to him of 16:05, "Let's build closing theorem";
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a member of n held rings.
 1. the_shares_are_chances: on every state the shares of whole bills meet the four conditions of `Chances`.
 2. the_only_chances_are_the_shares: on one family of preparations, a number for each question meets them just when it is the question's share.
note: The four conditions are hypotheses. That an answer comes with a chance at all, and that chances meet them, is in no input and is not proved. So this is no
 derivation of a probability rule. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfNumbersGivenToQuestionsIfTheyAreToBeChances
import Theorems.Thm_APFSib_every_finite_measurement_whose_entries_have_rational_parts_is_asked_exactly_by_the_fragment
import Definitions.Def_APFSib_MatricesWithRationalEntriesAndThoseThatAreAnEventsSummedSquaresUpToAScale

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {n : ℕ}

theorem scaled_pos {A : Matrix (Fin n) (Fin n) ℂ} (h : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • A).PosSemidef := by
  rw [Complex.coe_smul]; exact h.smul hr

/-- One family's matrix, put on both sides of any other, leaves itself times what it reads there. -/
theorem one_familys_matrix (P : Prep n) (A : Matrix (Fin n) (Fin n) ℂ) : rho [P.1] * A * rho [P.1] = (rho [P.1] * A).trace • rho [P.1] := by
  have o : outerOf [P.1] = vecMulVec (famNum P.1) (star (famNum P.1)) := by simp [outerOf]
  rw [rho, o]
  generalize ((((vecMulVec (famNum P.1) (star (famNum P.1))).trace.re : ℝ) : ℂ)⁻¹) = c
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_smul, trace_vecMulVec, vecMulVec_smul,
    dotProduct_comm (famNum P.1), smul_smul, smul_smul, smul_smul]
  congr 1; simp only [smul_eq_mul]; ring

theorem one_familys_matrix_is_a_projection (P : Prep n) : rho [P.1] * rho [P.1] = rho [P.1] := by
  have h := one_familys_matrix P 1
  rwa [mul_one, show (rho [P.1]).trace = 1 from rho_trace (alone P), one_smul] at h

theorem both_sides (c : ℂ) (R Q A : Matrix (Fin n) (Fin n) ℂ) :
    (c • R - Q) * A * (c • R - Q) = (c * c) • (R * A * R) - c • (R * A * Q) - c • (Q * A * R) + Q * A * Q := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]; abel

theorem states_are_rational (F : List (List (Outs n))) : Rational (rho F) := by
  have iR : Complex.I ∈ ratParts := ⟨0, 1, by simp, by simp⟩
  have pr : ∀ (o : Outs n) i, phases o i ∈ ratParts := fun o i => by
    unfold phases; cases o (i, false) <;> cases o (i, true)
    all_goals simp only [ph]
    all_goals first
      | exact ratParts.one_mem
      | exact ratParts.neg_mem ratParts.one_mem
      | exact iR
      | exact ratParts.neg_mem iR
  have fam : ∀ (P : List (Outs n)) i, famNum P i ∈ ratParts := fun P i => by
    induction P with
    | nil => simp [famNum]
    | cons p P ih => rw [famNum_cons]; exact ratParts.add_mem (pr p i) ih
  have out : Rational (outerOf F) := by
    induction F with
    | nil => intro i j; simp [outerOf]
    | cons P F ih => rw [outerOf_cons]; exact Rational.add (fun i j => by rw [vecMulVec_apply]; exact ratParts.mul_mem (fam P i) (star_rat (fam P j))) ih
  have tr : (outerOf F).trace ∈ ratParts := Subring.sum_mem _ fun i _ => out i i
  obtain ⟨p, q, hp, -⟩ := tr
  rw [rho]
  refine out.times ?_
  rw [hp]; simpa using real_rat p⁻¹

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

theorem part_effect (M : Asked eps T) (o : Fin M.k) :
    backOf (part eps heps T hT M o).N (part eps heps T hT M o).L (part eps heps T hT M o).E = backOf M.N M.L (M.E o) := rfl

/-- **17. The shares are such chances.** So what is asked can be met. -/
theorem the_shares_are_chances (F : Kept n) : Chances eps heps T hT (fun q => share eps T q.N q.L q.E F.1) F :=
  ⟨fun q => share_nonneg eps heps T hT q.N q.L q.hN q.hL q.E F, fun M => M.all F, fun _ _ h => h F, fun _ h => h⟩

/-- **18. No other numbers are.** On one family of preparations, the chances of any such assignment are the shares of whole bills. -/
theorem there_are_no_other_chances (P : Prep n) (chance : Question eps T → ℝ) (h : Chances eps heps T hT chance (alone P)) (q : Question eps T) :
    chance q = share eps T q.N q.L q.E [P.1] := by
  classical
  let e : Question eps T → Matrix (Fin n) (Fin n) ℂ := fun q => backOf q.N q.L q.E
  -- the chance as a number of the effect
  let f : Matrix (Fin n) (Fin n) ℂ → ℝ := fun A => if x : ∃ q, e q = A then chance x.choose else 0
  have fe : ∀ q, f (e q) = chance q := fun q => by
    have x : ∃ q', e q' = e q := ⟨q, rfl⟩
    show (if x : ∃ q', e q' = e q then chance x.choose else 0) = _
    rw [dif_pos x]
    refine h.same _ _ fun G => ?_
    rw [(the_share_is_a_trace eps heps T hT _ _ x.choose.hN x.choose.hL _ G).1, (the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ G).1]
    exact congrArg (fun A => (rho G.1 * A).trace.re) x.choose_spec
  have f0 : ∀ A, 0 ≤ f A := fun A => by
    show 0 ≤ (if x : ∃ q', e q' = A then chance x.choose else 0)
    split_ifs
    · exact h.nonneg _
    · exact le_rfl
  have fsum : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ o, (Es o).PosSemidef) → (∀ o, Rational (Es o)) → ∑ o, Es o = 1 → ∑ o, f (Es o) = 1 := by
    intro k Es hp hr h1
    obtain ⟨L, E, hL, all, hE⟩ := every_rational_measurement_is_asked eps heps T hT k Es hp hr h1
    rw [← h.together ⟨k, 1, L, E, le_rfl, hL, all⟩]
    refine Finset.sum_congr rfl fun o _ => ?_
    exact (congrArg f (hE o).symm).trans (fe (part eps heps T hT ⟨k, 1, L, E, le_rfl, hL, all⟩ o))
  -- the numbers add
  have two : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (1 - A).PosSemidef → Rational A → f A + f (1 - A) = 1 := fun A hA hA' hr => by
    have := fsum 2 ![A, 1 - A] (fun o => by fin_cases o; exacts [hA, hA']) (fun o => by fin_cases o; exacts [hr, Rational.one.sub hr]) (by simp [Fin.sum_univ_two])
    simpa [Fin.sum_univ_two] using this
  have add : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → B.PosSemidef → (1 - (A + B)).PosSemidef → Rational A → Rational B → f (A + B) = f A + f B :=
    fun A B hA hB hAB rA rB => by
    have a := two (A + B) (hA.add hB) hAB (rA.add rB)
    have b := fsum 3 ![A, B, 1 - (A + B)] (fun o => by fin_cases o; exacts [hA, hB, hAB])
      (fun o => by fin_cases o; exacts [rA, rB, Rational.one.sub (rA.add rB)]) (by simp [Fin.sum_univ_three])
    have b' : f A + f B + f (1 - (A + B)) = 1 := by simpa [Fin.sum_univ_three] using b
    linarith
  have mono : ∀ A B : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (B - A).PosSemidef → (1 - B).PosSemidef → Rational A → Rational B → f A ≤ f B :=
    fun A B hA hBA hB rA rB => by
    have := add A (B - A) hA hBA (by rwa [add_sub_cancel]) rA (rB.sub rA)
    rw [add_sub_cancel] at this
    linarith [f0 (B - A)]
  have fz : f 0 = 0 := by
    have := two 0 PosSemidef.zero (by rw [sub_zero]; exact PosSemidef.one) (fun _ _ => ratParts.zero_mem)
    have b := add 0 1 PosSemidef.zero PosSemidef.one (by rw [zero_add, sub_self]; exact PosSemidef.zero) (fun _ _ => ratParts.zero_mem) Rational.one
    rw [zero_add] at b; linarith
  -- and scale
  have parts : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (b j : ℕ), 1 ≤ b → j ≤ b → A.PosSemidef → (1 - A).PosSemidef → Rational A →
      f ((((j : ℝ) / b : ℝ) : ℂ) • A) = j * f ((((1 : ℝ) / b : ℝ) : ℂ) • A) := by
    intro A b j hb hj hA hA' rA
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    have rat : ∀ j : ℕ, Rational ((((j : ℝ) / b : ℝ) : ℂ) • A) := fun j => rA.times (by simpa using real_rat ((j : ℚ) / b))
    induction j with
    | zero => simp [fz]
    | succ j ih =>
        have e1 : (((((j + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) • A) = (((j : ℝ) / b : ℝ) : ℂ) • A + (((1 : ℝ) / b : ℝ) : ℂ) • A := by
          rw [← add_smul, ← Complex.ofReal_add]; congr 2; push_cast; ring
        have le1 : ((j + 1 : ℕ) : ℝ) / b ≤ 1 := by rw [div_le_one b0]; exact_mod_cast hj
        have top : (1 - (((((j + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) • A)).PosSemidef := by
          have : (1 : Matrix (Fin n) (Fin n) ℂ) - ((((j + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) • A =
              (((1 - ((j + 1 : ℕ) : ℝ) / b : ℝ)) : ℂ) • 1 + ((((j + 1 : ℕ) : ℝ) / b : ℝ) : ℂ) • (1 - A) := by
            rw [Complex.ofReal_sub, sub_smul, smul_sub, Complex.ofReal_one, one_smul]; abel
          rw [this]
          exact (scaled_pos PosSemidef.one (by linarith)).add (scaled_pos hA' (by positivity))
        rw [e1] at top ⊢
        rw [add _ _ (scaled_pos hA (by positivity)) (scaled_pos hA (by positivity)) top (rat j) (by simpa using rat 1), ih (by omega)]
        push_cast; ring
  have whole : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (b : ℕ), 1 ≤ b → A.PosSemidef → (1 - A).PosSemidef → Rational A →
      f ((((1 : ℝ) / b : ℝ) : ℂ) • A) = f A / b := fun A b hb hA hA' rA => by
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have := parts A b b hb le_rfl hA hA' rA
    rw [div_self b0, Complex.ofReal_one, one_smul] at this
    rw [this]; field_simp
  have scale : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (r : ℚ), 0 ≤ r → r ≤ 1 → A.PosSemidef → (1 - A).PosSemidef → Rational A →
      f (((r : ℝ) : ℂ) • A) = r * f A := fun A r h0 h1 hA hA' rA => by
    have a : ((r.num.toNat : ℤ) : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 h0)
    rw [Int.cast_natCast] at a
    have ra : (r : ℝ) = (r.num.toNat : ℝ) / r.den := by rw [a]; exact_mod_cast (Rat.num_div_den r).symm
    have le : r.num.toNat ≤ r.den := by
      have b0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
      have : (r : ℝ) ≤ 1 := by exact_mod_cast h1
      rw [ra, div_le_one b0] at this; exact_mod_cast this
    rw [ra, parts A r.den _ r.pos le hA hA' rA, whole A r.den r.pos hA hA' rA]; ring
  -- the family's own question, and the question of everything else
  set ρ := rho [P.1] with hρ
  have ρpos : ρ.PosSemidef := rho_pos _
  have ρrat : Rational ρ := states_are_rational _
  have ρρ : ρ * ρ = ρ := one_familys_matrix_is_a_projection P
  have Qsq : (1 - ρ)ᴴ * (1 - ρ) = 1 - ρ := by
    rw [conjTranspose_sub, conjTranspose_one, ρpos.1, mul_sub, sub_mul, one_mul, mul_one, sub_mul, one_mul, ρρ]; abel
  have Qpos : (1 - ρ).PosSemidef := Qsq ▸ posSemidef_conjTranspose_mul_self _
  have find : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (1 - A).PosSemidef → Rational A → ∃ q, e q = A := fun A hA hA' hr => by
    obtain ⟨L, E, hL, all, hE⟩ := every_rational_measurement_is_asked eps heps T hT 2 ![A, 1 - A] (fun o => by fin_cases o; exacts [hA, hA'])
      (fun o => by fin_cases o; exacts [hr, Rational.one.sub hr]) (by simp [Fin.sum_univ_two])
    exact ⟨part eps heps T hT ⟨2, 1, L, E, le_rfl, hL, all⟩ (0 : Fin 2), hE 0⟩
  have fρ : f ρ = 1 := by
    obtain ⟨q, hq⟩ := find ρ ρpos Qpos ρrat
    rw [← hq, fe]
    refine h.certain q ?_
    rw [(the_share_is_a_trace eps heps T hT _ _ q.hN q.hL _ (alone P)).1, show backOf q.N q.L q.E = ρ from hq]
    show (ρ * ρ).trace.re = 1
    rw [ρρ, show ρ.trace = 1 from rho_trace (alone P), Complex.one_re]
  have fQ : f (1 - ρ) = 0 := by have := two ρ ρpos Qpos ρrat; linarith
  -- no question's number is more than its share
  have upper : ∀ q, f (e q) ≤ share eps T q.N q.L q.E [P.1] := by
    intro q
    have hA : (e q).PosSemidef := backOf_pos _ _ _
    have hA' : (1 - e q).PosSemidef := (the_bills_say eps heps T hT q.N q.L q.hN q.hL q.E).1.1 q.most
    have rA : Rational (e q) := effects_are_rational _ _ _
    have sh := (the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E (alone P)).1
    set A := e q with hAe
    set p := share eps T q.N q.L q.E [P.1] with hp
    have p0 : 0 ≤ p := share_nonneg eps heps T hT q.N q.L q.hN q.hL q.E (alone P)
    have p1 : p ≤ 1 := q.most (alone P)
    have trp : (ρ * A).trace = (p : ℂ) := by
      have im : (ρ * A).trace.im = 0 := by
        have : star (ρ * A).trace = (ρ * A).trace := by rw [← trace_conjTranspose, conjTranspose_mul, ρpos.1, hA.1, trace_mul_comm]
        have := congrArg Complex.im this
        rw [Complex.star_def, Complex.conj_im] at this; linarith
      exact Complex.ext (by rw [Complex.ofReal_re]; exact sh.symm) (by rw [im]; simp)
    obtain ⟨pq, hpq⟩ : ∃ pq : ℚ, p = pq := by
      obtain ⟨a, b, ha, -⟩ : (ρ * A).trace ∈ ratParts := Subring.sum_mem _ fun i _ => (ρrat.mul rA) i i
      exact ⟨a, by rw [← ha, trp, Complex.ofReal_re]⟩
    have pq0 : 0 ≤ pq := by rw [hpq] at p0; exact_mod_cast p0
    have pq1 : pq ≤ 1 := by rw [hpq] at p1; exact_mod_cast p1
    have mid : ρ * A * ρ = (p : ℂ) • ρ := by rw [hρ, one_familys_matrix, ← hρ, trp]
    have step : ∀ j : ℕ, 1 ≤ j → f A ≤ p + p / j := by
      intro j hj
      have j0 : (0 : ℝ) < j := by exact_mod_cast hj
      have jc : ((j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 j0.ne'
      have j1c : (((j : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      let r : ℚ := pq / j
      have rj : (r : ℝ) = p / j := by rw [hpq]; push_cast [r]; rfl
      have r0 : 0 ≤ r := div_nonneg pq0 (Nat.cast_nonneg j)
      have r1 : r ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hj)]; exact pq1.trans (by exact_mod_cast hj)
      let B : Matrix (Fin n) (Fin n) ℂ := ((r : ℝ) : ℂ) • ρ + (1 - ρ)
      -- `B` less the question's part is positive
      let K : Matrix (Fin n) (Fin n) ℂ := (((1 : ℝ) / j : ℝ) : ℂ) • ρ - (1 - ρ)
      have Kadj : Kᴴ = K := by
        simp only [K]; rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, ρpos.1, Complex.star_def, Complex.conj_ofReal]
      have gap : B - (((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) • A =
          ((((j : ℝ) / (j + 1)) : ℝ) : ℂ) • (Kᴴ * A * K) + (1 - ρ)ᴴ * (1 - A) * (1 - ρ) := by
        have exp1 : K * A * K = ((((1 : ℝ) / j) ^ 2 : ℝ) : ℂ) • (ρ * A * ρ) - (((1 : ℝ) / j : ℝ) : ℂ) • (ρ * A * (1 - ρ)) - (((1 : ℝ) / j : ℝ) : ℂ) • ((1 - ρ) * A * ρ) +
            (1 - ρ) * A * (1 - ρ) := by
          simp only [K]; rw [both_sides, sq, Complex.ofReal_mul]
        have full : A = ρ * A * ρ + ρ * A * (1 - ρ) + (1 - ρ) * A * ρ + (1 - ρ) * A * (1 - ρ) := by noncomm_ring
        have cQ : (1 - ρ)ᴴ = 1 - ρ := Qpos.1
        have sq1 : (1 - ρ) * (1 - A) * (1 - ρ) = (1 - ρ) - (1 - ρ) * A * (1 - ρ) := by
          have q2 : (1 - ρ) * (1 - ρ) = 1 - ρ := by have := Qsq; rwa [cQ] at this
          have q3 : (1 - ρ) * (1 - A) * (1 - ρ) = (1 - ρ) * (1 - ρ) - (1 - ρ) * A * (1 - ρ) := by noncomm_ring
          rw [q3, q2]
        rw [Kadj, exp1, cQ, sq1]
        conv_lhs => rw [full]
        simp only [B]
        rw [mid]
        generalize ρ * A * (1 - ρ) = X
        generalize (1 - ρ) * A * ρ = Y
        generalize (1 - ρ) * A * (1 - ρ) = Z
        rw [rj]
        have c1 : ((((j : ℝ) / (j + 1)) : ℝ) : ℂ) * ((((1 : ℝ) / j) ^ 2 : ℝ) : ℂ) * (p : ℂ) = ((p / j : ℝ) : ℂ) - (((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) * (p : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1; push_cast; field_simp; ring
        have c2 : ((((j : ℝ) / (j + 1)) : ℝ) : ℂ) * (((1 : ℝ) / j : ℝ) : ℂ) = (((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; push_cast; field_simp
        have c3 : ((((j : ℝ) / (j + 1)) : ℝ) : ℂ) = 1 - (((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; push_cast; field_simp; ring
        simp only [smul_add, smul_sub, smul_smul]
        rw [← mul_assoc, c1, c2, c3]
        module
      have gpos : (B - (((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) • A).PosSemidef := by
        rw [gap]
        exact (scaled_pos (hA.conjTranspose_mul_mul_same K) (by positivity)).add (hA'.conjTranspose_mul_mul_same _)
      have Btop : (1 - B).PosSemidef := by
        have : 1 - B = (((1 - r : ℚ) : ℝ) : ℂ) • ρ := by
          simp only [B]; push_cast; rw [sub_smul, one_smul]; abel
        rw [this]; exact scaled_pos ρpos (by exact_mod_cast sub_nonneg.2 r1)
      have Brat : Rational B := (ρrat.times (real_rat r)).add (Rational.one.sub ρrat)
      have fB : f B = p / j := by
        have := add (((r : ℝ) : ℂ) • ρ) (1 - ρ) (scaled_pos ρpos (by exact_mod_cast r0)) Qpos Btop (ρrat.times (real_rat r)) (Rational.one.sub ρrat)
        rw [show f B = _ from this, scale ρ r r0 r1 ρpos Qpos ρrat, fρ, fQ, rj]; ring
      have l := mono ((((1 : ℝ) / (j + 1 : ℕ) : ℝ) : ℂ) • A) B (scaled_pos hA (by positivity)) gpos Btop
        (rA.times (by simpa using real_rat ((1 : ℚ) / (j + 1 : ℕ)))) Brat
      rw [fB, whole A (j + 1) (by omega) hA hA' rA, div_le_div_iff₀ (by positivity) j0] at l
      push_cast at l
      have : f A ≤ p * (j + 1) / j := by rw [le_div_iff₀ j0]; linarith
      refine this.trans (le_of_eq ?_); field_simp
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨j, hj⟩ := exists_nat_gt (p / δ)
    have hj' : 1 ≤ j + 1 := by omega
    refine (step (j + 1) hj').trans (add_le_add_right ?_ p |>.trans (le_of_eq (add_comm _ _)) |>.trans (le_of_eq (add_comm _ _)))
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hj
    push_cast; nlinarith
  -- and the same of the rest, so it is its share
  obtain ⟨q', hq'⟩ := find (1 - e q) ((the_bills_say eps heps T hT q.N q.L q.hN q.hL q.E).1.1 q.most) (by rw [sub_sub_cancel]; exact backOf_pos _ _ _)
    (Rational.one.sub (effects_are_rational _ _ _))
  have a := upper q
  have b := upper q'
  have s := two (e q) (backOf_pos _ _ _) ((the_bills_say eps heps T hT q.N q.L q.hN q.hL q.E).1.1 q.most) (effects_are_rational _ _ _)
  have sh' : share eps T q'.N q'.L q'.E [P.1] = 1 - share eps T q.N q.L q.E [P.1] := by
    have u := (the_share_is_a_trace eps heps T hT q'.N q'.L q'.hN q'.hL q'.E (alone P)).1
    have w := (the_share_is_a_trace eps heps T hT q.N q.L q.hN q.hL q.E (alone P)).1
    have t : (rho [P.1] * (1 - e q)).trace.re = 1 - (rho [P.1] * e q).trace.re := by
      rw [mul_sub, mul_one, trace_sub, Complex.sub_re, show (rho [P.1]).trace = 1 from rho_trace (alone P), Complex.one_re]
    calc _ = _ := u
      _ = (rho [P.1] * (1 - e q)).trace.re := by rw [← hq']; rfl
      _ = _ := by rw [t]; exact congrArg (1 - ·) w.symm
  rw [hq', sh'] at b
  rw [← fe q]
  linarith

/-- **19. Item (iv), as far as it goes.** On one family of preparations, numbers given to the questions meet what is asked of
chances exactly when they are the shares of whole bills. -/
theorem the_only_chances_are_the_shares (P : Prep n) (chance : Question eps T → ℝ) :
    Chances eps heps T hT chance (alone P) ↔ ∀ q, chance q = share eps T q.N q.L q.E [P.1] := by
  refine ⟨there_are_no_other_chances eps heps T hT P chance, fun h => ?_⟩
  rw [show chance = fun q => share eps T q.N q.L q.E (alone P).1 from funext h]
  exact the_shares_are_chances eps heps T hT (alone P)

end APFSib.ClosingOnTheOccupant
