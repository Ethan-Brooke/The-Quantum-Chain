/-
name: APFSib_from_an_answer_to_which_no_run_leads_has_nought_with_the_other_conditions_an_answer_of_share_nought_has_nought
title: From "an answer to which no run leads has nought", with the other conditions, an answer of share nought has nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. with_no_run_to_the_unpaid: beside one more member there is a trial in which no run leads to the answers left with nothing, and which agrees with the first in all later shares.
 2. what_pays_nothing_does_not_come: so with `noRun` in place of `nought`, an answer of share nought still has nought.
 3. the_chance_is_the_share_of_runs, likelier_is_the_greater_share_of_runs, one_answer_and_its_share_from_the_runs: the three results of the packet before follow again.
note: It rests on `whole`: that a branch of runs that cancel and a branch of no runs are alike in what is asked here. Auditor 293 shows that over fresh launches they
 cost different amounts, and asks whether that cost is a record of the trial. That is open. The conditions are hypotheses. Their readings are not ruled, and no probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_WhatIsAskedOfChancesAndOfLikelierWithNoRunInPlaceOfNought
import Theorems.Thm_APFSib_no_rule_that_respects_later_shares_and_names_settles_which_answer_comes_and_an_order_of_likelier_that_meets_the_conditions_is_the_order_of_the_shares
import Definitions.Def_APFSib_WhatIsAskedOfAtLeastAsLikelyOnGroupsOfAnswers

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

/-- A matrix of each, on what is held side by side. -/
theorem both_on {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (x : Fin m → ℂ) (y : Fin n → ℂ) (w : Fin (m * n) → ℂ)
    (h : ∀ i a, w (ringAt (i, a)) = x i * y a) (i : Fin m) (a : Fin n) : (both A B *ᵥ w) (ringAt (i, a)) = (A *ᵥ x) i * (B *ᵥ y) a := by
  rw [mulVec, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
  simp only [both_eq, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply, h]
  rw [mulVec, dotProduct, mulVec, dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

theorem both_rational {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ} (hA : Rational A) (hB : Rational B) : Rational (both A B) := fun r s => by
  rw [both_eq, submatrix_apply, kroneckerMap_apply]; exact ratParts.mul_mem (hA _ _) (hB _ _)

include heps hT in
/-- **36. The same trial with no run to the answers that pay nothing.** Say that on some preparation each answer of an asking is left with
nothing, or with one and the same thing. Then, beside one more member, there is an asking that nothing later tells from it, and in it no
run at all leads to the answers that were left with nothing. It draws no lots: it is a turn, a reading of which ring, and a turn. -/
theorem with_no_run_to_the_unpaid {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (live : Finset (Fin k)) (u : Fin g → ℂ)
    (h : ∀ z, does M.L (M.S z) *ᵥ famNum P.1 = if z ∈ live then u else 0) :
    ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ N : Full eps (T (g * m)) k, (∀ z, z ∉ live → N.S z = []) ∧
      NothingLaterTells eps (T (g * m)) (M.alongside eps heps T hT m) N (besideIt P (ones m hm)) (besideIt P (ones m hm)) := by
  classical
  let v := famNum P.1
  have v0 : star v ⬝ᵥ v ≠ 0 := fun z => P.2 (dotProduct_star_self_eq_zero.1 z)
  -- the lengths
  have total : (live.card : ℂ) * (star u ⬝ᵥ u) = star v ⬝ᵥ v := by
    have r := (all_iff eps heps (T g) (hT g) M.L M.hL M.S).1 M.all
    have e : ∀ z, star (does M.L (M.S z) *ᵥ v) ⬝ᵥ (does M.L (M.S z) *ᵥ v) = star v ⬝ᵥ (((does M.L (M.S z))ᴴ * does M.L (M.S z)) *ᵥ v) := fun z => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have a : ∑ z, star (does M.L (M.S z) *ᵥ v) ⬝ᵥ (does M.L (M.S z) *ᵥ v) = star v ⬝ᵥ v := by
      simp only [e]; rw [← dotProduct_sum, ← sum_mulVec, r, one_mulVec]
    rw [← a, Finset.sum_congr rfl fun z _ => show star (does M.L (M.S z) *ᵥ v) ⬝ᵥ (does M.L (M.S z) *ᵥ v) = if z ∈ live then star u ⬝ᵥ u else 0 by
      rw [h]; split_ifs <;> simp, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨z₀, hz₀⟩ : live.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => v0 (by rw [← total, e]; simp)
  let d : ℕ := live.card
  have d1 : 1 ≤ d := Finset.card_pos.2 ⟨z₀, hz₀⟩
  let m : ℕ := d ^ 2
  have hm : 1 ≤ m := Nat.one_le_pow _ _ d1
  have dm : d ≤ m := Nat.le_self_pow (by norm_num) _
  -- a ring for each answer that pays, and the other rings put with one of them
  let e := live.equivFin
  let σ : live → Fin m := fun z => ⟨e z, (e z).2.trans_le dm⟩
  let β : Fin m → Fin k := fun b => if hb : (b : ℕ) < d then (e.symm ⟨b, hb⟩ : Fin k) else z₀
  have βlive : ∀ b, β b ∈ live := fun b => by simp only [β]; split_ifs; exacts [(e.symm _).2, hz₀]
  let Q : Fin k → Matrix (Fin m) (Fin m) ℂ := fun z => diagonal fun b => if β b = z then 1 else 0
  let f : Fin m → ℂ := fun b => if (b : ℕ) < d then (d : ℂ) else 0
  have Qf : ∀ z : live, Q z *ᵥ f = fun b => if b = σ z then (d : ℂ) else 0 := fun z => by
    funext b
    rw [mulVec_diagonal]
    by_cases hb : (b : ℕ) < d
    · have fb : f b = d := if_pos hb
      have : β b = z ↔ b = σ z := by
        rw [show β b = ((e.symm ⟨b, hb⟩ : live) : Fin k) from dif_pos hb, Subtype.coe_inj, Equiv.symm_apply_eq]
        rw [Fin.ext_iff, Fin.ext_iff]
      by_cases q : b = σ z
      · rw [if_pos (this.2 q), if_pos q, one_mul, fb]
      · rw [if_neg fun r => q (this.1 r), if_neg q, zero_mul]
    · rw [show f b = 0 from if_neg hb, mul_zero, if_neg fun q => hb (by rw [q]; exact (e z).2)]
  have split : ∀ {l : ℕ} (x : Fin g → ℂ) (y : Fin l → ℂ) (w : Fin (g * l) → ℂ), (∀ i a, w (ringAt (i, a)) = x i * y a) →
      star w ⬝ᵥ w = (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := fun x y w hw => by
    rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
    simp only [Pi.star_apply, hw]
    rw [dotProduct, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.star_apply, star_mul']; ring
  let v' := famNum (besideIt P (ones m hm)).1
  have hv' : ∀ i a, v' (ringAt (i, a)) = v i * (fun _ => (1 : ℂ)) a := fun i a => by
    show famNum (pairs P.1 (ones m hm).1) _ = _
    rw [pairs_num, ones_num]
  let w : Fin (g * m) → ℂ := fun r => u (ringAt.symm r).1 * f (ringAt.symm r).2
  have hw : ∀ i a, w (ringAt (i, a)) = u i * f a := fun i a => by simp only [w, Equiv.symm_apply_apply]
  have ff : star f ⬝ᵥ f = (d : ℂ) * (d : ℂ) ^ 2 := by
    have : ∀ b, star f b * f b = if (b : ℕ) < d then (d : ℂ) ^ 2 else 0 := fun b => by
      rw [Pi.star_apply]; simp only [f]; split_ifs
      · rw [Complex.star_def, Complex.conj_natCast]; ring
      · simp
    rw [dotProduct]; simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, Fin.card_filter_val_lt, min_eq_right dm, nsmul_eq_mul]
  have ones1 : star (fun _ : Fin m => (1 : ℂ)) ⬝ᵥ (fun _ => (1 : ℂ)) = (d : ℂ) ^ 2 := by simp [dotProduct, m]
  have long : star v' ⬝ᵥ v' = star w ⬝ᵥ w := by
    rw [split v _ v' hv', split u f w hw, ones1, ff, ← total]; ring
  -- everything is written in fractions
  have nat_rat : ∀ N : ℕ, (N : ℂ) ∈ ratParts := fun N => natCast_mem ratParts N
  have int_rat : ∀ x : GaussianInt, x.toComplex ∈ ratParts := fun x => ⟨(x.re : ℚ), (x.im : ℚ), by simp, by simp⟩
  have fam_rat : ∀ {l : ℕ} (Z : List (Outs l)) i, famNum Z i ∈ ratParts := fun Z i => by
    obtain ⟨x, hx⟩ := a_familys_number_is_whole Z i; rw [hx]; exact int_rat x
  have ur : ∀ i, u i ∈ ratParts := fun i => by
    have : u = does M.L (M.S z₀) *ᵥ v := by rw [h, if_pos hz₀]
    rw [this, does, smul_mulVec, ← endsAfter_num, Pi.smul_apply, smul_eq_mul]
    refine ratParts.mul_mem ⟨(M.L : ℚ)⁻¹, 0, ?_, ?_⟩ (fam_rat _ _)
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]; push_cast; rfl
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]; simp
  have fr : ∀ b, f b ∈ ratParts := fun b => by simp only [f]; split_ifs; exacts [nat_rat _, ratParts.zero_mem]
  obtain ⟨Un, hU, hUv, -, Ur⟩ := carried_across v' w 0 long (by simp) (fun r => fam_rat _ r) fun r => ratParts.mul_mem (ur _) (fr _)
  have turn : ∀ z : Fin k, ∃ W : Matrix (Fin m) (Fin m) ℂ, Wᴴ * W = 1 ∧ Rational W ∧ (z ∈ live → W *ᵥ (Q z *ᵥ f) = fun _ => 1) := fun z => by
    by_cases hz : z ∈ live
    · obtain ⟨W, a, b, -, c⟩ := carried_across (fun b => if b = σ ⟨z, hz⟩ then (d : ℂ) else 0) (fun _ : Fin m => (1 : ℂ)) 0 (by
        rw [ones1, dotProduct, Finset.sum_eq_single (σ ⟨z, hz⟩) (fun b _ q => by rw [if_neg q, mul_zero]) (by simp)]
        rw [Pi.star_apply, if_pos rfl, Complex.star_def, Complex.conj_natCast]; ring) (by simp)
        (fun b => by split_ifs; exacts [nat_rat _, ratParts.zero_mem]) fun _ => ratParts.one_mem
      exact ⟨W, a, c, fun _ => by rw [Qf ⟨z, hz⟩]; exact b⟩
    · exact ⟨1, by simp, Rational.one, fun q => absurd q hz⟩
  choose W hW Wr hWf using turn
  have Qr : ∀ z, Rational (Q z) := fun z a b => by
    simp only [Q, diagonal_apply]; split_ifs; exacts [ratParts.one_mem, ratParts.zero_mem, ratParts.zero_mem]
  let K : Fin k → Matrix (Fin (g * m)) (Fin (g * m)) ℂ := fun z => both 1 (W z * Q z) * Un
  have K0 : ∀ z, z ∉ live → K z = 0 := fun z hz => by
    have : Q z = 0 := by
      ext a b; simp only [Q, diagonal_apply, Matrix.zero_apply]
      split_ifs with q r
      · exact absurd (r ▸ βlive a) hz
      · rfl
      · rfl
    simp only [K]; rw [this, mul_zero, both, map_zero, mul_zero, zero_mul]
  have keep : ∑ z, (K z)ᴴ * K z = 1 := by
    have one : ∀ z, (K z)ᴴ * K z = Unᴴ * both 1 (Q z) * Un := fun z => by
      simp only [K]
      rw [conjTranspose_mul, both_adj, Matrix.mul_assoc, ← Matrix.mul_assoc (both _ _) (both _ _) Un, both_mul, conjTranspose_mul, conjTranspose_one, mul_one,
        Matrix.mul_assoc (Q z)ᴴ, ← Matrix.mul_assoc (W z)ᴴ, hW, one_mul, ← Matrix.mul_assoc]
      congr 3
      simp only [Q]
      rw [diagonal_conjTranspose, diagonal_mul_diagonal]; congr 1; funext b
      simp only [Pi.star_apply]; split_ifs <;> simp
    have all : ∑ z, Q z = 1 := by
      ext a b
      rw [Matrix.sum_apply]; simp only [Q, diagonal_apply, one_apply]
      by_cases q : a = b
      · simp [q]
      · simp [q]
    simp only [one]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have : ∑ z, both (m := g) 1 (Q z) = 1 := by
      simp only [both, map_one, one_mul]; rw [← map_sum, all, map_one]
    rw [this, mul_one, hU]
  obtain ⟨L, hL, S, hS⟩ := branches_that_do K fun z => (both_rational Rational.one ((Wr z).mul (Qr z))).mul Ur
  have does' : ∀ z, does L (if z ∈ live then S z else []) = K z := fun z => by
    by_cases hz : z ∈ live
    · rw [if_pos hz, hS]
    · rw [if_neg hz, K0 z hz, does]; simp [runNum]
  refine ⟨m, hm, ⟨L, fun z => if z ∈ live then S z else [], hL, (all_iff eps heps (T _) (hT _) L hL _).2 (by simp only [does']; exact keep)⟩,
    fun z hz => if_neg hz, nothing_later_tells eps heps (T _) (hT _) _ _ _ fun z => ?_⟩
  show does (M.L * 1) (branchOfBoth (M.S z) [[]]) *ᵥ v' = does L (if z ∈ live then S z else []) *ᵥ v'
  rw [does_alongside eps T, does']
  by_cases hz : z ∈ live
  · have : K z *ᵥ v' = both 1 (W z * Q z) *ᵥ w := by simp only [K]; rw [← mulVec_mulVec, hUv]
    rw [this]; funext r
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
    rw [both_on _ _ v _ v' hv', both_on _ _ u f w hw, h, if_pos hz, ← mulVec_mulVec, hWf z hz, one_mulVec, one_mulVec]
  · rw [K0 z hz, zero_mulVec]; funext r
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
    rw [both_on _ _ v _ v' hv', h, if_neg hz]; simp

/-- What the two askings together leave, in the evened-out trial. -/
theorem left_when_evened {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (R : Later eps (T g) k j) (live : Fin k → Finset (Fin j)) (u : Fin g → ℂ)
    (h : ∀ o x, does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) = if x ∈ live o then u else 0) (z : Fin (k * j)) :
    does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S z) *ᵥ famNum P.1 =
      if z ∈ Finset.univ.filter (fun z => (finProdFinEquiv.symm z).2 ∈ live (finProdFinEquiv.symm z).1) then u else 0 := by
  show does (R.L * M.L) (through (R.S _ _) (M.S _) [[]]) *ᵥ famNum P.1 = _
  rw [does_through, ← mulVec_mulVec, h]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- An answer with no share has under it, when the trial is evened out, only answers that are left with nothing. -/
theorem none_live {c : ℕ} (hc : 1 ≤ c) {s : ℝ} {F : Finset (Fin j)} (e : s = (F.card : ℝ) / c) (z : s = 0) : F = ∅ := by
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  rw [z, eq_comm, div_eq_zero_iff, or_iff_left c0] at e
  exact Finset.card_eq_zero.1 (by exact_mod_cast e)

/-- **37. An answer that pays nothing does not come.** -/
theorem what_pays_nothing_does_not_come (chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) (h : ChancesOfRuns eps heps T hT chance)
    (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) (z : M.of eps (T g) P o = 0) : chance k g P M o = 0 := by
  obtain ⟨m, hm, j, R, live, c, u, c1, sh, even⟩ := evened_out eps heps T hT P M
  obtain ⟨m', hm', N, empty, tells⟩ := with_no_run_to_the_unpaid eps heps T hT _ _ _ u (left_when_evened eps heps T hT (besideIt P (ones m hm)) (M.alongside eps heps T hT m) R live u even)
  rw [← h.beside k g m P (ones m hm) M, h.stays _ _ _ _ _ R]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← h.beside _ _ m' _ (ones m' hm'), h.whole _ _ _ _ _ _ tells]
  refine h.noRun _ _ _ _ _ (empty _ fun q => ?_)
  have := (Finset.mem_filter.1 q).2
  rw [Equiv.symm_apply_apply, none_live c1 (sh o) z] at this
  exact Finset.notMem_empty _ this

/-- **38. So the chance is the share, with nothing asked of nought.** And the shares meet all that is asked. -/
theorem the_chance_is_the_share_of_runs (chance : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) :
    ChancesOfRuns eps heps T hT chance ↔ ∀ k g P (M : Full eps (T g) k) o, chance k g P M o = M.of eps (T g) P o := by
  constructor
  · intro h k g P M o
    exact the_chance_of_a_record_is_its_share eps heps T hT chance
      ⟨h.whole, h.stays, h.beside, h.names, fun k g P M o => what_pays_nothing_does_not_come eps heps T hT chance h k g P M o, h.one⟩ k g P M o
  · intro h
    have e : chance = fun _ g P M => M.of eps (T g) P := by funext k g P M o; exact h k g P M o
    have w := the_shares_are_chances_of_records eps heps T hT
    rw [e]
    refine ⟨w.whole, w.stays, w.beside, w.names, fun k g P M o q => ?_, w.one⟩
    rw [of_vec eps heps (T g) (hT g), q]; simp [does, runNum]

/-- **39. "Likelier" is the order of the shares, with nothing asked of nought.** And that order meets all that is asked. -/
theorem likelier_is_the_greater_share_of_runs (R : ∀ k g : ℕ, Prep g → Full eps (T g) k → Finset (Fin k) → Finset (Fin k) → Prop)
    (h : LikelierOfRuns eps heps T hT R) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (A B : Finset (Fin k)) :
    R k g P M A B ↔ ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o := by
  refine likelier_is_the_greater_share_of_records eps heps T hT R ⟨h.whole, h.stays, h.beside, h.names, ?_, h.total, h.trans, h.common, h.sure⟩ k g P M A B
  intro k g P M o z
  obtain ⟨m, hm, j, L, live, c, u, c1, sh, even⟩ := evened_out eps heps T hT P M
  obtain ⟨m', hm', N, empty, tells⟩ := with_no_run_to_the_unpaid eps heps T hT _ _ _ u (left_when_evened eps heps T hT (besideIt P (ones m hm)) (M.alongside eps heps T hT m) L live u even)
  rw [← h.beside k g m P (ones m hm) M, h.stays _ _ _ _ _ L, h.stays _ _ _ _ _ L, ← h.beside _ _ m' _ (ones m' hm'), h.whole _ _ _ _ _ _ tells]
  have none : under (j := j) (∅ : Finset (Fin k)) = ∅ := by simp [under]
  rw [none]
  have each : ∀ y ∈ under (j := j) ({o} : Finset (Fin k)), N.S y = [] := fun y hy => empty y fun q => by
    have a := (Finset.mem_filter.1 q).2
    rw [Finset.mem_singleton.1 (Finset.mem_filter.1 hy).2, none_live c1 (sh o) z] at a
    exact Finset.notMem_empty _ a
  have refl : ∀ A, R (k * j) (g * m * m') _ N A A := fun A => (h.total _ _ (besideIt (besideIt P (ones m hm)) (ones m' hm')) N A A).elim id id
  generalize under (j := j) ({o} : Finset (Fin k)) = Y at each ⊢
  induction Y using Finset.induction_on with
  | empty => exact ⟨refl _, refl _⟩
  | insert y Y hy ih =>
      have i := ih fun x hx => each x (Finset.mem_insert_of_mem hx)
      have n := h.noRun _ _ (besideIt (besideIt P (ones m hm)) (ones m' hm')) N y (each y (Finset.mem_insert_self _ _))
      have a := h.common _ _ (besideIt (besideIt P (ones m hm)) (ones m' hm')) N {y} ∅ Y (Finset.disjoint_singleton_left.2 hy) (Finset.disjoint_empty_left _)
      have b := h.common _ _ (besideIt (besideIt P (ones m hm)) (ones m' hm')) N ∅ {y} Y (Finset.disjoint_empty_left _) (Finset.disjoint_singleton_left.2 hy)
      rw [Finset.empty_union, ← Finset.insert_eq] at a b
      exact ⟨h.trans _ _ _ _ _ _ _ i.1 (b.2 n.1), h.trans _ _ _ _ _ _ _ (a.2 n.2) i.2⟩

theorem the_order_of_the_shares_is_an_order_of_runs : LikelierOfRuns eps heps T hT fun _ g P M A B => ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o := by
  have w := the_order_of_the_shares_is_such_an_order eps heps T hT
  refine ⟨w.whole, w.stays, w.beside, w.names, fun k g P M o q => w.nought k g P M o ?_, w.total, w.trans, w.common, w.sure⟩
  rw [of_vec eps heps (T g) (hT g), q]; simp [does, runNum]

/-- **40. All of it together, with nothing asked of nought.** (i) No fact settles beforehand which answer comes. (ii) "Likelier" can only
be the order of the shares. (iii) If answers have chances, the chance of an answer is the trace rule. -/
theorem one_answer_and_its_share_from_the_runs :
    (¬∃ comes : ∀ g : ℕ, Prep g → Full eps (T g) 2 → Fin 2 → Prop,
      (∀ g P P' (M M' : Full eps (T g) 2), NothingLaterTells eps (T g) M M' P P' → comes g P M = comes g P' M') ∧
      (∀ g P (M : Full eps (T g) 2) (s : Equiv.Perm (Fin 2)) o, comes g P (M.named eps (T g) s) o ↔ comes g P M (s o)) ∧ ∀ g P M, ∃! o, comes g P M o) ∧
    (∀ R, LikelierOfRuns eps heps T hT R → ∀ k g P (M : Full eps (T g) k) A B, R k g P M A B ↔ ∑ o ∈ B, M.of eps (T g) P o ≤ ∑ o ∈ A, M.of eps (T g) P o) ∧
    ∀ chance, ChancesOfRuns eps heps T hT chance ↔ ∀ k g P (M : Full eps (T g) k) o, chance k g P M o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  refine ⟨(one_answer_and_its_share eps heps T hT).1, fun R h => likelier_is_the_greater_share_of_runs eps heps T hT R h, fun chance => ?_⟩
  rw [the_chance_is_the_share_of_runs, ← (one_answer_and_its_share eps heps T hT).2.2 chance]
  exact ⟨fun h => by
    have e : chance = fun _ g P M => M.of eps (T g) P := by funext k g P M o; exact h k g P M o
    rw [e]; exact the_shares_are_chances_of_records eps heps T hT, fun h k g P M o => the_chance_of_a_record_is_its_share eps heps T hT chance h k g P M o⟩

end APFSib.ClosingOnTheOccupant
