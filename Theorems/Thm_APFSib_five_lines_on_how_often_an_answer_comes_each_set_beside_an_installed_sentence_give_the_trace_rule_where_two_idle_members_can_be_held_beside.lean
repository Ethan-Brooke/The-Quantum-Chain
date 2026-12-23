/-
name: APFSib_five_lines_on_how_often_an_answer_comes_each_set_beside_an_installed_sentence_give_the_trace_rule_where_two_idle_members_can_be_held_beside
title: Five lines on how often an answer comes, each set beside an installed sentence, give the trace rule where two idle members can be held beside
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the final pieces, Closet 81a62968e, 22 December 2026, on the author's word to him of 20:09, "Derive the final pieces"; research, carried under record 196.
 Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. ReadInTheTrial.alike: by `net` and `names`, two answers whose ways come to the same come as often as each other.
 2. evened_beside: beside two further members, with one later question asked, the four lines on one trial give each first answer the trace rule.
 3. AsTheInputsSay.the_trace_rule: with `stays`, the same where nothing more is asked. of_every_trial: and of every trial, if a member held beside and not asked is idle.
 4. one_and_only_one: with that last condition too, the shares meet all this and nothing else does.
 5. from_the_mark_to_the_trace_rule: the same of finitely many marks that run each trial, and such marks can be had.
note: The five lines are hypotheses. Sib sets each beside a sentence of the inputs at revision 2026-12-21.3. The fifth compares a trial with a later asking and one without. That the installed sentences speak of a how often is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_FiveLinesOnHowOftenAnAnswerComesFourOfOneTrialAndOneThatSetsTwoTrialsSideBySide
import Theorems.Thm_APFSib_beside_a_second_member_a_next_question_has_answers_of_equal_share_that_leave_one_thing_as_many_under_each_answer_as_its_share_and_odd_strings_are_rare
import Definitions.Def_APFSib_RoundTripsOutByOneRunAndHomeByAnother

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j n : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- The trial of 36, said of what each answer's ways come to: beside one more member there is an asking in which every answer's ways come to the
same as before, and no run at all leads to the answers whose ways came to nothing. -/
theorem the_same_with_no_run_to_the_unpaid {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (live : Finset (Fin k)) (u : Fin g → ℂ)
    (h : ∀ z, does M.L (M.S z) *ᵥ famNum P.1 = if z ∈ live then u else 0) :
    ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ N : Full eps (T (g * m)) k, (∀ z, z ∉ live → N.S z = []) ∧
      ∀ z, does (M.alongside eps heps T hT m).L ((M.alongside eps heps T hT m).S z) *ᵥ famNum (besideIt P (ones m hm)).1 = does N.L (N.S z) *ᵥ famNum (besideIt P (ones m hm)).1 := by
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
    fun z hz => if_neg hz, fun z => ?_⟩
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

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

/-- What the two askings together leave. -/
theorem left_by_both {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (R : Later eps (T g) k j) (o : Fin k) (x : Fin j) :
    does (M.andThen eps heps (T g) (hT g) R).L ((M.andThen eps heps (T g) (hT g) R).S (finProdFinEquiv (o, x))) *ᵥ famNum P.1 =
      does R.L (R.S o x) *ᵥ (does M.L (M.S o) *ᵥ famNum P.1) := by
  show does (R.L * M.L) (through (R.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1 (finProdFinEquiv.symm (finProdFinEquiv (o, x))).2)
    (M.S (finProdFinEquiv.symm (finProdFinEquiv (o, x))).1) [[]]) *ᵥ famNum P.1 = _
  rw [Equiv.symm_apply_apply, does_through, ← mulVec_mulVec]

/-- **76. Two answers whose ways come to one and the same thing come as often as each other.** Change their names about: each answer's ways come to what
they came to before. So nothing that a record reads has changed, and each comes as often as the other did. This was the reading of 19:16, that each
of the possible records counts once. -/
theorem ReadInTheTrial.alike (h : ReadInTheTrial eps T H) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o o' : Fin k)
    (e : does M.L (M.S o) *ᵥ famNum P.1 = does M.L (M.S o') *ᵥ famNum P.1) : H k g P M o = H k g P M o' := by
  have a := h.net k g P (M.named eps (T g) (Equiv.swap o o')) M fun y => by
    show does M.L (M.S (Equiv.swap o o' y)) *ᵥ _ = _
    by_cases p : y = o
    · subst p; rw [Equiv.swap_apply_left, e]
    · by_cases q : y = o'
      · subst q; rw [Equiv.swap_apply_right, e]
      · rw [Equiv.swap_apply_of_ne_of_ne p q]
  have b := h.names k g P M (Equiv.swap o o') o'
  rw [a, Equiv.swap_apply_right] at b
  exact b.symm

/-- The two members held beside, and the question asked next of the first two. -/
theorem evened_beside (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (h : ReadInTheTrial eps T H) : ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ m' : ℕ, ∃ hm' : 1 ≤ m', ∃ j : ℕ, ∃ R : Later eps (T (g * m * m')) k j,
    ∀ o, ∑ x, H (k * j) (g * m * m') (besideIt (besideIt P (ones m hm)) (ones m' hm'))
      (((M.alongside eps heps T hT m).alongside eps heps T hT m').andThen eps heps (T (g * m * m')) (hT _) R) (finProdFinEquiv (o, x)) =
        (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  classical
  obtain ⟨m, hm, j, R, live, c, u, c1, sh, even⟩ := evened_out eps heps T hT P M
  let A := M.alongside eps heps T hT m
  let P' := besideIt P (ones m hm)
  let W := A.andThen eps heps (T (g * m)) (hT _) R
  have left := left_when_evened eps heps T hT P' A R live u even
  obtain ⟨m', hm', N, empty, same⟩ := the_same_with_no_run_to_the_unpaid eps heps T hT P' W _ u left
  refine ⟨m, hm, m', hm', j, Later.alongside eps heps T hT m' R, fun o => ?_⟩
  let P'' := besideIt P' (ones m' hm')
  let B := (A.alongside eps heps T hT m').andThen eps heps (T (g * m * m')) (hT _) (Later.alongside eps heps T hT m' R)
  have e1 : ∀ l : ℕ, does 1 ([[]] : Branch l) = 1 := fun l => by simp [does, runNum, ract]
  -- asked in turn beside the third, or put beside the third together, the ways come to the same
  have BN : ∀ z, does B.L (B.S z) *ᵥ famNum P''.1 = does N.L (N.S z) *ᵥ famNum P''.1 := fun z => by
    rw [← same z]
    congr 1
    show does ((R.L * 1) * (A.L * 1)) (through (branchOfBoth (R.S _ _) [[]]) (branchOfBoth (A.S _) [[]]) [[]]) = does ((R.L * A.L) * 1) (branchOfBoth (through (R.S _ _) (A.S _) [[]]) [[]])
    rw [does_through, does_both, does_both, both_mul, does_both, does_through, e1, one_mul]
  have HB : H (k * j) _ P'' B = H (k * j) _ P'' N := h.net _ _ _ _ _ BN
  let L : Finset (Fin (k * j)) := Finset.univ.filter fun z => (finProdFinEquiv.symm z).2 ∈ live (finProdFinEquiv.symm z).1
  have dead : ∀ z, z ∉ L → H (k * j) _ P'' N z = 0 := fun z hz => h.noRun _ _ _ _ _ (empty z hz)
  have at_ : ∀ z ∈ L, does N.L (N.S z) *ᵥ famNum P''.1 = fun r => u (ringAt.symm r).1 * famNum (ones m' hm').1 (ringAt.symm r).2 := fun z hz => by
    rw [← same z]
    show does (W.L * 1) (branchOfBoth (W.S z) [[]]) *ᵥ _ = _
    rw [does_alongside eps T]
    funext r
    obtain ⟨⟨i, a⟩, rfl⟩ := ringAt.surjective r
    rw [beside_num, left, if_pos hz, Equiv.symm_apply_apply]
  have all : ∀ z ∈ L, ∀ z' ∈ L, H (k * j) _ P'' N z = H (k * j) _ P'' N z' := fun z hz z' hz' => h.alike eps T _ _ P'' N z z' ((at_ z hz).trans (at_ z' hz').symm)
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have mem : ∀ o x, finProdFinEquiv (o, x) ∈ L ↔ x ∈ live o := fun o x => by
    rw [Finset.mem_filter, Equiv.symm_apply_apply]; exact ⟨fun a => a.2, fun a => ⟨Finset.mem_univ _, a⟩⟩
  have total : ∑ o, (live o).card = c := by
    have : ∑ o, M.of eps (T g) P o = 1 := M.all (alone P)
    rw [Finset.sum_congr rfl fun o _ => sh o, ← Finset.sum_div, div_eq_one_iff_eq c0] at this
    exact_mod_cast this
  obtain ⟨o₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ o, (live o).card ≠ 0 by omega)
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h₁)
  let γ := H (k * j) _ P'' N (finProdFinEquiv (o₁, x₁))
  have each : ∀ o, ∑ x, H (k * j) _ P'' B (finProdFinEquiv (o, x)) = (live o).card * γ := fun o => by
    rw [HB, ← Finset.sum_subset (Finset.subset_univ (live o)) fun x _ hx => dead _ fun q => hx ((mem o x).1 q),
      Finset.sum_congr rfl fun x hx => all _ ((mem o x).2 hx) _ ((mem o₁ x₁).2 hx₁), Finset.sum_const, nsmul_eq_mul]
  have whole := h.one (k * j) _ P'' B
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type] at whole
  simp only [each] at whole
  rw [← Finset.sum_mul, ← Nat.cast_sum, total] at whole
  have g1 : γ = 1 / c := by rw [eq_div_iff c0]; linarith
  refine (each o).trans ?_
  rw [← (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1]
  show _ = M.of eps (T g) P o
  rw [sh, g1, mul_one_div]

/-- **77. From the installed sentences, the how often is the trace rule, where there is room.** Beside any trial there can be two members, held and not asked,
so large that the trial made there has each answer come as often as the trace rule says. Where the question of 73 is then asked (`evened_beside`), only the four lines
that speak of one trial are used. That it holds where nothing more is asked is the fifth: a kept record stays drawn. -/
theorem AsTheInputsSay.the_trace_rule (h : AsTheInputsSay eps heps T hT H) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) :
    ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ m' : ℕ, ∃ hm' : 1 ≤ m', ∀ o,
      H k (g * m * m') (besideIt (besideIt P (ones m hm)) (ones m' hm')) ((M.alongside eps heps T hT m).alongside eps heps T hT m') o =
        (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  obtain ⟨m, hm, m', hm', j, R, e⟩ := evened_beside eps heps T hT k g P M h.toReadInTheTrial
  exact ⟨m, hm, m', hm', fun o => (h.stays _ _ _ _ _ R o).trans (e o)⟩

/-- **78. And of every trial, if a member held beside and not asked is idle.** -/
theorem AsTheInputsSay.of_every_trial (h : AsTheInputsSay eps heps T hT H) (b : BesideIsIdle eps heps T hT H) (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) :
    H k g P M o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := by
  obtain ⟨m, hm, m', hm', e⟩ := h.the_trace_rule eps heps T hT k g P M
  rw [← e, b, b]

include heps hT in
/-- **79. There is one, and only one.** The shares meet all that the inputs say, and nothing else does. -/
theorem one_and_only_one (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) :
    (AsTheInputsSay eps heps T hT H ∧ BesideIsIdle eps heps T hT H) ↔ ∀ k g P (M : Full eps (T g) k) o, H k g P M o = M.of eps (T g) P o := by
  constructor
  · rintro ⟨h, b⟩ k g P M o
    rw [h.of_every_trial eps heps T hT b]; exact (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1.symm
  · intro h
    have e : H = fun _ g P M => M.of eps (T g) P := by funext k g P M o; exact h k g P M o
    have w := the_shares_are_chances_of_records eps heps T hT
    rw [e]
    refine ⟨⟨⟨fun k g P M M' s => funext fun o => ?_, w.names, fun k g P M o q => ?_, w.one⟩, w.stays⟩, w.beside⟩
    · rw [of_vec eps heps (T g) (hT g), of_vec eps heps (T g) (hT g), s]
    · rw [of_vec eps heps (T g) (hT g), q]; simp [does, runNum]

include heps hT in
/-- **80. From the mark to the trace rule.** Let marks run each trial, as the installed sentences say. Then, where there is room, each answer comes in the long
run as often as the trace rule says. Nobody is asked to grant that answers have chances. And marks that do all this can be had, with a member beside idle too. -/
theorem from_the_mark_to_the_trace_rule :
    (∀ run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k, RunAsTheInputsSay eps heps T hT run → ∀ k g (P : Prep g) (M : Full eps (T g) k),
      ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ m' : ℕ, ∃ hm' : 1 ≤ m', ∀ o,
        Filter.Tendsto (fun N : ℕ => (comings (run k _ (besideIt (besideIt P (ones m hm)) (ones m' hm')) ((M.alongside eps heps T hT m).alongside eps heps T hT m')).comes o N : ℝ) / N)
          Filter.atTop (𝓝 (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re)) ∧
      ∃ run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k, RunAsTheInputsSay eps heps T hT run ∧ BesideIsIdle eps heps T hT fun k g P M o => (run k g P M).howOften o := by
  constructor
  · intro run h k g P M
    have c : AsTheInputsSay eps heps T hT fun k g P M o => (run k g P M).howOften o :=
      ⟨⟨fun k g P M M' t => funext (h.net k g P M M' t), h.names,
        fun k g P M o e => (run k g P M).howOften_never o (h.noRun k g P M o e), fun k g P M => (run k g P M).every_answer_has_a_how_often.2.2.1⟩, h.stays⟩
    obtain ⟨m, hm, m', hm', e⟩ := c.the_trace_rule eps heps T hT k g P M
    exact ⟨m, hm, m', hm', fun o => by rw [← e]; exact (run _ _ _ _).every_answer_has_a_how_often.1 o⟩
  · obtain ⟨hA, e, r⟩ := every_trial_by_its_own_account eps heps T hT (fun _ g P M => accountOf (T g) M.S P.1) (fun _ _ _ _ => List.Perm.refl _) fun _ _ _ _ _ => 0
    refine ⟨_, ⟨fun k g P M M' s o => ?_, r.stays, r.names, r.noRun⟩, fun k g m P Q M => funext (r.beside k g m P Q M)⟩
    show Marks.howOften _ o = Marks.howOften _ o
    rw [e, e, ← (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1, ← (the_share_is_a_trace eps heps (T g) (hT g) 1 M'.L le_rfl M'.hL _ (alone P)).1]
    show M.of eps (T g) P o = M'.of eps (T g) P o
    rw [of_vec eps heps (T g) (hT g), of_vec eps heps (T g) (hT g), s]

end APFSib.ClosingOnTheOccupant
