/-
name: APFSib_Weights_that_go_by_the_readings_at_the_close_and_are_not_changed_by_what_is_asked_next_are_one_number_times_the_shares_and_nought_throughout_is_allowed
title: Weights that go by the readings at the close and are not changed by what is asked next are one number times the shares and nought throughout is allowed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 None of the weights is less than nought. If they also add to one, each is the answer's share of whole bills. Each of the two rules is needed. Said of contexts of the class whose own runs turn each ring by itself.
 Proved here: turnTo_is, mat_turned, closes_after, either_turned, merged, number_is_whole, which_ring, single_square, singles_sum, Weight.alike, Weight.even, same_close, turned_then_which, equal_numbers, nought_weighs_nothing, equal_pieces, size_is_a_sum, every_weight_is_in_proportion, total_next, cut_down, all_trials_weigh_as_much, so_many_times, what_a_weight_is, it_can_be_nothing_else, one_trial_at_a_time, nothing_need_come, of_a_question, each_ring_turned, of_the_drawn_example, comes_is, the_bell_test_in_how_oftens, all_marked, a_start, not_settled, the_next_is_needed, unseen_has_every_hold, unseen_is_in_the_class, no_run_changes_it, so_after, the_close_is_needed.
note: Sib 704 and 705, passed by Auditor 341, 342 and 350. The limits are hers. The rules asked of the numbers are premises. Neither is installed, in the inputs or on the page, and Born is not derived. They are asked of every question, or of every trial and every follow-up, that the context has. Nought for every answer is allowed until the weights are asked to add to one, and a reading of the numbers as how often an answer comes is a further condition. Row 4363 is the older form and stays as it is. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARunThatTurnsEachRingAsOneLikesAndTheComparisonInSuchWeightsAndAPartThatTheReadingsDoNotShow
import Theorems.Thm_APFSib_The_shares_of_whole_bills_are_none_less_than_nought_and_go_by_the_readings_at_the_close_and_are_not_changed_by_what_is_asked_next_and_in_each_trial_add_to_one
import Definitions.Def_APFSib_TrialsAndTheWeightOfEachAnswerAndWhatIsAskedOfTheWeightsAtTheCloseAndAtTheNextQuestion

set_option autoImplicit false

namespace APFSib.ItsOwnStates.WhatItHasToBe

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder Kronecker

open APFSib.ItsOwnStates.BranchTag APFSib.ItsOwnStates.Bell APFSib.ItsOwnStates.OneSentence

variable {n : ℕ} {F : Context n} {eps : ℝ} {T : Tests' F}

section turning

variable (each : ∀ r, Has F (D r))

theorem turnTo_is (o : Outs n) : ract (turnTo each o).word = diagonal (phases o) := (a_run_that_turns each o).choose_spec

theorem mat_turned (Q : List (Seen F)) : mat (turned each Q) = diagonal (number Q) := by
  induction Q with
  | nil => rw [number_nil, show turned each ([] : List (Seen F)) = [] from rfl, mat_nil]; exact (diagonal_zero).symm
  | cons x Q ih => rw [show turned each (x :: Q) = turnTo each x.reads :: turned each Q from rfl, mat_cons, ih, turnTo_is, number_cons, diagonal_add]; rfl

theorem closes_after (S : List (Own F)) (P : List (Seen F)) : closes (after S P) = (S : Multiset (Own F)).bind fun u => (closes P).map fun o => doneTo (holdsOf u.word) o := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    rw [show after (u :: S) P = P.map (Seen.go u) ++ after S P by simp [after], ← Multiset.cons_coe, Multiset.cons_bind, ← ih]
    simp only [closes, List.map_append, ← Multiset.coe_add, List.map_map, Multiset.map_coe]
    congr 2
    exact List.map_congr_left fun x _ => go_reads u x

/-- **One family turned to another, or the other to the one: the same readings stand at the close** -/
theorem either_turned (P Q : List (Seen F)) (S : List (Own F)) : closes (after (thenAll (turned each Q) S) P) = closes (after (thenAll (turned each P) S) Q) := by
  have sym : ∀ x y : Outs n, doneTo (holdsOf (turnTo (F := F) each y).word) x = doneTo (holdsOf (turnTo (F := F) each x).word) y := fun x y => by
    apply APFSib.K2OnTheOccupant.phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, turnTo_is, turnTo_is]
    funext i; rw [mulVec_diagonal, mulVec_diagonal, mul_comm]
  have one : ∀ P Q : List (Seen F), closes (after (turned each Q) P) = (closes Q).bind fun y => (closes P).map fun x => doneTo (holdsOf (turnTo (F := F) each y).word) x := fun P Q => by
    rw [closes_after]
    simp only [turned, closes, ← Multiset.map_coe, Multiset.bind_map]
  have two : closes (after (turned each Q) P) = closes (after (turned each P) Q) := by
    rw [one, one, Multiset.bind_map_comm]
    exact Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => sym x y
  rw [after_thenAll, after_thenAll, closes_after S, closes_after S, two]

end turning

theorem merged (hn : 0 < n) (c : InClass F) : ∃ k : ℕ, 1 ≤ k ∧ ∀ G : Matrix (Fin n) (Fin n) GaussianInt, ∃ S : List (Own F), mat S = (k : ℂ) • G.map GaussianInt.toComplex := by
  obtain ⟨k, en⟩ := c.enough hn
  refine ⟨k * 2, Nat.mul_pos en.1 two_pos, fun G => ?_⟩
  obtain ⟨S, hS⟩ := APFSib.K2OnTheOccupant.every_doubled_map_is_a_familys G
  obtain ⟨S', h, e⟩ := times_a_family en S
  obtain ⟨S'', e'⟩ := own_family h
  refine ⟨S'', ?_⟩
  have : runNum S' = (k : ℂ) • runNum S := by rw [← e]
  rw [mat, show runNum (words S'') = runNum S' by rw [runNum, runNum, e'], this, hS, two_smul ℤ, Nat.cast_mul, mul_smul]
  congr 1; push_cast; rw [two_smul]

theorem number_is_whole (P : List (Seen F)) : ∃ z : Fin n → GaussianInt, ∀ i, number P i = (z i).toComplex := by
  have iw : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by rw [GaussianInt.toComplex_def]; simp
  have ph1 : ∀ b d, ∃ g : GaussianInt, ph b d = g.toComplex := fun b d => by
    obtain ⟨e, he⟩ := a_quarter b d
    exact ⟨⟨0, 1⟩ ^ e, by rw [map_pow, iw, he]⟩
  have one : ∀ i, ∃ g : GaussianInt, number P i = g.toComplex := fun i => by
    induction P with
    | nil => exact ⟨0, by simp [number_nil]⟩
    | cons p P ih => obtain ⟨g, hg⟩ := ih; obtain ⟨g', hg'⟩ := ph1 (p.reads (i, false)) (p.reads (i, true)); exact ⟨g' + g, by rw [number_cons, Pi.add_apply, hg, map_add, ← hg']; rfl⟩
  choose z hz using one
  exact ⟨z, hz⟩

/-- a question that says which ring -/
theorem which_ring (hn : 0 < n) (c : InClass F) : ∃ (k : ℕ) (S : Fin n → List (Own F)), 1 ≤ k ∧ ∀ r, mat (S r) = (k : ℂ) • single r r 1 := by
  obtain ⟨k, hk, h⟩ := merged hn c
  choose S hS using fun r : Fin n => h (single r r 1)
  refine ⟨k, S, hk, fun r => ?_⟩
  rw [hS]; congr 1; ext i j; rw [map_apply, single_apply, single_apply]; split <;> simp

theorem single_square (r : Fin n) (u : ℂ) : (u • single r r (1 : ℂ))ᴴ * (u • single r r 1) = (star u * u) • single r r 1 := by
  rw [conjTranspose_smul, conjTranspose_single, star_one, smul_mul_smul_comm, single_mul_single_same, one_mul]

theorem singles_sum : ∑ r : Fin n, single r r (1 : ℂ) = 1 := by
  ext i j; rw [Matrix.sum_apply, one_apply]; simp only [single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, if_false]; exact Finset.sum_eq_zero fun r _ => if_neg fun ⟨h1, h2⟩ => h (h1.symm.trans h2)

variable {φ : (ι : Type) → (ι → List (Seen F)) → ι → ℝ}

/-- two answers of one trial that close alike weigh the same -/
theorem Weight.alike (w : Weight eps T φ) : Alike eps T φ := fun ι _ a h o o' e => by
  classical
  have := w.close ι ι (Equiv.swap o o') a a h h (fun q => by
    by_cases h1 : q = o
    · subst h1; rw [Equiv.swap_apply_left, e]
    by_cases h2 : q = o'
    · subst h2; rw [Equiv.swap_apply_right, e]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]) o
  rwa [Equiv.swap_apply_left] at this

theorem Weight.even (w : Weight eps T φ) : Even eps T φ := ⟨w.pos, w.alike, w.next⟩

theorem same_close (w : Even eps T φ) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) {o o' : ι} (e : closes (a o) = closes (a o')) : φ ι a o = φ ι a o' := w.alike ι a h o o' e

/-- the runs that turn to a family with the one number `c` at every ring, and then say which ring -/
theorem turned_then_which (each : ∀ r, Has F (D r)) {k : ℕ} {S : Fin n → List (Own F)} (hS : ∀ r, mat (S r) = (k : ℂ) • single r r 1) {Q : List (Seen F)} {c : ℕ} (hQ : number Q = fun _ => (c : ℂ)) (r : Fin n) :
    mat (thenAll (turned each Q) (S r)) = ((k * c : ℕ) : ℂ) • single r r 1 := by
  rw [mat_thenAll, mat_turned, hS, hQ]
  ext i j
  rw [mul_diagonal, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; push_cast; ring

/-- **1. Equal numbers weigh the same,** however many launches made them and whatever cancelled -/
theorem equal_numbers (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (w : Even eps T φ) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) {o o' : ι} {c : ℕ} (hc : 1 ≤ c)
    (h1 : number (a o) = fun _ => (c : ℂ)) (h2 : number (a o') = fun _ => (c : ℂ)) : φ ι a o = φ ι a o' := by
  classical
  by_cases oo : o = o'
  · rw [oo]
  obtain ⟨k, S, hk, hS⟩ := which_ring hn i
  let E : ι → Fin n → List (Own F) := fun x r => thenAll (turned each (if x = o then a o' else a o)) (S r)
  have hE : ∀ x, Together eps T 1 (k * c) (E x) := fun x => by
    refine together_of (Nat.mul_pos hk hc) _ ?_
    have : ∀ r, mat (E x r) = ((k * c : ℕ) : ℂ) • single r r 1 := fun r => turned_then_which each hS (by split <;> assumption) r
    simp only [this, single_square, ← Finset.smul_sum, singles_sum]
    congr 1; rw [Complex.star_def, Complex.conj_natCast, sq]
  have hb := arises_next he h hE
  rw [w.next ι (fun _ => Fin n) a E 1 (k * c) h hE o, w.next ι (fun _ => Fin n) a E 1 (k * c) h hE o']
  refine Finset.sum_congr rfl fun r _ => same_close w hb ?_
  simp only [E, if_true, if_neg (Ne.symm oo)]
  exact either_turned each _ _ _

/-- **2. Nought weighs nothing,** though there be launches there -/
theorem nought_weighs_nothing (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (w : Even eps T φ) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) {o o' : ι} {c : ℕ} (hc : 1 ≤ c)
    (h1 : number (a o) = 0) (h2 : number (a o') = fun _ => (c : ℂ)) : φ ι a o = 0 := by
  classical
  have oo : o ≠ o' := fun e => by
    have := congrFun (h1.symm.trans (e ▸ h2)) ⟨0, hn⟩
    exact absurd this.symm (by simpa using Nat.one_le_iff_ne_zero.1 hc)
  obtain ⟨k, S, hk, hS⟩ := which_ring hn i
  have most : ∀ K : ℕ, (K : ℝ) * φ ι a o ≤ φ ι a o' := fun K => by
    let m : ι → ℕ := fun x => if x = o' then K + 1 else 1
    have m1 : ∀ x, 0 < m x := fun x => by simp only [m]; split <;> omega
    let E : ∀ x, (Fin n × Fin (m x)) → List (Own F) := fun x p => if p.2.val = 0 then thenAll (turned each (a o')) (S p.1) else thenAll (turned each (a o)) (S p.1)
    have z : ∀ r, mat (thenAll (turned each (a o)) (S r)) = 0 := fun r => by
      rw [mat_thenAll, mat_turned, h1, show diagonal (0 : Fin n → ℂ) = 0 from diagonal_zero, Matrix.mul_zero]
    have hE : ∀ x, Together eps T 1 (k * c) (E x) := fun x => by
      refine together_of (Nat.mul_pos hk hc) _ ?_
      rw [Fintype.sum_prod_type]
      have : ∀ r, ∑ j, (mat (E x (r, j)))ᴴ * mat (E x (r, j)) = ((k * c : ℕ) : ℂ) ^ 2 • single r r 1 := fun r => by
        rw [Finset.sum_eq_single (⟨0, m1 x⟩ : Fin (m x))]
        · simp only [E, if_true]
          rw [turned_then_which each hS h2, single_square, Complex.star_def, Complex.conj_natCast, sq]
        · intro j _ hj
          have : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp only [E, this, if_false]; rw [z, Matrix.mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [this, ← Finset.smul_sum, singles_sum]
    have hb := arises_next he h hE
    let b : (Σ x, Fin n × Fin (m x)) → List (Seen F) := fun p => after (E p.1 p.2) (a p.1)
    have e1 := w.next ι (fun x => Fin n × Fin (m x)) a E 1 (k * c) h hE o
    have e2 := w.next ι (fun x => Fin n × Fin (m x)) a E 1 (k * c) h hE o'
    have mo : m o = 1 := if_neg oo
    have mo' : m o' = K + 1 := if_pos rfl
    rw [Fintype.sum_prod_type] at e1 e2
    have f1 : ∀ r, ∑ j, φ _ b ⟨o, (r, j)⟩ = φ _ b ⟨o, (r, ⟨0, m1 o⟩)⟩ := fun r => by
      refine Finset.sum_eq_single _ (fun j _ hj => absurd (Fin.ext ?_) hj) fun h => absurd (Finset.mem_univ _) h
      have := j.2; show j.val = 0; omega
    have f2 : ∀ r, (K : ℝ) * φ _ b ⟨o, (r, ⟨0, m1 o⟩)⟩ ≤ ∑ j, φ _ b ⟨o', (r, j)⟩ := fun r => by
      have alike : ∀ j : Fin (m o'), j.val ≠ 0 → φ _ b ⟨o', (r, j)⟩ = φ _ b ⟨o, (r, ⟨0, m1 o⟩)⟩ := fun j hj => by
        refine same_close w hb ?_
        simp only [E, hj, if_false, if_true]
        exact either_turned each _ _ _
      have card : (Finset.univ.filter fun j : Fin (m o') => j.val ≠ 0).card = K := by
        have : (Finset.univ.filter fun j : Fin (m o') => j.val ≠ 0) = Finset.univ.erase ⟨0, m1 o'⟩ := by
          ext j; rw [Finset.mem_filter, Finset.mem_erase, ne_eq, ne_eq, Fin.ext_iff]; exact and_comm
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, mo']; rfl
      calc (K : ℝ) * φ _ b ⟨o, (r, ⟨0, m1 o⟩)⟩ = ∑ j ∈ Finset.univ.filter fun j : Fin (m o') => j.val ≠ 0, φ _ b ⟨o', (r, j)⟩ := by
            rw [Finset.sum_congr rfl fun j hj => alike j (Finset.mem_filter.1 hj).2, Finset.sum_const, card, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => w.pos _ b hb _
    rw [e1, e2]
    calc (K : ℝ) * ∑ r, ∑ j, φ _ b ⟨o, (r, j)⟩ = ∑ r, (K : ℝ) * φ _ b ⟨o, (r, ⟨0, m1 o⟩)⟩ := by simp only [f1]; rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun r _ => f2 r
  have p := w.pos ι a h o
  by_contra ne
  have q : 0 < φ ι a o := lt_of_le_of_ne p (Ne.symm ne)
  obtain ⟨K, hK⟩ := exists_nat_gt (φ ι a o' / φ ι a o)
  have := most K
  rw [div_lt_iff₀ q] at hK
  linarith

/-- **3. A question for each answer that cuts it into equal pieces.** Every piece that is not nought has the one number `C` at every ring, and an answer has as many of them as its bill is whole, `n` times over -/
theorem equal_pieces (hn : 0 < n) (i : InClass F) {ι : Type} [Fintype ι] (a : ι → List (Seen F)) :
    ∃ (L C : ℕ) (m : ι → Fin n → ℕ) (E : ∀ o, (Σ r, Fin (m o r)) → List (Own F)) (live : ι → Fin n → Prop), 1 ≤ C ∧ (∀ o, Together eps T 1 L (E o)) ∧
      (∀ o p, live o p.1 → number (after (E o p) (a o)) = fun _ => (C : ℂ)) ∧ (∀ o p, ¬ live o p.1 → number (after (E o p) (a o)) = 0) ∧
      ∀ o r, (live o r → (m o r : ℝ) = n * Complex.normSq (number (a o) r)) ∧ (¬ live o r → number (a o) r = 0) := by
  classical
  obtain ⟨k, hk, had⟩ := merged hn i
  choose z hz using fun o => number_is_whole (a o)
  let N : ι → Fin n → ℕ := fun o r => (z o r).norm.toNat
  have Nz : ∀ o r, ((N o r : ℕ) : ℂ) = star (number (a o) r) * number (a o) r := fun o r => by
    have h : ((N o r : ℕ) : ℤ) = (z o r).norm := Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)
    rw [hz, Complex.star_def, mul_comm, Complex.mul_conj, ← GaussianInt.intCast_real_norm, ← h]; push_cast; rfl
  have N0 : ∀ o r, z o r ≠ 0 → 0 < N o r := fun o r h => by
    have := GaussianInt.norm_pos.2 h; simp only [N]; omega
  let A : ι × Fin n → ℕ := fun p => if z p.1 p.2 = 0 then 1 else N p.1 p.2
  have A0 : ∀ p, 0 < A p := fun p => by simp only [A]; split; exact one_pos; exact N0 _ _ ‹_›
  let B : ℕ := ∏ p, A p
  let Bo : ι × Fin n → ℕ := fun p => ∏ q ∈ Finset.univ.erase p, A q
  have hB : ∀ p, A p * Bo p = B := fun p => Finset.mul_prod_erase _ A (Finset.mem_univ p)
  have B0 : 0 < B := Finset.prod_pos fun p _ => A0 p
  -- a live ring is sent to every ring alike, after its own number is turned back
  choose S hS using fun (o : ι) (r : Fin n) => had (Matrix.of fun _ j => if j = r then star (z o r) * ((Bo (o, r) : ℕ) : GaussianInt) else 0)
  choose Z hZ using fun r : Fin n => had (single r r ((B * n : ℕ) : GaussianInt))
  let m : ι → Fin n → ℕ := fun o r => if z o r = 0 then 1 else N o r * n
  let E : ∀ o, (Σ r, Fin (m o r)) → List (Own F) := fun o p => if z o p.1 = 0 then Z p.1 else S o p.1
  have sq0 : ∀ o r, z o r = 0 → ∀ p : Fin (m o r), (mat (E o ⟨r, p⟩))ᴴ * mat (E o ⟨r, p⟩) = ((k * (B * n) : ℕ) : ℂ) ^ 2 • single r r 1 := fun o r h p => by
    have : mat (E o ⟨r, p⟩) = ((k * (B * n) : ℕ) : ℂ) • single r r 1 := by
      simp only [E, h, if_true]; rw [hZ]
      ext i j; rw [Matrix.smul_apply, map_apply, Matrix.smul_apply, single_apply, single_apply]
      split
      · rw [map_natCast]; push_cast; simp only [smul_eq_mul]; ring
      · simp
    rw [this, single_square, Complex.star_def, Complex.conj_natCast, sq]
  have sq1 : ∀ o r, z o r ≠ 0 → ∀ p : Fin (m o r), (mat (E o ⟨r, p⟩))ᴴ * mat (E o ⟨r, p⟩) = ((k : ℂ) ^ 2 * (N o r * (Bo (o, r) : ℂ) ^ 2 * n)) • single r r 1 := fun o r h p => by
    simp only [E, h, if_false]; rw [hS]
    ext i j
    rw [conjTranspose_smul, smul_mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, map_apply, of_apply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, single_apply]
    by_cases hi : i = r
    · by_cases hj : j = r
      · subst hi; subst hj
        simp only [if_true, and_self]
        rw [map_mul, map_natCast, GaussianInt.toComplex_star, ← hz, Nz]
        simp only [Complex.star_def, map_mul, Complex.conj_natCast, Complex.conj_conj]
        simp only [smul_eq_mul, nsmul_eq_mul, mul_one]; ring
      · rw [if_neg hj, if_neg (fun h : r = i ∧ r = j => hj h.2.symm)]; simp
    · rw [if_neg (fun h : r = i ∧ r = j => hi h.1.symm)]; simp [hi]
  refine ⟨k * (B * n), k * B, m, E, fun o r => z o r ≠ 0, Nat.mul_pos hk B0, fun o => ?_, fun o p h => ?_, fun o p h => ?_, fun o r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine together_of (Nat.mul_pos hk (Nat.mul_pos B0 hn)) _ ?_
    rw [Fintype.sum_sigma]
    have : ∀ r, ∑ p : Fin (m o r), (mat (E o ⟨r, p⟩))ᴴ * mat (E o ⟨r, p⟩) = ((k * (B * n) : ℕ) : ℂ) ^ 2 • single r r 1 := fun r => by
      by_cases h : z o r = 0
      · rw [Finset.sum_congr rfl fun p _ => sq0 o r h p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, show m o r = 1 from if_pos h, one_smul]
      · rw [Finset.sum_congr rfl fun p _ => sq1 o r h p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, show m o r = N o r * n from if_neg h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        rw [← hB (o, r), show A (o, r) = N o r from if_neg h]; push_cast; ring
    simp only [this, ← Finset.smul_sum, singles_sum]
  · have : z o p.1 ≠ 0 := h
    rw [number_mat]; simp only [E, this, if_false]; rw [hS]
    funext i
    rw [smul_mulVec, Pi.smul_apply, mulVec, dotProduct, Finset.sum_eq_single p.1]
    · simp only [map_apply, of_apply, if_true]
      rw [map_mul, map_natCast, GaussianInt.toComplex_star, ← hz]
      have e := Nz o p.1
      rw [Complex.star_def] at e
      rw [show (starRingEnd ℂ) (number (a o) p.1) * ((Bo (o, p.1) : ℕ) : ℂ) * number (a o) p.1 = ((starRingEnd ℂ) (number (a o) p.1) * number (a o) p.1) * ((Bo (o, p.1) : ℕ) : ℂ) by ring]
      rw [← e, ← hB (o, p.1), show A (o, p.1) = N o p.1 from if_neg this]; push_cast; simp only [smul_eq_mul]
    · intro j _ hj; simp [map_apply, of_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h' : z o p.1 = 0 := not_not.1 h
    rw [number_mat]; simp only [E, h', if_true]; rw [hZ]
    funext i
    rw [smul_mulVec, Pi.smul_apply, mulVec, dotProduct, Finset.sum_eq_single p.1]
    · rw [hz o p.1, h', map_zero, mul_zero, smul_zero]; rfl
    · intro j _ hj; rw [map_apply, single_apply, if_neg fun h => hj h.2.symm, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h : z o r ≠ 0 := h
    have e := congrArg Complex.re (Nz o r)
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.natCast_re] at e
    rw [← e, show m o r = N o r * n from if_neg h]; push_cast; ring
  · rw [hz, not_not.1 h, map_zero]

theorem size_is_a_sum (v : Fin n → ℂ) : size v = ∑ r, Complex.normSq (v r) := by
  rw [size, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

/-- **4. Every weight is in proportion to the whole bills** -/
theorem every_weight_is_in_proportion (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (w : Even eps T φ) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) (o : ι) :
    φ ι a o = (∑ o, φ ι a o) * theShare ι a o := by
  classical
  obtain ⟨L, C, m, E, live, hC, hE, on, off, cut⟩ := equal_pieces (eps := eps) (T := T) hn i a
  have hb := arises_next he h hE
  have st := some_is_live he h
  -- some piece is live
  obtain ⟨o₀, -, ho⟩ : ∃ o ∈ Finset.univ, 0 < size (number (a o)) := by
    by_contra no; push Not at no
    exact absurd (Finset.sum_nonpos no) (not_le.2 st)
  obtain ⟨r₀, -, hr⟩ : ∃ r ∈ Finset.univ, 0 < Complex.normSq (number (a o₀) r) := by
    by_contra no; push Not at no
    rw [size_is_a_sum] at ho
    exact absurd (Finset.sum_nonpos no) (not_le.2 ho)
  have l₀ : live o₀ r₀ := by
    by_contra no; rw [(cut o₀ r₀).2 no] at hr; simp at hr
  have m₀ : 0 < m o₀ r₀ := by
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < m o₀ r₀ := by rw [(cut o₀ r₀).1 l₀]; positivity
    exact_mod_cast this
  set b : (Σ o, Σ r, Fin (m o r)) → List (Seen F) := fun p => after (E p.1 p.2) (a p.1) with hbdef
  set p := φ _ b ⟨o₀, ⟨r₀, ⟨0, m₀⟩⟩⟩ with hp
  have each_live : ∀ o q, live o q.1 → φ _ b ⟨o, q⟩ = p := fun o q hq => equal_numbers he hn each i w (a := b) hb (o := ⟨o, q⟩) (o' := ⟨o₀, ⟨r₀, ⟨0, m₀⟩⟩⟩) hC (on o q hq) (on o₀ ⟨r₀, ⟨0, m₀⟩⟩ l₀)
  have each_dead : ∀ o q, ¬ live o q.1 → φ _ b ⟨o, q⟩ = 0 := fun o q hq => nought_weighs_nothing he hn each i w (a := b) hb (o := ⟨o, q⟩) (o' := ⟨o₀, ⟨r₀, ⟨0, m₀⟩⟩⟩) hC (off o q hq) (on o₀ ⟨r₀, ⟨0, m₀⟩⟩ l₀)
  have total : ∀ o, φ ι a o = n * p * size (number (a o)) := fun o => by
    rw [w.next ι _ a E 1 L h hE o, Fintype.sum_sigma, size_is_a_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hl : live o r
    · rw [Finset.sum_congr rfl fun j _ => each_live o ⟨r, j⟩ hl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, (cut o r).1 hl]; ring
    · rw [Finset.sum_congr rfl fun j _ => each_dead o ⟨r, j⟩ hl, Finset.sum_const_zero, (cut o r).2 hl, map_zero, mul_zero]
  simp only [total]
  rw [← Finset.mul_sum, the_share_is]
  field_simp

/-- a trial carried on weighs as much, all told -/
theorem total_next (w : Weight eps T φ) {ι : Type} {κ : ι → Type} [Fintype ι] [∀ o, Fintype (κ o)] {a : ι → List (Seen F)} {E : ∀ o, κ o → List (Own F)} {N L : ℕ} (h : Arises eps T a) (hE : ∀ o, Together eps T N L (E o)) :
    ∑ o, φ ι a o = ∑ p, φ (Σ o, κ o) (fun p => after (E p.1 p.2) (a p.1)) p := by
  rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun o _ => w.next ι κ a E N L h hE o

/-- every trial can be carried on until each answer is nought or has one number at every ring -/
theorem cut_down (he : 0 < eps) (hn : 0 < n) (i : InClass F) {ι : Type} [Fintype ι] {a : ι → List (Seen F)} (h : Arises eps T a) :
    ∃ (β : Type) (_ : Fintype β) (b : β → List (Seen F)) (C : ℕ), Arises eps T b ∧ 1 ≤ C ∧ (∀ p, number (b p) = (fun _ => (C : ℂ)) ∨ number (b p) = 0) ∧ (∃ p, number (b p) = fun _ => (C : ℂ)) ∧
      ∀ φ, Weight eps T φ → ∑ p, φ β b p = ∑ o, φ ι a o := by
  classical
  obtain ⟨L, C, m, E, live, hC, hE, on, off, -⟩ := equal_pieces (eps := eps) (T := T) hn i a
  have hb := arises_next he h hE
  have two : ∀ p : (Σ o, Σ r, Fin (m o r)), number (after (E p.1 p.2) (a p.1)) = (fun _ => (C : ℂ)) ∨ number (after (E p.1 p.2) (a p.1)) = 0 := fun p => by
    by_cases l : live p.1 p.2.1
    · exact Or.inl (on _ _ l)
    · exact Or.inr (off _ _ l)
  refine ⟨_, inferInstance, _, C, hb, hC, two, ?_, fun φ w => (total_next w h hE).symm⟩
  by_contra no
  push Not at no
  have st := some_is_live he hb
  rw [Finset.sum_eq_zero fun p _ => by rw [(two p).resolve_left (no p)]; simp [size]] at st
  exact lt_irrefl _ st

/-- **5. All trials weigh as much, all told** -/
theorem all_trials_weigh_as_much (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (w : Weight eps T φ) {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → List (Seen F)} {a' : κ → List (Seen F)} (h : Arises eps T a) (h' : Arises eps T a') :
    ∑ o, φ ι a o = ∑ o, φ κ a' o := by
  classical
  obtain ⟨β, _, b, C, hb, hC, two, ⟨p₀, one⟩, same⟩ := cut_down he hn i h
  obtain ⟨β', _, b', C', hb', hC', two', ⟨p₀', one'⟩, same'⟩ := cut_down he hn i h'
  rw [← same φ w, ← same' φ w]
  obtain ⟨k, S, hk, hS⟩ := which_ring hn i
  -- turned to every answer of the other trial, and then asked which ring
  have ask : ∀ {γ : Type} [Fintype γ] (g : γ → List (Seen F)) {K : ℕ}, 1 ≤ K → (∀ p, number (g p) = (fun _ => (K : ℂ)) ∨ number (g p) = 0) → (∃ p, number (g p) = fun _ => (K : ℂ)) →
      ∃ N : ℕ, Together eps T N (k * K) fun q : γ × Fin n => thenAll (turned each (g q.1)) (S q.2) := fun {γ} _ g {K} hK tw ⟨p, hp⟩ => by
    refine ⟨(Finset.univ.filter fun p => number (g p) = fun _ => (K : ℂ)).card, together_of_many (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩) (Nat.mul_pos hk hK) _ ?_⟩
    rw [Fintype.sum_prod_type]
    have : ∀ y, ∑ r, (mat (thenAll (turned each (g y)) (S r)))ᴴ * mat (thenAll (turned each (g y)) (S r)) = if number (g y) = (fun _ => (K : ℂ)) then (((k * K : ℕ) : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) else 0 := fun y => by
      split
      · rename_i hy
        simp only [turned_then_which each hS hy, single_square, ← Finset.smul_sum, singles_sum]
        congr 1; rw [Complex.star_def, Complex.conj_natCast, sq]
      · rename_i hy
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [mat_thenAll, mat_turned, (tw y).resolve_left hy, show diagonal (0 : Fin n → ℂ) = 0 from diagonal_zero, Matrix.mul_zero, Matrix.mul_zero]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  obtain ⟨N, hN⟩ := ask b' hC' two' ⟨p₀', one'⟩
  obtain ⟨N', hN'⟩ := ask b hC two ⟨p₀, one⟩
  rw [total_next w hb fun _ => hN, total_next w hb' fun _ => hN']
  let e : (Σ _ : β, β' × Fin n) ≃ (Σ _ : β', β × Fin n) := ⟨fun p => ⟨p.2.1, (p.1, p.2.2)⟩, fun p => ⟨p.2.1, (p.1, p.2.2)⟩, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ (w.close _ _ e _ _ (arises_next he hb fun _ => hN) (arises_next he hb' fun _ => hN') fun p => either_turned each _ _ _)

/-- `t` times the shares is a weight -/
theorem so_many_times (he : 0 < eps) {t : ℝ} (ht : 0 ≤ t) (same : ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o, φ ι a o = t * theShare ι a o) : Weight eps T φ where
  pos ι _ a h o := by rw [same ι a h]; exact mul_nonneg ht (shares_pos he ι a h o)
  close ι κ _ _ e a a' h h' c o := by rw [same ι a h, same κ a' h', shares_close ι κ e a a' h h' c o]
  next ι κ _ _ a E N L h hE o := by
    simp only [same _ _ (arises_next he h hE)]
    rw [same ι a h, shares_next he ι κ a E N L h hE o, Finset.mul_sum]

/-- **What a weight is, exactly.** In any context of the class that can turn each ring by itself, the weights are the shares of whole bills times one number, the same for every trial there is; and that is all of them -/
theorem what_a_weight_is (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) :
    Weight eps T φ ↔ ∃ t : ℝ, 0 ≤ t ∧ ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o, φ ι a o = t * theShare ι a o := by
  refine ⟨fun w => ?_, fun ⟨t, ht, same⟩ => so_many_times he ht same⟩
  by_cases some : ∃ (ι : Type) (_ : Fintype ι) (a : ι → List (Seen F)), Arises eps T a
  · obtain ⟨ι₀, _, a₀, h₀⟩ := some
    exact ⟨∑ o, φ ι₀ a₀ o, Finset.sum_nonneg fun o _ => w.pos ι₀ a₀ h₀ o, fun ι _ a h o => by rw [every_weight_is_in_proportion he hn each i w.even h, all_trials_weigh_as_much he hn each i w h h₀]⟩
  · exact ⟨0, le_rfl, fun ι _ a h => absurd ⟨ι, _, a, h⟩ some⟩

/-- **It can be nothing else.** A how often is the share of whole bills, on every trial and for every answer; and that is one -/
theorem it_can_be_nothing_else (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) :
    IsHowOften eps T φ ↔ ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o, φ ι a o = theShare ι a o := by
  refine ⟨fun q ι _ a h o => by rw [every_weight_is_in_proportion he hn each i q.toWeight.even h, q.one ι a h, one_mul], fun same => ⟨so_many_times he zero_le_one fun ι _ a h o => by rw [same ι a h, one_mul], fun ι _ a h => ?_⟩⟩
  simp only [same ι a h]; exact shares_one he ι a h

/-- **And one trial at a time is enough.** The close is only needed inside each trial: that two answers of it that close on the same readings come equally often -/
theorem one_trial_at_a_time (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) :
    (Pos eps T φ ∧ Alike eps T φ ∧ Next eps T φ ∧ One eps T φ) ↔ ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen F)), Arises eps T a → ∀ o, φ ι a o = theShare ι a o := by
  refine ⟨fun ⟨p, k, x, one⟩ ι _ a h o => by rw [every_weight_is_in_proportion he hn each i ⟨p, k, x⟩ h, one ι a h, one_mul], fun same => ?_⟩
  have q := (it_can_be_nothing_else he hn each i).2 same
  exact ⟨q.pos, q.toWeight.even.alike, q.next, q.one⟩

/-- **That an answer comes at all does not follow.** Nought for every answer is a weight too -/
theorem nothing_need_come (he : 0 < eps) : Weight eps T fun (ι : Type) (_ : ι → List (Seen F)) (_ : ι) => (0 : ℝ) := so_many_times he le_rfl fun ι _ a _ o => by rw [zero_mul]

/-- **On the questions of the class.** Ask any number of questions together, each of any number of branches. The how oftens of a question's branches add to its share, as the earlier pages have it -/
theorem of_a_question (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (q : IsHowOften eps T φ) {κ : Type} [Fintype κ] {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : κ → List (List (Own F)))
    (all : ∀ G : State F, ∑ o, shareOf eps T N L (E o) G.1 = 1) (P : List (Seen F)) (hP : number P ≠ 0) (o : κ) :
    ∑ j : Fin (E o).length, φ (Σ o, Fin (E o).length) (fun p => after ((E p.1).get p.2) P) ⟨o, j⟩ = shareOf eps T N L (E o) [P] := by
  have sh : ∀ (P : List (Seen F)) (o : κ), shareOf eps T N L (E o) [P] = (∑ j : Fin (E o).length, eps * size (number (after ((E o).get j) P))) / (N * (eps * ((L : ℝ) ^ 2 * size (number P)))) := fun P o => by
    simp only [shareOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, own_is_size, still_size]
    congr 1
    conv_lhs => rw [← List.ofFn_get (E o), List.map_ofFn, List.sum_ofFn]
    rfl
  have l : (0 : ℝ) < L := by exact_mod_cast hL
  have l' : (0 : ℝ) < N := by exact_mod_cast hN
  have tot : ∀ P : List (Seen F), ∑ p : (Σ o, Fin (E o).length), size (number (after ((E p.1).get p.2) P)) = N * (L : ℝ) ^ 2 * size (number P) := fun P => by
    by_cases hP : number P = 0
    · rw [hP, Finset.sum_eq_zero fun p _ => by rw [number_mat, hP, mulVec_zero]; simp [size]]; simp [size]
    · have a := all ⟨[P], P, List.mem_singleton_self _, hP⟩
      have z := size_pos hP
      simp only [sh] at a
      rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)] at a
      simp only [← Finset.mul_sum] at a
      rw [Fintype.sum_sigma]
      exact mul_left_cancel₀ he.ne' (a.trans (by ring))
  have h : Arises eps T fun p : (Σ o, Fin (E o).length) => after ((E p.1).get p.2) P := ⟨P, N, L, fun p => (E p.1).get p.2, hP, of_sizes hN hL tot, fun _ => rfl⟩
  have z := size_pos hP
  simp only [(it_can_be_nothing_else he hn each i).1 q _ _ h, the_share_is]
  rw [tot, sh, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp

theorem each_ring_turned (all : ∀ w : List (RMove n), Has F (ract w)) (r : Fin n) : Has F (D r) := by
  have := all [.knock r]; rwa [show ract [RMove.knock r] = D r * 1 from rfl, Matrix.mul_one] at this

/-- **Of the drawn example.** On its rings, however many, a how often is the share of whole bills and nothing else -/
theorem of_the_drawn_example (n : ℕ) (hn : 0 < n) (he : 0 < eps) (T : Tests' (DrawnOccupant.onTheData n)) (φ : (ι : Type) → (ι → List (Seen (DrawnOccupant.onTheData n))) → ι → ℝ) :
    IsHowOften eps T φ ↔ ∀ (ι : Type) [Fintype ι] (a : ι → List (Seen (DrawnOccupant.onTheData n))), Arises eps T a → ∀ o, φ ι a o = theShare ι a o :=
  it_can_be_nothing_else he hn (each_ring_turned fun w => own_of (APFSib.StandsFor.every_run_is_the_examples_own w)) (APFSib.ItsOwnStates.the_drawn_example_is_in_it n hn)

section bell

variable {m : ℕ} {A : Context m} {C : Context (m * n)} (b : Both A F C) {TA : Tests' A} {Uo : Tests' C}

include b in
theorem comes_is (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) (hC : InClass C) (each : ∀ r, Has C (D r)) {φ : (ι : Type) → (ι → List (Seen C)) → ι → ℝ} (q : IsHowOften eps Uo φ)
    (P : List (Seen C)) (hP : number P ≠ 0) (s : TwoAnswers eps TA) (s' : TwoAnswers eps T) (o : Bool × Bool) : comes b φ P s s' o = joint b Uo s s' o.1 o.2 [P] := by
  refine of_a_question he (Nat.mul_pos hm hn) each hC q (Nat.mul_pos s.hN s'.hN) (Nat.mul_pos s.hL s'.hL) (fun o : Bool × Bool => eventTogether b (s.runs o.1) (s'.runs o.2)) (fun G => ?_) P hP o
  have j : ∀ o : Bool × Bool, shareOf eps Uo (s.N * s'.N) (s.L * s'.L) (eventTogether b (s.runs o.1) (s'.runs o.2)) G.1 = (densityOf G.1 * (inFirst n (s.eff o.1) * inSecond m (s'.eff o.2))).trace.re := fun o => joint_is b he Uo s s' o.1 o.2 G
  simp only [j]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have f : ∑ o, inFirst n (s.eff o) = 1 := by
    rw [Fintype.sum_bool, ← map_add, effs_are_all hm a he s, map_one]
  have g : ∑ o, inSecond m (s'.eff o) = 1 := by
    rw [Fintype.sum_bool, ← map_add, effs_are_all hn c he s', map_one]
  rw [g, Matrix.mul_one, f, Matrix.mul_one]
  show (rho (State.kept G).1).trace.re = 1
  rw [rho_trace, Complex.one_re]

end bell

/-- **The Bell test, in how oftens.** Two members of one drawn context can be asked so that any how often there is scores 14/5. Nothing is asked about shares -/
theorem the_bell_test_in_how_oftens (he : 0 < eps) {A F : Context 2} {C : Context (2 * 2)} (allA : ∀ w : List (RMove 2), Has A (ract w)) (allF : ∀ w : List (RMove 2), Has F (ract w)) (allC : ∀ w : List (RMove (2 * 2)), Has C (ract w))
    (a : InClass A) (c : InClass F) (hC : InClass C) (T : Tests' A) (T' : Tests' F) (Uo : Tests' C) :
    ∃ (b : Both A F C) (P : List (Seen C)) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T'), P.length = 2 ∧ number P ≠ 0 ∧ ∀ φ, IsHowOften eps Uo φ →
      alikeLess b φ P s₀ s₀' + alikeLess b φ P s₀ s₁' + alikeLess b φ P s₁ s₀' - alikeLess b φ P s₁ s₁' = 14 / 5 := by
  have b := with_every_hold_it_has_both A F allC
  obtain ⟨G, l1, l2, s₀, s₁, more⟩ := the_bell_test b allA allF a he T T' Uo
  obtain ⟨s₀', s₁', e⟩ := more 3 4 5 (by norm_num) (by norm_num)
  obtain ⟨P, hP⟩ := List.length_eq_one_iff.1 l1
  have nP : number P ≠ 0 := by
    obtain ⟨Q, hQ, nQ⟩ := G.2; rw [hP, List.mem_singleton] at hQ; exact hQ ▸ nQ
  refine ⟨b, P, s₀, s₁, s₀', s₁', l2 P (by rw [hP]; exact List.mem_singleton_self _), nP, fun φ q => ?_⟩
  have al : ∀ (s : TwoAnswers eps T) (s' : TwoAnswers eps T'), alikeLess b φ P s s' = agree b Uo s s' [P] := fun s s' => by
    simp only [alikeLess, agree, comes_is b two_pos two_pos a c he hC (each_ring_turned allC) q P nP]
  rw [al, al, al, al]
  rw [bell, hP] at e
  rw [e]; norm_num

theorem all_marked {o : Outs n} (h : o = fun _ => true) (i : Fin n) : phases o i = -1 := by subst h; simp [phases, ph]

theorem a_start (F : Context n) (hn : 0 < n) : ∃ x : Seen F, number [x] ≠ 0 := by
  obtain ⟨x, hx⟩ := F.every fun _ => true
  let y : Seen F := ⟨x, all_marked_is_tested hx⟩
  refine ⟨y, fun h => ?_⟩
  have := congrFun h ⟨0, hn⟩
  rw [number_cons, number_nil, add_zero, all_marked (show y.reads = _ from hx)] at this
  exact one_ne_zero (neg_eq_zero.1 this)

/-- **6. The readings at the close do not settle which answer comes.** There is a trial of two answers where any how often gives each one half -/
theorem not_settled (he : 0 < eps) (hn : 0 < n) (each : ∀ r, Has F (D r)) (i : InClass F) (T : Tests' F) : ∃ a : Bool → List (Seen F), Arises eps T a ∧ a true = a false ∧ ∀ φ, IsHowOften eps T φ → ∀ o, φ Bool a o = 1 / 2 := by
  obtain ⟨x, hx⟩ := a_start F hn
  obtain ⟨k, hk, had⟩ := merged hn i
  obtain ⟨S, hS⟩ := had (diagonal fun _ => (⟨1, 1⟩ : GaussianInt))
  have g : GaussianInt.toComplex ⟨1, 1⟩ = 1 + Complex.I := by rw [GaussianInt.toComplex_def]; simp
  have hS' : mat S = ((k : ℂ) * (1 + Complex.I)) • 1 := by
    rw [hS, mul_smul]; congr 1; ext a b
    rw [map_apply, Matrix.smul_apply, one_apply, diagonal_apply]; split
    · rw [g]; simp
    · simp
  have t : Together eps T 1 (2 * k) fun _ : Bool => S := by
    refine together_of (by omega) _ ?_
    rw [Fintype.sum_bool, hS', conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul, ← add_smul]
    congr 1
    rw [Complex.star_def, map_mul, map_add, map_one, Complex.conj_natCast, Complex.conj_I]; push_cast
    linear_combination (-2 * (k : ℂ) ^ 2) * Complex.I_sq
  have h : Arises eps T fun _ : Bool => after S [x] := ⟨[x], 1, 2 * k, fun _ => S, hx, t, fun _ => rfl⟩
  refine ⟨_, h, rfl, fun φ q o => ?_⟩
  have s := some_is_live he h
  rw [Fintype.sum_bool] at s
  rw [(it_can_be_nothing_else he hn each i).1 q _ _ h, the_share_is, Fintype.sum_bool]
  rw [div_eq_div_iff s.ne' two_ne_zero]; ring

/-- **7. The next is needed.** Every answer the same: it is not less than nought, adds to one and goes by the close, and it is not the share -/
theorem the_next_is_needed (he : 0 < eps) (hn : 0 < n) (T : Tests' F) : ∃ φ, Pos eps T φ ∧ One eps T φ ∧ Close eps T φ ∧ ∃ a : Bool → List (Seen F), Arises eps T a ∧ φ Bool a true ≠ theShare Bool a true := by
  obtain ⟨x, hx⟩ := a_start F hn
  refine ⟨fun ι _ _ => 1 / (Nat.card ι : ℝ), fun ι _ a h o => by positivity, fun ι _ a h => ?_, fun ι κ _ _ e a a' _ _ _ o => by show 1 / (Nat.card ι : ℝ) = 1 / (Nat.card κ : ℝ); rw [Nat.card_congr e], fun o => if o then [x] else [], ?_, ?_⟩
  · have ne : Nonempty ι := by
      by_contra em
      exact absurd (some_is_live he h) (by rw [Finset.sum_eq_zero fun o _ => absurd ⟨o⟩ em]; exact lt_irrefl _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · refine ⟨[x], 1, 1, fun o => if o then [nothing] else [], hx, ⟨le_rfl, le_rfl, fun P => ?_⟩, fun o => ?_⟩
    · rw [Fintype.sum_bool]; simp [own_is_size, after, number_nil, size]
    · cases o
      · rfl
      · simp only [if_true]; rfl
  · have z := size_pos hx
    rw [the_share_is, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, number_nil, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [show size (0 : Fin n → ℂ) = 0 by simp [size], add_zero, div_self z.ne']; norm_num

theorem unseen_has_every_hold (w : List (RMove 2)) : Has withAPartUnseen (ract w) := by
  have hold : IsHold withAPartUnseen (withAPartUnseen.run [w]) := by
    obtain ⟨H, hH⟩ := DrawnOccupant.a_word_is_one_hold w
    exact what_rearranges_is_a_hold _ H fun x => hH x.1
  refine ⟨⟨[w], hold⟩, one_matrix (F := withAPartUnseen) fun x => ?_⟩
  rw [← Own.does]; rfl

theorem unseen_is_in_the_class : InClass withAPartUnseen := by
  have mem : ∀ w : List (RMove 2), ∃ w' ∈ holdsIn withAPartUnseen, ract w' = ract w := fun w => by
    obtain ⟨u, hu⟩ := unseen_has_every_hold w; exact ⟨_, u.word_mem, hu⟩
  refine ⟨?_, fun K hK => goes_with_every_run fun w => ?_⟩
  · obtain ⟨w, hw⟩ := APFSib.StandsFor.some_run_is_the_common_knock (n := 2) two_pos
    obtain ⟨w', h', e⟩ := mem w; exact ⟨w', h', e.trans hw⟩
  · obtain ⟨w', h', e⟩ := mem w; rw [← e]; exact hK _ h'

theorem no_run_changes_it (u : Own withAPartUnseen) (x : Seen withAPartUnseen) : (Seen.go u x).1.2 = x.1.2 := by
  have : ∀ (l : List withAPartUnseen.Step) (x : withAPartUnseen.X), (withAPartUnseen.run l x).2 = x.2 := fun l => by
    induction l with
    | nil => intro x; rfl
    | cons s l ih => intro x; exact (ih _).trans rfl
  exact this u.steps x.1

theorem so_after (S : List (Own withAPartUnseen)) (P : List (Seen withAPartUnseen)) : so (after S P) = after S (so P) := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    rw [show after (u :: S) P = P.map (Seen.go u) ++ after S P by simp [after], show after (u :: S) (so P) = (so P).map (Seen.go u) ++ after S (so P) by simp [after], ← ih, so, so, so, List.filter_append, List.filter_map]
    congr 3; funext x; exact no_run_changes_it u x

/-- **8. The close is needed.** Where a part is there that the readings do not show, a rule can go by it: it is not less than nought, adds to one and is not changed by what is asked next, and it is not the share -/
theorem the_close_is_needed (he : 0 < eps) (T : Tests' withAPartUnseen) : ∃ φ, Pos eps T φ ∧ One eps T φ ∧ Next eps T φ ∧ ∃ (ι : Type) (_ : Fintype ι) (a : ι → List (Seen withAPartUnseen)) (o : ι), Arises eps T a ∧ φ ι a o ≠ theShare ι a o := by
  classical
  let f : List (Seen withAPartUnseen) → ℝ := fun P => size (number (so P))
  have f0 : ∀ P, 0 ≤ f P := fun P => size_nonneg _
  let φ : (ι : Type) → (ι → List (Seen withAPartUnseen)) → ι → ℝ := fun ι a o => if ∑ᶠ o, f (a o) = 0 then theShare ι a o else f (a o) / ∑ᶠ o, f (a o)
  have grows : ∀ (κ : Type) [Fintype κ] (E : κ → List (Own withAPartUnseen)) (N L : ℕ), Together eps T N L E → ∀ P, ∑ j, f (after (E j) P) = N * (L : ℝ) ^ 2 * f P := fun κ _ E N L h P => by
    simp only [f, so_after]; exact together_sizes he h _
  refine ⟨φ, fun ι _ a h o => ?_, fun ι _ a h => ?_, fun ι κ _ _ a E N L h hE o => ?_, ?_⟩
  · simp only [φ, finsum_eq_sum_of_fintype]; split
    · exact shares_pos he ι a h o
    · exact div_nonneg (f0 _) (Finset.sum_nonneg fun _ _ => f0 _)
  · simp only [φ, finsum_eq_sum_of_fintype]; split
    · exact shares_one he ι a h
    · rw [← Finset.sum_div, div_self ‹_›]
  · have l : (0 : ℝ) < L := by exact_mod_cast (hE o).2.1
    have l' : (0 : ℝ) < N := by exact_mod_cast (hE o).1
    have s : ∑ p : (Σ o, κ o), f (after (E p.1 p.2) (a p.1)) = N * (L : ℝ) ^ 2 * ∑ o, f (a o) := by
      rw [Fintype.sum_sigma]; simp only [fun o => grows (κ o) (E o) N L (hE o)]; rw [← Finset.mul_sum]
    simp only [φ, finsum_eq_sum_of_fintype]
    by_cases z : ∑ o, f (a o) = 0
    · rw [if_pos z]; simp only [s, z, mul_zero, if_true]; exact shares_next he ι κ a E N L h hE o
    · have nz : (N : ℝ) * (L : ℝ) ^ 2 * ∑ o, f (a o) ≠ 0 := mul_ne_zero (by positivity) z
      rw [if_neg z]; simp only [s, if_neg nz]; rw [← s]; exact next_of f grows a E hE o
  · let x : Seen withAPartUnseen := ⟨(fun _ => true, true), all_marked_is_tested rfl⟩
    obtain ⟨u, hu⟩ := unseen_has_every_hold [.knock 1, .knock 1]
    let y : Seen withAPartUnseen := Seen.go u ⟨(fun _ => true, false), all_marked_is_tested rfl⟩
    obtain ⟨k, S, hk, hS⟩ := which_ring two_pos unseen_is_in_the_class
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have t : Together eps T 1 k S := by
      refine together_of hk _ ?_
      simp only [hS, single_square, ← Finset.smul_sum, singles_sum]; congr 1; rw [Complex.star_def, Complex.conj_natCast, sq]
    have px : phases x.reads = fun _ => -1 := funext fun i => all_marked rfl i
    have py : phases y.reads = fun i => if i = 0 then -1 else 1 := by
      rw [show y.reads = _ from go_reads u _, a_run_does_what_its_matrix_does, hu, show phases (Seen.reads (F := withAPartUnseen) ⟨(fun _ => true, false), all_marked_is_tested rfl⟩) = fun _ => -1 from funext fun i => all_marked rfl i]
      rw [show ract [RMove.knock (1 : Fin 2), .knock 1] = D 1 * (D 1 * 1) from rfl, Matrix.mul_one, ← mulVec_mulVec]
      funext i; simp only [D, mulVec_diagonal]
      fin_cases i
      · simp
      · simp
    have ex : ∀ (r : Fin 2) (v : Fin 2 → ℂ), size (((k : ℂ) • single r r 1) *ᵥ v) = (k : ℝ) ^ 2 * Complex.normSq (v r) := fun r v => by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, smul_mulVec, size_smul, size_is_a_sum]
      congr 1; fin_cases r <;> simp [Fin.sum_univ_two, mulVec, dotProduct, single_apply]
    have only : so [x, y] = [x] := by
      have hy : y.1.2 = false := no_run_changes_it u _
      simp [so, hy, x]
    have fr : ∀ r, f (after (S r) [x, y]) = (k : ℝ) ^ 2 := fun r => by
      simp only [f]; rw [so_after, only, number_mat, hS, ex, number_cons, number_nil, add_zero, px]; simp
    have nxy : number [x, y] = fun i => if i = 0 then -2 else 0 := by
      rw [number_cons, number_cons, number_nil, add_zero, px, py]; funext i; fin_cases i <;> simp; norm_num
    have h : Arises eps T fun r : Fin 2 => after (S r) [x, y] := ⟨[x, y], 1, k, S, fun h => by have := congrFun (nxy.symm.trans h) 0; simp at this, t, fun _ => rfl⟩
    refine ⟨Fin 2, inferInstance, _, 0, h, ?_⟩
    simp only [φ, finsum_eq_sum_of_fintype, Fin.sum_univ_two, fr, the_share_is, number_mat, hS, ex, nxy]
    rw [if_neg (by positivity)]
    simp only [if_true, one_ne_zero, if_false, map_zero, mul_zero, add_zero]
    have k2 : (k : ℝ) ^ 2 ≠ 0 := by positivity
    have c4 : (k : ℝ) ^ 2 * Complex.normSq (-2) ≠ 0 := mul_ne_zero k2 (by simp [Complex.normSq_neg])
    rw [div_self c4]
    intro e
    rw [div_eq_one_iff_eq (by positivity)] at e
    have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    linarith

end APFSib.ItsOwnStates.WhatItHasToBe
