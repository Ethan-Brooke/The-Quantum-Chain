/-
name: APFSib_A_Bell_CHSH_comparison_of_whole_bill_shares_where_two_members_of_one_context_score_fourteen_fifths_and_no_list_of_answers_settled_beforehand_has_the_four_agreements
title: A Bell CHSH comparison of whole bill shares where two members of one context score fourteen fifths and no list of answers settled beforehand has the four agreements
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For whole numbers with a a + b b = c c the score is 2 (a + b) / c, and for 3, 4 and 5 it is 14/5. It comes as near to twice the root of two as one likes. On families kept apart, each a state of the one member beside a state of the other, no score is more than 2.
 Proved here: agree_on_a_pair, leaning_small, pairs_score_two_at_most, merged_app, merged_same, nothing_is_one, such_a_question, on_a_family, the_score, next_to_each_other, as_near_as_one_likes, the_bell_test, not_settled_beforehand, with_every_hold_it_has_both, there_are_such.
note: Sib 704, passed by Auditor 341 and 350 as a Bell-CHSH comparison of whole-bill shares. The limits are hers. The two are members of one context, and nothing is said of two laboratories. The specified two pairs kept apart score 8/5. Each launch has one bill, and gives no answer, yes or no, on either side. To read the shares as chances takes a further rule, which is not here. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AQuestionOfTwoAnswersPutToOneMemberAndPairsOfStatesKeptApartAndTwoPairsMergedAsOneFamily
import Theorems.Thm_APFSib_On_every_state_the_pair_can_test_no_score_of_four_agreements_is_more_than_twice_the_root_of_two_and_what_one_member_is_asked_makes_no_difference_to_the_shares_of_the_other
import Definitions.Def_APFSib_QuestionsOfTwoAnswersOnTwoMembersAndTheirAgreementAndTheScoreOfFourAgreements

set_option autoImplicit false

namespace APFSib.ItsOwnStates.Bell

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

open APFSib.ItsOwnStates.BranchTag

variable {m n : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

/-- on a state of each, the agreement is the product of the leanings -/
theorem agree_on_a_pair (b : Both A F C) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (G : State A) (H : State F) :
    agree b Uo s s' (stateOfBoth b a G H).1 = (shareOf eps T s.N s.L (s.runs true) G.1 - shareOf eps T s.N s.L (s.runs false) G.1) * (shareOf eps T' s'.N s'.L (s'.runs true) H.1 - shareOf eps T' s'.N s'.L (s'.runs false) H.1) := by
  have h : ∀ o o', joint b Uo s s' o o' (stateOfBoth b a G H).1 = shareOf eps T s.N s.L (s.runs o) G.1 * shareOf eps T' s'.N s'.L (s'.runs o') H.1 := fun o o' =>
    shares_multiply b a c hm hn he T T' Uo (s.ask he o) (s'.ask he o') G H
  rw [agree, h, h, h, h]; ring

theorem leaning_small (he : 0 < eps) {T : Tests' F} (s : TwoAnswers eps T) (G : State F) : |shareOf eps T s.N s.L (s.runs true) G.1 - shareOf eps T s.N s.L (s.runs false) G.1| ≤ 1 := by
  have h := s.all G; have p := share_pos he s true G; have q := share_pos he s false G
  simp only [TwoAnswers.runs, if_true, Bool.false_eq_true, if_false] at *
  rw [abs_le]; constructor <;> linarith

/-- **3. Pairs kept apart score two at most,** whatever two questions each member is asked -/
theorem pairs_score_two_at_most (b : Both A F C) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T')
    (l : List (State A × State F)) (hl : l ≠ []) : |bell b Uo s₀ s₁ s₀' s₁' (pairsApart b a l)| ≤ 2 := by
  set M := inFirst n s₀.lean * inSecond m s₀'.lean + inFirst n s₀.lean * inSecond m s₁'.lean + inFirst n s₁.lean * inSecond m s₀'.lean - inFirst n s₁.lean * inSecond m s₁'.lean with hM
  have by_outer : ∀ G : State C, (densityOf G.1 * M).trace.re = (outerOf (readsOf G.1) * M).trace.re / (outerOf (readsOf G.1)).trace.re := fun G => by
    rw [densityOf, rho, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
  have one : ∀ p : State A × State F, |(outerOf (readsOf (stateOfBoth b a p.1 p.2).1) * M).trace.re| ≤ 2 * (outerOf (readsOf (stateOfBoth b a p.1 p.2).1)).trace.re := fun p => by
    have big := outerOf_big (stateOfBoth b a p.1 p.2).kept.2
    change 0 < (outerOf (readsOf (stateOfBoth b a p.1 p.2).1)).trace.re at big
    have h : |bell b Uo s₀ s₁ s₀' s₁' (stateOfBoth b a p.1 p.2).1| ≤ 2 := by
      rw [bell, agree_on_a_pair b hm hn a c he, agree_on_a_pair b hm hn a c he, agree_on_a_pair b hm hn a c he, agree_on_a_pair b hm hn a c he]
      exact four_numbers (leaning_small he s₀ _) (leaning_small he s₁ _) (leaning_small he s₀' _) (leaning_small he s₁' _)
    rw [bell_is b he, ← hM, by_outer, abs_div, abs_of_pos big, div_le_iff₀ big] at h; exact h
  have sum : ∀ l : List (State A × State F), |(outerOf (readsOf (pairsApart b a l)) * M).trace.re| ≤ 2 * (outerOf (readsOf (pairsApart b a l))).trace.re := fun l => by
    induction l with
    | nil => simp [pairsApart, readsOf, outerOf]
    | cons p l ih =>
      have e : outerOf (readsOf (pairsApart b a (p :: l))) = outerOf (readsOf (stateOfBoth b a p.1 p.2).1) + outerOf (readsOf (pairsApart b a l)) := by
        rw [← outerOf_append]; simp [pairsApart, readsOf]
      rw [e, Matrix.add_mul, trace_add, trace_add, Complex.add_re, Complex.add_re]
      exact (abs_add_le _ _).trans (by linarith [one p, ih])
  have st : ∃ P ∈ pairsApart b a l, number P ≠ 0 := by
    obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨P, hP, h⟩ := (stateOfBoth b a p.1 p.2).2
    exact ⟨P, List.mem_flatMap.2 ⟨p, by simp, hP⟩, h⟩
  let G : State C := ⟨pairsApart b a l, st⟩
  have big := outerOf_big G.kept.2
  change 0 < (outerOf (readsOf (pairsApart b a l))).trace.re at big
  rw [show pairsApart b a l = G.1 from rfl, bell_is b he, ← hM, by_outer, abs_div, abs_of_pos big, div_le_iff₀ big]
  exact sum l

theorem merged_app (S S' : List (Own F)) : runNum (words (S ++ S')) = runNum (words S) + runNum (words S') := by simp [words, runNum]

theorem merged_same (k : ℕ) (u : Own F) : runNum (words (List.replicate k u)) = (k : ℂ) • ract u.word := by
  rw [runNum, words, List.map_replicate, List.map_replicate, List.sum_replicate, Nat.cast_smul_eq_nsmul]

theorem nothing_is_one : ract (nothing : Own F).word = 1 := by
  have := nothing_num (F := F) 1
  rw [List.replicate_one, reference_num] at this
  simpa [words, runNum] using this

/-- **There is a question of two answers for every three whole numbers with `a a + b b = c c`.** Each answer is one branch, against one reference of `2 c` times nothing. The branch merges `c` times nothing,
`a` times a half turn of one ring, and `b` times the exchange of the two rings, turned half over for the one answer or the other -/
theorem such_a_question {F : Context 2} (all : ∀ w : List (RMove 2), Has F (ract w)) (he : 0 < eps) (T : Tests' F) (a b c : ℕ) (hc : 1 ≤ c) (h : a * a + b * b = c * c) (over : Bool) :
    ∃ s : TwoAnswers eps T, s.lean = slant a b c over := by
  obtain ⟨z₁, hz₁⟩ := all (halfTurns [1])
  obtain ⟨z₀, hz₀⟩ := all (halfTurns [0])
  obtain ⟨x₁, hx₁⟩ := all [.exch (Equiv.swap 0 1)]
  obtain ⟨x₀, hx₀⟩ := all (halfTurns [0, 1] ++ [.exch (Equiv.swap 0 1)])
  have of_do : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ), (∀ v, M *ᵥ v = N *ᵥ v) → M = N := fun M N h => by
    ext i j; have := congrFun (h (Pi.single j 1)) i; simpa using this
  have ex : ract [RMove.exch (Equiv.swap (0 : Fin 2) 1)] = !![(0 : ℂ), 1; 1, 0] := by
    simp only [ract, rmat, Matrix.mul_one, P]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have e1 : ract z₁.word = !![(1 : ℂ), 0; 0, -1] := by
    rw [hz₁]; refine of_do _ _ fun v => ?_
    rw [halfTurns_do _ (by simp)]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e0 : ract z₀.word = !![(-1 : ℂ), 0; 0, 1] := by
    rw [hz₀]; refine of_do _ _ fun v => ?_
    rw [halfTurns_do _ (by simp)]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have f1 : ract x₁.word = !![(0 : ℂ), 1; 1, 0] := by rw [hx₁, ex]
  have f0 : ract x₀.word = !![(0 : ℂ), -1; -1, 0] := by
    rw [hx₀, ract_app, ex]; refine of_do _ _ fun v => ?_
    rw [← mulVec_mulVec, halfTurns_do _ (by simp)]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let br : Own F → Own F → List (Own F) := fun z x => List.replicate c nothing ++ (List.replicate a z ++ List.replicate b x)
  have num : ∀ z x : Own F, runNum (words (br z x)) = (c : ℂ) • 1 + ((a : ℂ) • ract z.word + (b : ℂ) • ract x.word) := fun z x => by
    rw [merged_app, merged_app, merged_same, merged_same, merged_same, nothing_is_one]
  have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have sq : (a : ℂ) * a + b * b = c * c := by exact_mod_cast h
  have eff : ∀ z x : Own F, backOf 1 (2 * c) (([br z x] : List (List (Own F))).map words) = (4 * (c : ℂ) ^ 2)⁻¹ • ((runNum (words (br z x)))ᴴ * runNum (words (br z x))) := fun z x => by
    rw [backOf]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1; push_cast; field_simp; ring
  let y : Bool → Own F := fun o => if o then x₁ else x₀
  have hy : ∀ o, ract (y o).word = !![(0 : ℂ), if o then 1 else -1; if o then 1 else -1, 0] := fun o => by cases o <;> simp [y, f1, f0]
  have sum : backOf 1 (2 * c) (([br z₁ (y (!over))] : List (List (Own F))).map words) + backOf 1 (2 * c) (([br z₀ (y over)] : List (List (Own F))).map words) = 1 := by
    rw [eff, eff, num, num, e1, e0, hy, hy]
    ext i j
    cases over <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> first | ring1 | linear_combination (2 : ℂ) * sq
  have diff : backOf 1 (2 * c) (([br z₁ (y (!over))] : List (List (Own F))).map words) - backOf 1 (2 * c) (([br z₀ (y over)] : List (List (Own F))).map words) = slant a b c over := by
    rw [eff, eff, num, num, e1, e0, hy, hy, slant]
    ext i j
    cases over <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring1
  refine ⟨⟨1, 2 * c, [br z₁ (y (!over))], [br z₀ (y over)], le_rfl, by omega, fun G => ?_⟩, ?_⟩
  · rw [share_is he T le_rfl (by omega), share_is he T le_rfl (by omega), ← Complex.add_re, ← trace_add, ← Matrix.mul_add, sum, Matrix.mul_one, show (densityOf G.1).trace = 1 from rho_trace G.kept, Complex.one_re]
  · rw [TwoAnswers.lean, TwoAnswers.eff, TwoAnswers.eff]; simpa [TwoAnswers.runs] using diff

/-- what a question of both comes to, on one family -/
theorem on_a_family (G : State C) (P : List (Seen C)) (hG : G.1 = [P]) (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) : (densityOf G.1 * M).trace.re = (star (number P) ⬝ᵥ M *ᵥ number P).re / size (number P) := by
  rw [hG, densityOf, rho, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
  have e : outerOf (readsOf [P]) = vecMulVec (number P) (star (number P)) := by simp [outerOf, readsOf, number]
  rw [e, trace_vecMulVec, trace_against, size, dotProduct_comm]

theorem the_score {A F : Context 2} {C : Context (2 * 2)} (b : Both A F C) (a : InClass A) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C)
    {x x' : Seen A} {y y' : Seen F} (hx : x.reads = fun _ => true) (hy : y.reads = fun _ => true) (hx' : x'.reads = turnedOver) (hy' : y'.reads = turnedOver)
    {p q r : ℕ} {s₀ s₁ : TwoAnswers eps T} {s₀' s₁' : TwoAnswers eps T'} (h₀ : s₀.lean = slant 1 0 1 false) (h₁ : s₁.lean = slant 0 1 1 false) (h₀' : s₀'.lean = slant p q r false) (h₁' : s₁'.lean = slant p q r true) :
    bell b Uo s₀ s₁ s₀' s₁' [twoPairs b a x x' y y'] = 2 * (p + q) / r := by
  have at_ : ∀ i j, number (twoPairs b a x x' y y') (ringAt (i, j)) = if i = j then 2 else 0 := fun i j => by
    rw [twoPairs, number_cons, number_cons, number_nil, add_zero, Pi.add_apply, pairState_reads, pairState_reads, a_pair_reads_the_product, a_pair_reads_the_product, hx, hy, hx', hy']
    fin_cases i <;> fin_cases j <;> simp [phases, ph, turnedOver] <;> norm_num
  have ne : number (twoPairs b a x x' y y') ≠ 0 := fun h => by have := congrFun h (ringAt (0, 0)); rw [at_] at this; simp at this
  let G : State C := ⟨[twoPairs b a x x' y y'], _, by simp, ne⟩
  have sz : size (number (twoPairs b a x x' y y')) = 8 := by
    rw [size, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
    simp only [Pi.star_apply, at_, Fin.sum_univ_two]; norm_num
  have go : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, (densityOf G.1 * (inFirst 2 X * inSecond 2 Y)).trace.re = ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1) / 2).re := fun X Y => by
    rw [on_a_family G _ rfl, sz, show inFirst 2 X * inSecond 2 Y = (X ⊗ₖ Y).submatrix ringAt.symm ringAt.symm from both_eq X Y]
    have : star (number (twoPairs b a x x' y y')) ⬝ᵥ (X ⊗ₖ Y).submatrix ringAt.symm ringAt.symm *ᵥ number (twoPairs b a x x' y y') = 8 * ((X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1) / 2) := by
      rw [dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type]
      simp only [mulVec, dotProduct, ← Equiv.sum_comp ringAt, Fintype.sum_prod_type, Pi.star_apply, at_, Fin.sum_univ_two, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply]
      norm_num; ring
    rw [this, show (8 : ℂ) = ((8 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
  show bell b Uo s₀ s₁ s₀' s₁' G.1 = _
  rw [bell, agree_is b he, agree_is b he, agree_is b he, agree_is b he, go, go, go, go, h₀, h₁, h₀', h₁']
  have re : ∀ k l : ℕ, ((((l : ℂ))⁻¹ * k)).re = k / l := fun k l => by rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  simp [slant, re]
  ring

/-- three whole numbers, two of them next to each other, as large as one likes -/
theorem next_to_each_other (k : ℕ) : ∃ p r : ℕ, p * p + (p + 1) * (p + 1) = r * r ∧ k ≤ r ∧ 1 ≤ r := by
  induction k with
  | zero => exact ⟨0, 1, rfl, by omega, le_rfl⟩
  | succ k ih =>
    obtain ⟨p, r, h, hk, h1⟩ := ih
    refine ⟨3 * p + 2 * r + 1, 4 * p + 3 * r + 2, ?_, by omega, by omega⟩
    zify at h ⊢; linear_combination h

theorem as_near_as_one_likes {δ : ℝ} (hδ : 0 < δ) : ∃ p q r : ℕ, 1 ≤ r ∧ p * p + q * q = r * r ∧ 2 * √2 - δ < 2 * (p + q) / r := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  obtain ⟨p, r, h, hr, h1⟩ := next_to_each_other k
  refine ⟨p, p + 1, r, h1, h, ?_⟩
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast h1
  have r0 : (0 : ℝ) < r := by linarith
  have h' : (p : ℝ) * p + (p + 1) * (p + 1) = r * r := by exact_mod_cast h
  have near : 2 / δ < r := hk.trans_le (by exact_mod_cast hr)
  rw [div_lt_iff₀ hδ] at near
  push_cast
  rw [lt_div_iff₀ r0]
  have s0 : (√2) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s1 : 1 ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have p0 : (0 : ℝ) ≤ p := by positivity
  by_contra c
  push Not at c
  have big : 2 * ((p : ℝ) + (p + 1)) + 2 ≤ 2 * √2 * r := by linarith
  have sq : (2 * ((p : ℝ) + (p + 1)) + 2) ^ 2 ≤ (2 * √2 * r) ^ 2 := by gcongr
  have : (2 * √2 * r) ^ 2 = 8 * (r * r) := by linear_combination (4 * (r : ℝ) ^ 2) * s0
  nlinarith

/-- **The Bell test on two members of two rings.** Let each member have every hold there is, and let the pair have both of them, and no more than that is asked of its steps. Then one state, two pairs merged
as one family, scores `2 (p + q) / r` for every three whole numbers with `p p + q q = r r`, by questions that merge the members' own runs -/
theorem the_bell_test {A F : Context 2} {C : Context (2 * 2)} (b : Both A F C) (allA : ∀ w : List (RMove 2), Has A (ract w)) (allF : ∀ w : List (RMove 2), Has F (ract w)) (a : InClass A) (he : 0 < eps) (T : Tests' A) (T' : Tests' F) (Uo : Tests' C) :
    ∃ G : State C, G.1.length = 1 ∧ (∀ P ∈ G.1, P.length = 2) ∧ ∃ s₀ s₁ : TwoAnswers eps T, ∀ p q r : ℕ, 1 ≤ r → p * p + q * q = r * r → ∃ s₀' s₁' : TwoAnswers eps T', bell b Uo s₀ s₁ s₀' s₁' G.1 = 2 * (p + q) / r := by
  have seen : ∀ {F : Context 2}, (∀ w : List (RMove 2), Has F (ract w)) → ∀ o : Outs 2, ∃ x : Seen F, x.reads = o := fun {F} h o => by
    obtain ⟨x, hx⟩ := F.every o; exact ⟨⟨x, tested_with_all h x⟩, hx⟩
  obtain ⟨x, hx⟩ := seen allA fun _ => true
  obtain ⟨x', hx'⟩ := seen allA turnedOver
  obtain ⟨y, hy⟩ := seen allF fun _ => true
  obtain ⟨y', hy'⟩ := seen allF turnedOver
  obtain ⟨s₀, h₀⟩ := such_a_question allA he T 1 0 1 le_rfl rfl false
  obtain ⟨s₁, h₁⟩ := such_a_question allA he T 0 1 1 le_rfl rfl false
  have ne : number (twoPairs b a x x' y y') ≠ 0 := fun h => by
    have := congrFun h (ringAt (0, 0))
    rw [twoPairs, number_cons, number_cons, number_nil, add_zero, Pi.add_apply, pairState_reads, pairState_reads, a_pair_reads_the_product, a_pair_reads_the_product, hx, hy, hx', hy'] at this
    norm_num [phases, ph, turnedOver] at this
  refine ⟨⟨[twoPairs b a x x' y y'], _, by simp, ne⟩, rfl, fun P hP => by rw [List.mem_singleton.1 hP]; rfl, s₀, s₁, fun p q r hr h => ?_⟩
  obtain ⟨s₀', h₀'⟩ := such_a_question allF he T' p q r hr h false
  obtain ⟨s₁', h₁'⟩ := such_a_question allF he T' p q r hr h true
  exact ⟨s₀', s₁', the_score b a he Uo hx hy hx' hy' h₀ h₁ h₀' h₁'⟩

/-- **so no list of answers settled beforehand has its agreements,** and it is no lot of pairs kept apart. Said for 3, 4 and 5, where the score is 14/5 -/
theorem not_settled_beforehand {A F : Context 2} {C : Context (2 * 2)} (b : Both A F C) (allA : ∀ w : List (RMove 2), Has A (ract w)) (allF : ∀ w : List (RMove 2), Has F (ract w)) (a : InClass A) (c : InClass F) (he : 0 < eps) (T : Tests' A)
    (T' : Tests' F) (Uo : Tests' C) : ∃ G : State C, G.1.length = 1 ∧ ∃ (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T'), bell b Uo s₀ s₁ s₀' s₁' G.1 = 14 / 5 ∧
      (∀ {ι : Type} [Fintype ι] (w x₀ x₁ y₀ y₁ : ι → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, |x₀ i| ≤ 1) → (∀ i, |x₁ i| ≤ 1) → (∀ i, |y₀ i| ≤ 1) → (∀ i, |y₁ i| ≤ 1) →
        ¬ (agree b Uo s₀ s₀' G.1 = ∑ i, w i * (x₀ i * y₀ i) ∧ agree b Uo s₀ s₁' G.1 = ∑ i, w i * (x₀ i * y₁ i) ∧ agree b Uo s₁ s₀' G.1 = ∑ i, w i * (x₁ i * y₀ i) ∧ agree b Uo s₁ s₁' G.1 = ∑ i, w i * (x₁ i * y₁ i))) ∧
      ∀ l : List (State A × State F), l ≠ [] → bell b Uo s₀ s₁ s₀' s₁' (pairsApart b a l) < bell b Uo s₀ s₁ s₀' s₁' G.1 := by
  obtain ⟨G, one, _, s₀, s₁, h⟩ := the_bell_test b allA allF a he T T' Uo
  obtain ⟨s₀', s₁', e⟩ := h 3 4 5 (by norm_num) (by norm_num)
  have e' : bell b Uo s₀ s₁ s₀' s₁' G.1 = 14 / 5 := by rw [e]; norm_num
  refine ⟨G, one, s₀, s₁, s₀', s₁', e', ?_, fun l hl => ?_⟩
  · intro ι _ w x₀ x₁ y₀ y₁ hw one hx₀ hx₁ hy₀ hy₁ ⟨e1, e2, e3, e4⟩
    have := (abs_le.1 (a_list_scores_two_at_most w hw one x₀ x₁ y₀ y₁ hx₀ hx₁ hy₀ hy₁)).2
    rw [← e1, ← e2, ← e3, ← e4, show agree b Uo s₀ s₀' G.1 + agree b Uo s₀ s₁' G.1 + agree b Uo s₁ s₀' G.1 - agree b Uo s₁ s₁' G.1 = bell b Uo s₀ s₁ s₀' s₁' G.1 from rfl, e'] at this
    norm_num at this
  · rw [e']
    exact lt_of_le_of_lt (abs_le.1 (pairs_score_two_at_most b (by norm_num) (by norm_num) a c he Uo s₀ s₁ s₀' s₁' l hl)).2 (by norm_num)

/-- a context with every hold there is has any two such members too -/
theorem with_every_hold_it_has_both (A : Context m) (F : Context n) (all : ∀ w : List (RMove (m * n)), Has C (ract w)) : Both A F C := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · obtain ⟨Uo, hU⟩ := all (firstRun n u.word)
    exact ⟨Uo, (first_iff u Uo).2 (hU.trans (a_members_run_in_the_context u.word ([] : List (RMove n))).1)⟩
  · obtain ⟨V, hV⟩ := all (secondRun m v.word)
    exact ⟨V, (second_iff v V).2 (hV.trans (a_members_run_in_the_context ([] : List (RMove m)) v.word).2)⟩

/-- there are such members, and a pair whose only steps are the two members' own -/
theorem there_are_such : (∀ w : List (RMove 2), Has (everyHold 2) (ract w)) ∧ InClass (everyHold 2) ∧ Both (everyHold 2) (everyHold 2) (sideBySide (everyHold 2) (everyHold 2)) :=
  ⟨it_has_every_hold 2, it_is_in_the_class (by norm_num), any_two_are_members _ _⟩

end APFSib.ItsOwnStates.Bell
