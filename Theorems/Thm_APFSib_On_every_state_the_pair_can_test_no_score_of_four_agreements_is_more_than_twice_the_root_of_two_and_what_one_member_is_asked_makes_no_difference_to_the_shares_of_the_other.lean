/-
name: APFSib_On_every_state_the_pair_can_test_no_score_of_four_agreements_is_more_than_twice_the_root_of_two_and_what_one_member_is_asked_makes_no_difference_to_the_shares_of_the_other
title: On every state the pair can test no score of four agreements is more than twice the root of two and what one member is asked makes no difference to the shares of the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 An agreement is the share of the answers that are alike, less the share of those that are not. The score is three agreements added, less the fourth.
 Proved here: joint_is, agree_is, effs_are_all, eff_pos, the_other_question_is_not_seen, squares, lean_facts, first_pos, second_pos, either_way, at_most_the_root, bell_is, never_more, four_numbers, a_list_scores_two_at_most, share_pos.
note: Sib 704, passed by Auditor 341 and 350 as a Bell-CHSH comparison of whole-bill shares. The limits are hers. The two are members of one context, and nothing is said of two laboratories. The specified two pairs kept apart score 8/5. Each launch has one bill, and gives no answer, yes or no, on either side. To read the shares as chances takes a further rule, which is not here. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_QuestionsOfTwoAnswersOnTwoMembersAndTheirAgreementAndTheScoreOfFourAgreements
import Theorems.Thm_APFSib_Every_question_a_context_of_the_class_can_be_asked_is_one_branch_on_a_larger_context_and_still_a_question_there_and_the_outcome_added_returns_nothing_on_the_prepared_pair
import Definitions.Def_APFSib_ACompleteMeasurementEachOfWhoseOutcomesIsOneBranchAndAContextWithEveryHoldThereIs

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

theorem joint_is (b : Both A F C) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (o o' : Bool) (G : State C) :
    joint b Uo s s' o o' G.1 = (densityOf G.1 * (inFirst n (s.eff o) * inSecond m (s'.eff o'))).trace.re := by
  rw [joint, share_is he Uo (Nat.mul_pos s.hN s'.hN) (Nat.mul_pos s.hL s'.hL), back_goes _ _ (together_numbers b _ _), backOf_both]; rfl

theorem agree_is (b : Both A F C) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (G : State C) :
    agree b Uo s s' G.1 = (densityOf G.1 * (inFirst n s.lean * inSecond m s'.lean)).trace.re := by
  rw [agree, joint_is b he, joint_is b he, joint_is b he, joint_is b he, ← Complex.add_re, ← Complex.sub_re, ← Complex.sub_re, ← trace_add, ← trace_sub, ← trace_sub, ← Matrix.mul_add, ← Matrix.mul_sub, ← Matrix.mul_sub]
  congr 3
  rw [TwoAnswers.lean, TwoAnswers.lean, map_sub, map_sub]; noncomm_ring

/-- in the class the two answers' effects make one -/
theorem effs_are_all (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' F} (s : TwoAnswers eps T) : s.eff true + s.eff false = 1 := by
  refine one_effect ?_ (by simp) fun K => ?_
  · rw [conjTranspose_add, TwoAnswers.eff, TwoAnswers.eff, effect_herm, effect_herm]
  · obtain ⟨G, hG⟩ := every_state_is_had hn c.knock c.onePiece K
    have h := s.all G
    rw [share_is he T s.hN s.hL, share_is he T s.hN s.hL, hG, ← Complex.add_re, ← trace_add, ← Matrix.mul_add] at h
    rw [Matrix.mul_one, rho_trace, Complex.one_re]; exact h

theorem eff_pos {T : Tests' F} (s : TwoAnswers eps T) (o : Bool) : (s.eff o).PosSemidef := backOf_pos _ _ _

/-- **6. What the second member is asked makes no difference to the first one's shares** -/
theorem the_other_question_is_not_seen (b : Both A F C) (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s : TwoAnswers eps T) (s' s'' : TwoAnswers eps T') (o : Bool) (G : State C) :
    joint b Uo s s' o true G.1 + joint b Uo s s' o false G.1 = joint b Uo s s'' o true G.1 + joint b Uo s s'' o false G.1 := by
  have h : ∀ z : TwoAnswers eps T', joint b Uo s z o true G.1 + joint b Uo s z o false G.1 = (densityOf G.1 * inFirst n (s.eff o)).trace.re := fun z => by
    rw [joint_is b he, joint_is b he, ← Complex.add_re, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add, ← map_add, effs_are_all hn c he z, map_one, Matrix.mul_one]
  rw [h, h]

/-- the sum of squares that keeps the score down -/
theorem squares {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ a₁ b₀ b₁ : Matrix ι ι ℂ} {r : ℂ} (hr : r * r = 2) (h00 : a₀ * b₀ = b₀ * a₀) (h01 : a₀ * b₁ = b₁ * a₀) (h10 : a₁ * b₀ = b₀ * a₁) (h11 : a₁ * b₁ = b₁ * a₁) :
    (2 : ℂ) • ((2 * r) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)) =
      r • ((a₀ - (r / 2) • (b₀ + b₁)) * (a₀ - (r / 2) • (b₀ + b₁)) + (a₁ - (r / 2) • (b₀ - b₁)) * (a₁ - (r / 2) • (b₀ - b₁)) + (1 - a₀ * a₀) + (1 - a₁ * a₁) + (1 - b₀ * b₀) + (1 - b₁ * b₁)) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, smul_sub, ← h00, ← h01, ← h10, ← h11]
  match_scalars <;> first | linear_combination (0 : ℂ) * hr | linear_combination hr | linear_combination -hr | linear_combination (-r / 2) * hr

theorem lean_facts (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' F} (s : TwoAnswers eps T) : s.leanᴴ = s.lean ∧ (1 - s.lean * s.lean).PosSemidef := by
  have all := effs_are_all hn c he s
  have h1 : (s.eff true)ᴴ = s.eff true := (eff_pos s true).isHermitian
  have h0 : (s.eff false)ᴴ = s.eff false := (eff_pos s false).isHermitian
  refine ⟨by rw [TwoAnswers.lean, conjTranspose_sub, h1, h0], ?_⟩
  have e : s.eff false = 1 - s.eff true := by rw [← all]; abel
  have key : 1 - s.lean * s.lean = (4 : ℝ) • ((s.eff false)ᴴ * s.eff true * s.eff false + (s.eff true)ᴴ * s.eff false * s.eff true) := by
    rw [h1, h0, TwoAnswers.lean, e, ← Complex.coe_smul]; push_cast
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; module
  rw [key]
  exact (((eff_pos s true).conjTranspose_mul_mul_same _).add ((eff_pos s false).conjTranspose_mul_mul_same _)).smul (by norm_num)

theorem first_pos {X : Matrix (Fin m) (Fin m) ℂ} (h : X.PosSemidef) : (inFirst n X).PosSemidef := by
  have := both_pos h (PosSemidef.one (n := Fin n) (R := ℂ)); rwa [ClosingOnTheOccupant.both, map_one, Matrix.mul_one] at this

theorem second_pos {Y : Matrix (Fin n) (Fin n) ℂ} (h : Y.PosSemidef) : (inSecond m Y).PosSemidef := by
  have := both_pos (PosSemidef.one (n := Fin m) (R := ℂ)) h; rwa [ClosingOnTheOccupant.both, map_one, Matrix.one_mul] at this

theorem either_way (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : inFirst n X * inSecond m Y = inSecond m Y * inFirst n X := by
  show (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix ringAt.symm ringAt.symm * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y).submatrix ringAt.symm ringAt.symm =
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Y).submatrix ringAt.symm ringAt.symm * (X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix ringAt.symm ringAt.symm
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

/-- four matrices that lean no further than one, two and two going either way: the score's matrix is at most twice the root of two -/
theorem at_most_the_root {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ a₁ b₀ b₁ : Matrix ι ι ℂ} (h00 : a₀ * b₀ = b₀ * a₀) (h01 : a₀ * b₁ = b₁ * a₀) (h10 : a₁ * b₀ = b₀ * a₁) (h11 : a₁ * b₁ = b₁ * a₁)
    (ha₀ : a₀ᴴ = a₀) (ha₁ : a₁ᴴ = a₁) (hb₀ : b₀ᴴ = b₀) (hb₁ : b₁ᴴ = b₁) (pa₀ : (1 - a₀ * a₀).PosSemidef) (pa₁ : (1 - a₁ * a₁).PosSemidef) (pb₀ : (1 - b₀ * b₀).PosSemidef) (pb₁ : (1 - b₁ * b₁).PosSemidef) :
    (((2 * √2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁)).PosSemidef := by
  have hr : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have sq := squares hr h00 h01 h10 h11
  have sa : ∀ x y z : Matrix ι ι ℂ, xᴴ = x → yᴴ = y → zᴴ = z → ((x - (((√2 : ℝ) : ℂ) / 2) • z) * (x - (((√2 : ℝ) : ℂ) / 2) • z)).PosSemidef := fun x _ z hx _ hz => by
    have : (x - (((√2 : ℝ) : ℂ) / 2) • z)ᴴ = x - (((√2 : ℝ) : ℂ) / 2) • z := by
      rw [conjTranspose_sub, conjTranspose_smul, hx, hz, show ((√2 : ℝ) : ℂ) / 2 = ((√2 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
    conv => arg 1; lhs; rw [← this]
    exact posSemidef_conjTranspose_mul_self _
  have p := ((((sa a₀ b₀ (b₀ + b₁) ha₀ hb₀ (by rw [conjTranspose_add, hb₀, hb₁])).add (sa a₁ b₀ (b₀ - b₁) ha₁ hb₀ (by rw [conjTranspose_sub, hb₀, hb₁]))).add pa₀).add pa₁).add pb₀ |>.add pb₁
  have e : ((2 * √2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁) = (√2 / 2 : ℝ) • ((a₀ - (((√2 : ℝ) : ℂ) / 2) • (b₀ + b₁)) * (a₀ - (((√2 : ℝ) : ℂ) / 2) • (b₀ + b₁)) +
      (a₁ - (((√2 : ℝ) : ℂ) / 2) • (b₀ - b₁)) * (a₁ - (((√2 : ℝ) : ℂ) / 2) • (b₀ - b₁)) + (1 - a₀ * a₀) + (1 - a₁ * a₁) + (1 - b₀ * b₀) + (1 - b₁ * b₁)) := by
    have := congrArg (fun M => (1 / 2 : ℂ) • M) sq
    simp only [smul_smul] at this
    rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
    rw [show ((2 * √2 : ℝ) : ℂ) = 2 * ((√2 : ℝ) : ℂ) by push_cast; rfl, this, ← Complex.coe_smul]
    congr 1; push_cast; ring
  rw [e]; exact p.smul (by positivity)

theorem bell_is (b : Both A F C) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T') (G : State C) :
    bell b Uo s₀ s₁ s₀' s₁' G.1 = (densityOf G.1 * (inFirst n s₀.lean * inSecond m s₀'.lean + inFirst n s₀.lean * inSecond m s₁'.lean + inFirst n s₁.lean * inSecond m s₀'.lean - inFirst n s₁.lean * inSecond m s₁'.lean)).trace.re := by
  rw [bell, agree_is b he, agree_is b he, agree_is b he, agree_is b he, ← Complex.add_re, ← Complex.add_re, ← Complex.sub_re, ← trace_add, ← trace_add, ← trace_sub, ← Matrix.mul_add, ← Matrix.mul_add, ← Matrix.mul_sub]

/-- **5. No score is more than twice the root of two,** either way: on every state that the pair can test, and whatever two questions each member is asked -/
theorem never_more (b : Both A F C) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T') (G : State C) :
    |bell b Uo s₀ s₁ s₀' s₁' G.1| ≤ 2 * √2 := by
  have fa : ∀ s : TwoAnswers eps T, (inFirst n s.lean)ᴴ = inFirst n s.lean ∧ (1 - inFirst n s.lean * inFirst n s.lean).PosSemidef := fun s => by
    obtain ⟨h, p⟩ := lean_facts hm a he s
    exact ⟨by rw [show (inFirst n s.lean)ᴴ = inFirst n s.leanᴴ from (map_star (inFirst n) _).symm, h], by rw [← map_mul, ← map_one (inFirst (m := m) n), ← map_sub]; exact first_pos p⟩
  have fb : ∀ s : TwoAnswers eps T', (inSecond m s.lean)ᴴ = inSecond m s.lean ∧ (1 - inSecond m s.lean * inSecond m s.lean).PosSemidef := fun s => by
    obtain ⟨h, p⟩ := lean_facts hn c he s
    exact ⟨by rw [show (inSecond m s.lean)ᴴ = inSecond m s.leanᴴ from (map_star (inSecond m) _).symm, h], by rw [← map_mul, ← map_one (inSecond (n := n) m), ← map_sub]; exact second_pos p⟩
  have tr : (densityOf G.1).trace = 1 := rho_trace G.kept
  have go : ∀ M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ, (((2 * √2 : ℝ) : ℂ) • (1 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) - M).PosSemidef → (densityOf G.1 * M).trace.re ≤ 2 * √2 := fun M h => by
    have := trace_of_two_positive (rho_pos (readsOf G.1)) h
    rw [Matrix.mul_sub, trace_sub, mul_smul_comm, trace_smul, Matrix.mul_one, show (rho (readsOf G.1)).trace = 1 from tr, Complex.sub_re, smul_eq_mul, mul_one, Complex.ofReal_re] at this
    exact sub_nonneg.1 this
  rw [abs_le, bell_is b he]
  have up := go _ (at_most_the_root (either_way s₀.lean s₀'.lean) (either_way _ s₁'.lean) (either_way s₁.lean _) (either_way _ _) (fa s₀).1 (fa s₁).1 (fb s₀').1 (fb s₁').1 (fa s₀).2 (fa s₁).2 (fb s₀').2 (fb s₁').2)
  have down := go _ (at_most_the_root (a₀ := -inFirst n s₀.lean) (a₁ := -inFirst n s₁.lean) (by rw [neg_mul, mul_neg, either_way s₀.lean s₀'.lean]) (by rw [neg_mul, mul_neg, either_way s₀.lean s₁'.lean])
    (by rw [neg_mul, mul_neg, either_way s₁.lean s₀'.lean]) (by rw [neg_mul, mul_neg, either_way s₁.lean s₁'.lean]) (by rw [conjTranspose_neg, (fa s₀).1]) (by rw [conjTranspose_neg, (fa s₁).1]) (fb s₀').1 (fb s₁').1
    (by rw [neg_mul_neg]; exact (fa s₀).2) (by rw [neg_mul_neg]; exact (fa s₁).2) (fb s₀').2 (fb s₁').2)
  refine ⟨?_, up⟩
  rw [show -inFirst n s₀.lean * inSecond m s₀'.lean + -inFirst n s₀.lean * inSecond m s₁'.lean + -inFirst n s₁.lean * inSecond m s₀'.lean - -inFirst n s₁.lean * inSecond m s₁'.lean =
    -(inFirst n s₀.lean * inSecond m s₀'.lean + inFirst n s₀.lean * inSecond m s₁'.lean + inFirst n s₁.lean * inSecond m s₀'.lean - inFirst n s₁.lean * inSecond m s₁'.lean) by noncomm_ring, Matrix.mul_neg, trace_neg, Complex.neg_re] at down
  linarith

/-- four numbers that lean no further than one -/
theorem four_numbers {x₀ x₁ y₀ y₁ : ℝ} (hx₀ : |x₀| ≤ 1) (hx₁ : |x₁| ≤ 1) (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) : |x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁| ≤ 2 := by
  rw [show x₀ * y₀ + x₀ * y₁ + x₁ * y₀ - x₁ * y₁ = x₀ * (y₀ + y₁) + x₁ * (y₀ - y₁) by ring]
  have t : |y₀ + y₁| + |y₀ - y₁| ≤ 2 := by
    rw [abs_le] at hy₀ hy₁
    rcases abs_cases (y₀ + y₁) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (y₀ - y₁) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith [hy₀.1, hy₀.2, hy₁.1, hy₁.2]
  calc _ ≤ |x₀ * (y₀ + y₁)| + |x₁ * (y₀ - y₁)| := abs_add_le _ _
    _ = |x₀| * |y₀ + y₁| + |x₁| * |y₀ - y₁| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |y₀ + y₁| + 1 * |y₀ - y₁| := by gcongr
    _ ≤ 2 := by linarith

/-- **4. A list of answers settled beforehand scores two at most.** Each line of the list has a weight, and an answer, or a leaning, for each of the four questions -/
theorem a_list_scores_two_at_most {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) (x₀ x₁ y₀ y₁ : ι → ℝ) (hx₀ : ∀ i, |x₀ i| ≤ 1) (hx₁ : ∀ i, |x₁ i| ≤ 1) (hy₀ : ∀ i, |y₀ i| ≤ 1)
    (hy₁ : ∀ i, |y₁ i| ≤ 1) : |∑ i, w i * (x₀ i * y₀ i) + ∑ i, w i * (x₀ i * y₁ i) + ∑ i, w i * (x₁ i * y₀ i) - ∑ i, w i * (x₁ i * y₁ i)| ≤ 2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i, |w i * (x₀ i * y₀ i) + w i * (x₀ i * y₁ i) + w i * (x₁ i * y₀ i) - w i * (x₁ i * y₁ i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => by
      rw [show w i * (x₀ i * y₀ i) + w i * (x₀ i * y₁ i) + w i * (x₁ i * y₀ i) - w i * (x₁ i * y₁ i) = w i * (x₀ i * y₀ i + x₀ i * y₁ i + x₁ i * y₀ i - x₁ i * y₁ i) by ring, abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (four_numbers (hx₀ i) (hx₁ i) (hy₀ i) (hy₁ i)) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, one, one_mul]

theorem share_pos (he : 0 < eps) {T : Tests' F} (s : TwoAnswers eps T) (o : Bool) (G : State F) : 0 ≤ shareOf eps T s.N s.L (s.runs o) G.1 := by
  rw [share_is he T s.hN s.hL]; exact trace_of_two_positive (rho_pos _) (eff_pos s o)

end APFSib.ItsOwnStates.Bell
