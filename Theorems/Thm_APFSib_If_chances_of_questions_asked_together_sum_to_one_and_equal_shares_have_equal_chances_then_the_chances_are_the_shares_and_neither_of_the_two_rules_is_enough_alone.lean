/-
name: APFSib_If_chances_of_questions_asked_together_sum_to_one_and_equal_shares_have_equal_chances_then_the_chances_are_the_shares_and_neither_of_the_two_rules_is_enough_alone
title: If chances of questions asked together sum to one and equal shares have equal chances then the chances are the shares and neither of the two rules is enough alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Said of one state of any context of the class, and of all the questions that it can be asked. Then for any chances that meet both rules the four agreements of the comparison score 14/5, and no list of answers settled beforehand has such chances.
 Proved here: a_reading_is_whole, states_are_rational, had_by_its_own, share_on_is, every_rational_list_is_asked, a_share_is_a_fraction, what_is_left_over, equal_shares_equal_chances, the_shares_are_such_chances, on_one, neither_half_is_enough, share_of_both, agree_by_chances, a_settled_list_scores_two, the_bell_test_in_chances.
note: Sib 704 and 705, passed by Auditor 341, 342 and 350. The limits are hers. The rules asked of the numbers are premises. Neither is installed, in the inputs or on the page, and Born is not derived. They are asked of every question, or of every trial and every follow-up, that the context has. Nought for every answer is allowed until the weights are asked to add to one, and a reading of the numbers as how often an answer comes is a further condition. Row 4363 is the older form and stays as it is. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ChancesGivenToQuestionsAndTheTwoRulesAskedOfThemAndAnswersSettledBeforehand
import Theorems.Thm_APFSib_A_Bell_CHSH_comparison_of_whole_bill_shares_where_two_members_of_one_context_score_fourteen_fifths_and_no_list_of_answers_settled_beforehand_has_the_four_agreements
import Definitions.Def_APFSib_AQuestionOfTwoAnswersPutToOneMemberAndPairsOfStatesKeptApartAndTwoPairsMergedAsOneFamily

set_option autoImplicit false

namespace APFSib.ItsOwnStates.OneSentence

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

open APFSib.ItsOwnStates.BranchTag APFSib.ItsOwnStates.Bell

variable {m n : ℕ} {A : Context m} {F : Context n} {C : Context (m * n)} {eps : ℝ}

theorem a_reading_is_whole (P : List (Outs n)) (i : Fin n) : famNum P i ∈ ratParts := by
  have iR : Complex.I ∈ ratParts := ⟨0, 1, by simp, by simp⟩
  have one : ∀ o : Outs n, phases o i ∈ ratParts := fun o => by
    unfold phases; cases o (i, false) <;> cases o (i, true) <;> simp only [ph]
    all_goals first
      | exact ratParts.one_mem
      | exact ratParts.neg_mem ratParts.one_mem
      | exact iR
      | exact ratParts.neg_mem iR
  induction P with
  | nil => simp [famNum, ratParts.zero_mem]
  | cons p P ih => rw [show famNum (p :: P) i = phases p i + famNum P i by simp [famNum]]; exact ratParts.add_mem (one p) ih

theorem states_are_rational (G : List (List (Outs n))) : Rational (rho G) := by
  have o : Rational (outerOf G) := by
    induction G with
    | nil => intro i j; simp [outerOf, ratParts.zero_mem]
    | cons P G ih => rw [outerOf_cons]; exact Rational.add (fun i j => by rw [vecMulVec_apply]; exact ratParts.mul_mem (a_reading_is_whole P i) (star_rat (a_reading_is_whole P j))) ih
  have t : (outerOf G).trace ∈ ratParts := Subring.sum_mem _ fun i _ => o i i
  obtain ⟨p, q, hp, -⟩ := t
  rw [rho]
  refine o.times ?_
  rw [hp]; have := real_rat p⁻¹; push_cast at this ⊢; exact this

/-- in the class every event of the tree is had by the context's own runs, against a longer reference -/
theorem had_by_its_own (hn : 0 < n) (c : InClass F) : ∃ k : ℕ, 1 ≤ k ∧ ∀ E : Event n, ∃ E' : List (List (Own F)), ∀ N L : ℕ, backOf N (k * L) (E'.map words) = backOf N L E := by
  obtain ⟨k, en⟩ := c.enough hn
  have b : ∀ S : Branch n, ∃ S' : List (Own F), runNum (words S') = (k : ℂ) • runNum S := fun S => by
    obtain ⟨S', h, e⟩ := times_a_family en S
    obtain ⟨S'', e'⟩ := own_family h
    exact ⟨S'', by rw [← e, runNum, runNum, e']⟩
  choose f hf using b
  refine ⟨k, en.1, fun E => ⟨E.map f, fun N L => ?_⟩⟩
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)
  have s : (((E.map f).map words).map fun S => (runNum S)ᴴ * runNum S).sum = ((k : ℂ) ^ 2) • (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
    rw [List.map_map, List.map_map]
    induction E with
    | nil => simp
    | cons S E ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, smul_add]; congr 1
      simp only [Function.comp_apply]
      rw [hf, conjTranspose_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_natCast, sq]
  rw [backOf, backOf, s, smul_smul]; congr 1
  push_cast
  by_cases hN : (N : ℂ) = 0
  · simp [hN]
  by_cases hL : (L : ℂ) = 0
  · simp [hL]
  field_simp

theorem share_on_is (he : 0 < eps) {T : Tests' F} (G : State F) (q : Question eps T) : shareOn G q = (densityOf G.1 * effOf q).trace.re := share_is he T q.hN q.hL q.E G

theorem every_rational_list_is_asked (hn : 0 < n) (c : InClass F) (he : 0 < eps) (T : Tests' F) (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ) (hp : ∀ o, (Es o).PosSemidef) (hr : ∀ o, Rational (Es o)) (h1 : ∑ o, Es o = 1) :
    ∃ (L : ℕ) (E : Fin k → List (List (Own F))) (hL : 1 ≤ L) (all : ∀ G : State F, ∑ o, shareOf eps T 1 L (E o) G.1 = 1), ∀ o, effOf (part he ⟨k, 1, L, E, le_rfl, hL, all⟩ o) = Es o := by
  let T₀ := testsOf (DrawnOccupant.such_tests_are_drawn (n := n)).choose
  obtain ⟨L, E, hL, _, h⟩ := every_rational_measurement_is_asked eps he T₀ (they_test (DrawnOccupant.such_tests_are_drawn (n := n)).choose_spec) k Es hp hr h1
  obtain ⟨d, hd, own⟩ := had_by_its_own hn c
  choose E' hE using fun o => own (E o)
  have e : ∀ o, backOf 1 (d * L) ((E' o).map words) = Es o := fun o => (hE o 1 L).trans (h o)
  refine ⟨d * L, E', Nat.mul_pos hd hL, fun G => ?_, fun o => e o⟩
  simp only [fun o => share_is he T le_rfl (Nat.mul_pos hd hL) (E' o) G, e]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.mul_sum, h1, Matrix.mul_one, show (densityOf G.1).trace = 1 from rho_trace G.kept, Complex.one_re]

theorem a_share_is_a_fraction (he : 0 < eps) {T : Tests' F} (G : State F) (q : Question eps T) : ∃ a b : ℕ, 1 ≤ b ∧ a ≤ b ∧ shareOn G q = (a : ℝ) / b := by
  obtain ⟨x, _, hx, -⟩ : (densityOf G.1 * effOf q).trace ∈ ratParts := Subring.sum_mem _ fun i _ => ((states_are_rational (readsOf G.1)).mul (effects_are_rational _ _ _)) i i
  have e : shareOn G q = x := by rw [share_on_is he, hx]
  have x0 : 0 ≤ x := by
    have : 0 ≤ shareOn G q := by rw [share_on_is he]; exact trace_of_two_positive (rho_pos _) (backOf_pos _ _ _)
    rw [e] at this; exact_mod_cast this
  have x1 : x ≤ 1 := by have : shareOn G q ≤ 1 := q.most G; rw [e] at this; exact_mod_cast this
  have a0 : ((x.num.toNat : ℤ) : ℝ) = x.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 x0)
  rw [Int.cast_natCast] at a0
  have b0 : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have r : (x : ℝ) = (x.num.toNat : ℝ) / x.den := by rw [a0]; exact_mod_cast (Rat.num_div_den x).symm
  refine ⟨x.num.toNat, x.den, x.pos, ?_, by rw [e, r]⟩
  have : (x : ℝ) ≤ 1 := by exact_mod_cast x1
  rw [r, div_le_one b0] at this; exact_mod_cast this

/-- in the class, what a question leaves over is positive -/
theorem what_is_left_over (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' F} (q : Question eps T) : (1 - effOf q).PosSemidef := by
  let T₀ := testsOf (DrawnOccupant.such_tests_are_drawn (n := n)).choose
  have t₀ := they_test (DrawnOccupant.such_tests_are_drawn (n := n)).choose_spec
  exact (APFBuilder.AddedUp.the_bills_say eps he T₀ t₀ q.N q.L q.hN q.hL _).1.1 (q.read hn c he t₀).most

/-- **1. Equal shares, equal chances.** On any state of a context of the class, numbers given to its questions meet the two halves exactly when they are the shares of whole bills -/
theorem equal_shares_equal_chances (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' F} (G : State F) (chance : Question eps T → ℝ) : Chances he G chance ↔ ∀ q, chance q = shareOn G q := by
  constructor
  swap
  · intro h
    exact ⟨fun M => (Finset.sum_congr rfl fun o _ => h _).trans (M.all G), fun q q' e => by rw [h, h, e]⟩
  rintro ⟨together, tie⟩
  have sh := share_on_is (T := T) he G
  -- a question whose rest is cut into `d` equal pieces, each with the share `s`
  have cut : ∀ (q : Question eps T) (d : ℕ) (s : ℝ), 1 ≤ d → 1 - shareOn G q = d * s → ∃ q' : Question eps T, shareOn G q' = s ∧ chance q + d * chance q' = 1 := by
    intro q d s hd hs
    have d0 : (0 : ℝ) < d := by exact_mod_cast hd
    have Rpos := what_is_left_over hn c he q
    have Arat : Rational (effOf q) := effects_are_rational _ _ _
    let R : Matrix (Fin n) (Fin n) ℂ := ((d⁻¹ : ℝ) : ℂ) • (1 - effOf q)
    have Rat : Rational R := (Rational.one.sub Arat).times (by simpa using real_rat ((d : ℚ)⁻¹))
    have cR : (d : ℂ) • R = 1 - effOf q := by
      simp only [R]; rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ d0.ne', Complex.ofReal_one, one_smul]
    obtain ⟨L, E, hL, all, hE⟩ := every_rational_list_is_asked hn c he T (d + 1) (Fin.cons (effOf q) fun _ => R)
      (fun o => by refine Fin.cases ?_ (fun _ => ?_) o; exacts [backOf_pos _ _ _, by simpa only [Fin.cons_succ, R, Complex.coe_smul] using Rpos.smul (inv_nonneg.2 d0.le)])
      (fun o => by refine Fin.cases ?_ (fun _ => ?_) o; exacts [Arat, Rat])
      (by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [← Nat.cast_smul_eq_nsmul ℂ, cR]; abel)
    let M : Measurement eps T := ⟨d + 1, 1, L, E, le_rfl, hL, all⟩
    have piece : ∀ i : Fin d, shareOn G (part he M (Fin.succ i)) = s := fun i => by
      rw [sh, show effOf (part he M (Fin.succ i)) = R from hE (Fin.succ i)]
      simp only [R]
      rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, show (densityOf G.1).trace = 1 from rho_trace G.kept, Complex.one_re, ← sh q, hs]
      field_simp
    have first : chance (part he M 0) = chance q := tie _ _ (by rw [sh, sh, show effOf (part he M 0) = effOf q from hE 0])
    refine ⟨part he M (Fin.succ ⟨0, hd⟩), piece _, ?_⟩
    have t := together M
    rw [show (∑ o, chance (part he M o)) = ∑ o : Fin (d + 1), chance (part he M o) from rfl, Fin.sum_univ_succ, first,
      Finset.sum_congr rfl fun i _ => tie _ (part he M (Fin.succ ⟨0, hd⟩)) ((piece i).trans (piece _).symm)] at t
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
  let none : Question eps T := ⟨1, 1, [], le_rfl, le_rfl, fun G => by simp [shareOf]⟩
  have none0 : shareOn G none = 0 := by simp [none, shareOn, shareOf]
  have zero : chance none = 0 := by
    obtain ⟨q3, h3, e3⟩ := cut none 2 (1 / 2) (by norm_num) (by rw [none0]; norm_num)
    obtain ⟨q4, h4, e4⟩ := cut q3 1 (1 / 2) le_rfl (by rw [h3]; norm_num)
    have w := tie q4 q3 (by rw [h4, h3])
    rw [w] at e4; push_cast at e3 e4; linarith
  have unit : ∀ b : ℕ, 1 ≤ b → ∀ q : Question eps T, shareOn G q = 1 / b → chance q = 1 / b := fun b hb q hq => by
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    obtain ⟨q', h', e'⟩ := cut none b (1 / b) hb (by rw [none0]; field_simp; ring)
    rw [zero, zero_add, tie q' q (h'.trans hq.symm)] at e'
    field_simp; linarith
  intro q
  obtain ⟨a, b, hb, hab, e⟩ := a_share_is_a_fraction he G q
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rcases hab.eq_or_lt with h | h
  · have one : shareOn G q = 1 := by rw [e, h, div_self b0]
    rw [one]; simpa using unit 1 le_rfl q (by rw [one]; simp)
  · obtain ⟨q', h', e'⟩ := cut q (b - a) (1 / b) (by omega) (by rw [e, Nat.cast_sub hab]; field_simp)
    rw [unit b hb q' h', Nat.cast_sub hab] at e'
    rw [e]; field_simp at e' ⊢; linarith

/-- so there are chances that meet both halves, and no others: the shares -/
theorem the_shares_are_such_chances (hn : 0 < n) (c : InClass F) (he : 0 < eps) {T : Tests' F} (G : State F) : Chances (T := T) he G (shareOn G) := (equal_shares_equal_chances hn c he G _).2 fun _ => rfl

theorem on_one (G : State F) (P : List (Seen F)) (hG : G.1 = [P]) (M : Matrix (Fin n) (Fin n) ℂ) : (densityOf G.1 * M).trace.re = (star (number P) ⬝ᵥ M *ᵥ number P).re / size (number P) := by
  rw [hG, densityOf, rho, smul_mul_assoc, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]
  have e : outerOf (readsOf [P]) = vecMulVec (number P) (star (number P)) := by simp [outerOf, readsOf, number]
  rw [e, trace_vecMulVec, trace_against, size, dotProduct_comm]

/-- **2. Neither half is enough by itself.** On two rings with every hold: the shares of another state meet the first half, and the squares of the shares meet the second. Neither are the shares -/
theorem neither_half_is_enough {F : Context 2} (all : ∀ w : List (RMove 2), Has F (ract w)) (c : InClass F) (he : 0 < eps) (T : Tests' F) : ∃ G : State F,
    (∃ chance : Question eps T → ℝ, (∀ M : Measurement eps T, ∑ o, chance (part he M o) = 1) ∧ ∃ q, chance q ≠ shareOn G q) ∧
    ∃ chance : Question eps T → ℝ, (∀ q q' : Question eps T, shareOn G q = shareOn G q' → chance q = chance q') ∧ ∃ q, chance q ≠ shareOn G q := by
  have seen : ∀ o : Outs 2, ∃ x : Seen F, x.reads = o := fun o => by
    obtain ⟨x, hx⟩ := F.every o; exact ⟨⟨x, tested_with_all all x⟩, hx⟩
  obtain ⟨x, hx⟩ := seen fun _ => true
  obtain ⟨x', hx'⟩ := seen turnedOver
  have num : ∀ z : Seen F, number [z] = phases z.reads := fun z => by rw [number_cons, number_nil, add_zero]
  have v0 : ∀ z : Seen F, number [z] ≠ 0 := fun z h => by have := congrFun h 0; rw [num] at this; exact ph_ne _ _ this
  let G : State F := ⟨[[x]], [x], by simp, v0 x⟩
  let G' : State F := ⟨[[x']], [x'], by simp, v0 x'⟩
  have sz : ∀ z : Seen F, size (number [z]) = 2 := fun z => by rw [num, size, size_of_a_reading]; norm_num
  obtain ⟨sZ, hZ⟩ := such_a_question all he T 1 0 1 le_rfl rfl false
  obtain ⟨sX, hX⟩ := such_a_question all he T 0 1 1 le_rfl rfl false
  have yes : ∀ (s : TwoAnswers eps T) (H : State F), shareOn H (s.ask he true) = (1 + (densityOf H.1 * s.lean).trace.re) / 2 := fun s H => by
    have e : s.eff true = ((1 / 2 : ℝ) : ℂ) • (1 + s.lean) := by
      rw [← effs_are_all (by norm_num) c he s, TwoAnswers.lean]; push_cast; module
    rw [share_on_is he, show effOf (s.ask he true) = s.eff true from rfl, e, mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_add, Matrix.mul_one, trace_add, Complex.add_re, show (densityOf H.1).trace = 1 from rho_trace H.kept, Complex.one_re]
    ring
  have p : phases x.reads = fun _ => -1 := by rw [hx]; exact funext phases_all
  have p' : phases x'.reads = ![-1, 1] := by rw [hx']; funext i; fin_cases i <;> simp [phases, ph, turnedOver]
  have aX : shareOn G (sX.ask he true) = 1 := by
    rw [yes, on_one G _ rfl, sz, num, p, hX]; simp [slant, mulVec, dotProduct, Fin.sum_univ_two]
  have aX' : shareOn G' (sX.ask he true) = 0 := by
    rw [yes, on_one G' _ rfl, sz, num, p', hX]; simp [slant, mulVec, dotProduct, Fin.sum_univ_two]
  have aZ : shareOn G (sZ.ask he true) = 1 / 2 := by
    rw [yes, on_one G _ rfl, sz, num, p, hZ]; simp [slant, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨G, ⟨shareOn G', fun M => M.all G', sX.ask he true, by rw [aX, aX']; norm_num⟩, ⟨fun q => shareOn G q ^ 2, fun q q' h => by simp only [h], sZ.ask he true, by simp only [aZ]; norm_num⟩⟩

section pair

variable (b : Both A F C) (hm : 0 < m) (hn : 0 < n) (a : InClass A) (c : InClass F) (he : 0 < eps) {T : Tests' A} {T' : Tests' F} (Uo : Tests' C)

theorem share_of_both (s : TwoAnswers eps T) (s' : TwoAnswers eps T') (o o' : Bool) (G : State C) : shareOn G (bothAsked b hm hn a c he Uo s s' o o') = joint b Uo s s' o o' G.1 := rfl

/-- in chances that meet both halves, the agreement is the agreement in shares -/
theorem agree_by_chances (G : State C) (chance : Question eps Uo → ℝ) (h : Chances he G chance) (s : TwoAnswers eps T) (s' : TwoAnswers eps T') : agreeBy b hm hn a c he Uo chance s s' = agree b Uo s s' G.1 := by
  have e := (equal_shares_equal_chances (Nat.mul_pos hm hn) (the_class_is_closed hm hn b a c) he G chance).1 h
  rw [agreeBy, e, e, e, e]; rfl

/-- a list of answers settled beforehand scores two at most -/
theorem a_settled_list_scores_two {ι : Type} [Fintype ι] {chance : Question eps Uo → ℝ} {s₀ s₁ : TwoAnswers eps T} {s₀' s₁' : TwoAnswers eps T'} (S : Settled b hm hn a c he Uo chance s₀ s₁ s₀' s₁' ι) :
    |agreeBy b hm hn a c he Uo chance s₀ s₀' + agreeBy b hm hn a c he Uo chance s₀ s₁' + agreeBy b hm hn a c he Uo chance s₁ s₀' - agreeBy b hm hn a c he Uo chance s₁ s₁'| ≤ 2 := by
  let v : Bool → ℝ := fun o => if o then 1 else -1
  have va : ∀ o, |v o| ≤ 1 := fun o => by cases o <;> simp [v]
  have e : ∀ k l, agreeBy b hm hn a c he Uo chance (if k then s₁ else s₀) (if l then s₁' else s₀') = ∑ i, S.w i * (v (S.first k i) * v (S.second l i)) := fun k l => by
    rw [agreeBy, S.gives, S.gives, S.gives, S.gives, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases S.first k i <;> cases S.second l i <;> simp [v]
  have := a_list_scores_two_at_most S.w S.weighed S.one (fun i => v (S.first false i)) (fun i => v (S.first true i)) (fun i => v (S.second false i)) (fun i => v (S.second true i)) (fun _ => va _) (fun _ => va _) (fun _ => va _) fun _ => va _
  rw [← e false false, ← e false true, ← e true false, ← e true true] at this
  simpa using this

end pair

/-- **3 and 4. What the sentence does to the Bell test.** Two members of two rings with every hold. There is one state, two pairs merged, and two questions for each member, so that for any chances that meet the two halves
on that state the score of the chances is 14/5. So no list of answers settled beforehand has them. And there are such chances -/
theorem the_bell_test_in_chances {A F : Context 2} {C : Context (2 * 2)} (b : Both A F C) (allA : ∀ w : List (RMove 2), Has A (ract w)) (allF : ∀ w : List (RMove 2), Has F (ract w)) (a : InClass A) (c : InClass F) (he : 0 < eps) (T : Tests' A) (T' : Tests' F)
    (Uo : Tests' C) : ∃ (G : State C) (s₀ s₁ : TwoAnswers eps T) (s₀' s₁' : TwoAnswers eps T'), G.1.length = 1 ∧ (∃ chance : Question eps Uo → ℝ, Chances he G chance) ∧ ∀ chance : Question eps Uo → ℝ, Chances he G chance →
      agreeBy b two_pos two_pos a c he Uo chance s₀ s₀' + agreeBy b two_pos two_pos a c he Uo chance s₀ s₁' + agreeBy b two_pos two_pos a c he Uo chance s₁ s₀' - agreeBy b two_pos two_pos a c he Uo chance s₁ s₁' = 14 / 5 ∧
      ∀ (ι : Type) [Fintype ι], IsEmpty (Settled b two_pos two_pos a c he Uo chance s₀ s₁ s₀' s₁' ι) := by
  obtain ⟨G, one, s₀, s₁, s₀', s₁', e, -⟩ := not_settled_beforehand b allA allF a c he T T' Uo
  refine ⟨G, s₀, s₁, s₀', s₁', one, ⟨_, the_shares_are_such_chances (by norm_num) (the_class_is_closed two_pos two_pos b a c) he G⟩, fun chance h => ?_⟩
  have s : agreeBy b two_pos two_pos a c he Uo chance s₀ s₀' + agreeBy b two_pos two_pos a c he Uo chance s₀ s₁' + agreeBy b two_pos two_pos a c he Uo chance s₁ s₀' - agreeBy b two_pos two_pos a c he Uo chance s₁ s₁' = 14 / 5 := by
    rw [agree_by_chances b two_pos two_pos a c he Uo G chance h, agree_by_chances b two_pos two_pos a c he Uo G chance h, agree_by_chances b two_pos two_pos a c he Uo G chance h, agree_by_chances b two_pos two_pos a c he Uo G chance h]; exact e
  exact ⟨s, fun ι _ => ⟨fun S => by have := (abs_le.1 (a_settled_list_scores_two b two_pos two_pos a c he Uo S)).2; rw [s] at this; norm_num at this⟩⟩

end APFSib.ItsOwnStates.OneSentence
