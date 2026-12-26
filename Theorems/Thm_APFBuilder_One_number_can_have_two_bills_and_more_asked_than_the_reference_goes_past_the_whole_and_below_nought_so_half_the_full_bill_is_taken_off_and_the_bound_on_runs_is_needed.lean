/-
name: APFBuilder_One_number_can_have_two_bills_and_more_asked_than_the_reference_goes_past_the_whole_and_below_nought_so_half_the_full_bill_is_taken_off_and_the_bound_on_runs_is_needed
title: One number can have two bills and more asked than the reference goes past the whole and below nought so half the full bill is taken off and the bound on runs is needed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, session EthanBrooke-01WrrBvu, 25 December 2026, for the seven cases that fail in the book The Quantum Chain, stated as the pull-back seat asked (25 December, 18:07). Carried on the author's word of 25 December, 18:25 ("Yes"), given for when the Auditor had passed it. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Chapters 11 and 12 of the book, on settled forms. The tests are any that leave every output marked (MarksAll), and the price of a mark is not nought where a bill or a share is compared.
 Proved here: crossed_nothing, net_is, bill_is, does_knock_twice, number_opp, a_form_and_its_opposite_are_billed_one_full_bill_between_them, their_numbers, one_number_two_bills, the_bill_alone_is_no_reading_of_the_number, paidOne_is, shareOne_is, size_not_nought, does_the_exchange, size_of_one, nothing_and_the_exchange, nothing_twice, and_less_than_nought, the_bound_is_needed.
note: Passed by Auditor 348 (25 December 2026) as research, by comparison with draft 0.41 of the book, before this landing. Her limits: the shares 3/2 and -1/2 are for every family whose number is not nought. More runs than the reference can give a share outside nought to one, and need not: the common quarter turn as two entries of one merged list, against one time nothing, gives a half on every such family. The bound is what makes sure. Twice here means two entries merged, and not two turns one after the other. The test is the one matched to its target (MarksAll). The price may have either sign where it is not nought. like, quarterOn and opposite are the book's x, y and w, and the opposite of like is another page. Research under record 196: a case that fails, for the book. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_AFormWithEveryDataRingKnockedTwiceAndAFamilyTestedByOneFormAndThreePagesOfTwoDataRings

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K5OnTheOccupant APFSib.DrawnOccupant APFMark.Inside APFBuilder.FamiliesAsForms APFBuilder.Derived662 APFBuilder.Derived661

open scoped ComplexOrder

variable {n : ℕ} {eps : ℝ} {T : Outs n → DataRun n}

theorem crossed_nothing (x : Settled' n) : crossed (nothing : DataRun n).lines x = x := rfl

/-- a form tested by a form, with nothing between -/
theorem net_is (hT : MarksAll T) (e x : Settled' n) :
    net eps (crossed (T (data e)).lines x) = eps * twoEnded (phases (data x)) (phases (data e)) 1 := by
  have a := score_eq (eps := eps) hT [e] [(nothing : DataRun n)] [x]
  rw [score_one, num_nothing, number_one, number_one] at a
  simpa [crossed_nothing] using a

theorem bill_is (x : Settled' n) : bill eps x = net eps x + eps * n := by rw [net]; ring

theorem does_knock_twice : does ((knock n).andThen (knock n)) = -1 := by
  have k : does (knock n) = Complex.I • 1 := (does_eq _).trans all_once_is_the_common_knock.1
  rw [does_andThen, k, smul_mul_smul_comm, Complex.I_mul_I, Matrix.one_mul, neg_one_smul]

theorem number_opp (x : Settled' n) : phases (data (opp x)) = -phases (data x) := by
  have := ((knock n).andThen (knock n)).mat_does x
  rw [← does_eq, does_knock_twice, neg_mulVec, one_mulVec] at this
  exact this

/-- **a form and its opposite** add nothing to a number, nothing to a score, and one full bill to the marks -/
theorem a_form_and_its_opposite_are_billed_one_full_bill_between_them (hT : MarksAll T) (e x : Settled' n) :
    number [x, opp x] = 0 ∧ net eps (crossed (T (data e)).lines x) + net eps (crossed (T (data e)).lines (opp x)) = 0 ∧
      bill eps (crossed (T (data e)).lines x) + bill eps (crossed (T (data e)).lines (opp x)) = eps * (2 * n) := by
  have h : net eps (crossed (T (data e)).lines x) + net eps (crossed (T (data e)).lines (opp x)) = 0 := by
    rw [net_is hT, net_is hT, number_opp]
    simp [twoEnded, mulVec_neg, dotProduct_neg]
  refine ⟨?_, h, ?_⟩
  · rw [show ([x, opp x] : Fam n) = [x] ++ [opp x] from rfl, number_append, number_one, number_one, number_opp, add_neg_cancel]
  · rw [bill_is, bill_is]; linear_combination h

theorem their_numbers : number [like] = ![1, 1] ∧ number [quarterOn] = ![1, Complex.I] ∧ number [opposite] = ![1, -1] := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [number_one] <;> simp only [like, quarterOn, opposite, data_restOf] <;> funext r <;> fin_cases r <;> simp [phases, ph]

/-- **one number, two bills.** `quarterOn` alone, and `quarterOn` with `like` and the opposite of `like` beside it. They have one number. Tested by `like` they are billed for three marks and for seven, and scored one and one -/
theorem one_number_two_bills {T : Outs 2 → DataRun 2} (hT : MarksAll T) :
    number [quarterOn, like, opp like] = number [quarterOn] ∧
      billed eps T like [quarterOn] = 3 * eps ∧ billed eps T like [quarterOn, like, opp like] = 7 * eps ∧
      scored eps T like [quarterOn] = eps ∧ scored eps T like [quarterOn, like, opp like] = eps := by
  obtain ⟨a, b, c⟩ := a_form_and_its_opposite_are_billed_one_full_bill_between_them (eps := eps) hT like like
  have s : net eps (crossed (T (data like)).lines quarterOn) = eps := by
    rw [net_is hT, like, quarterOn, data_restOf, data_restOf]
    simp [twoEnded, phases, ph, dotProduct, Fin.sum_univ_two]
  have bs : bill eps (crossed (T (data like)).lines quarterOn) = 3 * eps := by rw [bill_is, s]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show ([quarterOn, like, opp like] : Fam 2) = [quarterOn] ++ [like, opp like] from rfl, number_append, a, add_zero]
  · simpa [billed] using bs
  · simp only [billed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rw [bs, c]; push_cast; ring
  · simpa [scored] using s
  · simp only [scored, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; rw [s, b, add_zero]

/-- so the marks alone are no reading of the number -/
theorem the_bill_alone_is_no_reading_of_the_number (h : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) :
    ∃ (P P' : Fam 2) (e : Settled' 2), number P = number P' ∧ billed eps T e P ≠ billed eps T e P' := by
  obtain ⟨a, b, c, _⟩ := one_number_two_bills (eps := eps) hT
  refine ⟨_, _, like, a, ?_⟩
  rw [b, c]; intro q; exact h (by linarith)

theorem paidOne_is (hT : MarksAll T) (L : ℕ) (P : Fam n) (S : List (DataRun n)) :
    paidOne eps T L P S = eps * (L * twoEnded (number P) (number P) 1 + twoEnded (number P) (number P) (num S)) := by
  rw [paidOne, score_eq hT, num_append, words_nothing, map_add, show ((L : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (L : ℝ) • 1 by ext; simp, map_smul, smul_eq_mul]

/-- a share, off the number and the matrix -/
theorem shareOne_is (h : eps ≠ 0) (hT : MarksAll T) (L : ℕ) (P : Fam n) (S : List (DataRun n)) :
    shareOne eps T L P S = (L * twoEnded (number P) (number P) 1 + twoEnded (number P) (number P) (num S)) / (2 * L * twoEnded (number P) (number P) 1) := by
  rw [shareOne, paidOne_is hT, paidOne_is hT, mul_div_mul_left _ _ h, words_nothing, show ((L : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) = (L : ℝ) • 1 by ext; simp, map_smul, smul_eq_mul]
  congr 1; ring

theorem size_not_nought {P : Fam n} (hP : number P ≠ 0) : twoEnded (number P) (number P) 1 ≠ 0 := by
  have e : twoEnded (number P) (number P) 1 = (star (number P) ⬝ᵥ number P).re := by show (star (number P) ⬝ᵥ (1 *ᵥ number P)).re = _; rw [one_mulVec]
  have q := (dotProduct_star_self_pos_iff (v := number P)).2 hP
  rw [e]; exact (Complex.pos_iff.1 q).1.ne'

/-- the exchange of the two data rings, as a matrix -/
theorem does_the_exchange : does theExchange = !![0, 1; 1, 0] := by
  symm; apply does_is_settled; intro x
  rw [the_exchange_is_a_run]
  funext r; fin_cases r <;> simp [phases, mulVec, dotProduct, Fin.sum_univ_two]

theorem size_of_one (x : Settled' n) : twoEnded (number [x]) (number [x]) 1 = n := by
  have u : ∀ a b : Bool, (star (ph a b) * ph a b).re = 1 := by intro a b; cases a <;> cases b <;> simp [ph]
  rw [number_one]
  show (star (phases (data x)) ⬝ᵥ (1 *ᵥ phases (data x))).re = n
  rw [one_mulVec, dotProduct, Complex.re_sum]
  simp only [phases, Pi.star_apply, u]; simp

/-- **more asked than the reference.** Ask two data rings with nothing and the exchange, merged. Against two times nothing the three shares are 1, 3/4 and 1/2. Against one time nothing they are 3/2, 1 and 1/2 -/
theorem nothing_and_the_exchange (h : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) :
    (shareOne eps T 2 [like] [nothing, theExchange] = 1 ∧ shareOne eps T 2 [quarterOn] [nothing, theExchange] = 3 / 4 ∧ shareOne eps T 2 [opposite] [nothing, theExchange] = 1 / 2) ∧
      shareOne eps T 1 [like] [nothing, theExchange] = 3 / 2 ∧ shareOne eps T 1 [quarterOn] [nothing, theExchange] = 1 ∧ shareOne eps T 1 [opposite] [nothing, theExchange] = 1 / 2 := by
  have m : num [(nothing : DataRun 2), theExchange] = 1 + !![0, 1; 1, 0] := by
    rw [num_cons, num_cons, does_the_exchange, does_eq, mat_nothing.1]; simp [num]
  have a : twoEnded (number [like]) (number [like]) !![0, 1; 1, 0] = 2 := by
    rw [number_one, like, data_restOf]; simp [twoEnded, phases, ph, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  have b : twoEnded (number [quarterOn]) (number [quarterOn]) !![0, 1; 1, 0] = 0 := by
    rw [number_one, quarterOn, data_restOf]; simp [twoEnded, phases, ph, dotProduct, mulVec, Fin.sum_univ_two]
  have c : twoEnded (number [opposite]) (number [opposite]) !![0, 1; 1, 0] = -2 := by
    rw [number_one, opposite, data_restOf]; simp [twoEnded, phases, ph, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  simp only [shareOne_is h hT, m, map_add, size_of_one, a, b, c]
  norm_num

/-- nothing asked twice, against one time nothing: every family's share is one and a half -/
theorem nothing_twice (h : eps ≠ 0) (hT : MarksAll T) (P : Fam n) (hP : number P ≠ 0) : shareOne eps T 1 P [nothing, nothing] = 3 / 2 := by
  have m : num [(nothing : DataRun n), nothing] = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [num_cons, num_cons, does_eq, mat_nothing.1]; simp [num, two_smul]
  rw [shareOne_is h hT, m, map_smul, smul_eq_mul]
  have p := size_not_nought hP
  field_simp; norm_num

/-- and less than nought: asked twice with every data ring knocked twice, against one time nothing, every family's share is less a half -/
theorem and_less_than_nought (h : eps ≠ 0) (hT : MarksAll T) (P : Fam n) (hP : number P ≠ 0) :
    shareOne eps T 1 P [(knock n).andThen (knock n), (knock n).andThen (knock n)] = -(1 / 2) := by
  have m : num [(knock n).andThen (knock n), (knock n).andThen (knock n)] = (-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [num_cons, num_cons, does_knock_twice]; simp [num]; rw [← neg_smul]; norm_num [two_smul]
  have p := size_not_nought hP
  rw [shareOne_is h hT, m, map_smul, smul_eq_mul]
  field_simp; norm_num

/-- so K2's bound is needed: with more runs asked than there are in the reference, a share can go past the whole, and below nought -/
theorem the_bound_is_needed (h : eps ≠ 0) {T : Outs 2 → DataRun 2} (hT : MarksAll T) :
    (∃ (S : List (DataRun 2)) (P : Fam 2), S.length = 2 ∧ number P ≠ 0 ∧ 1 < shareOne eps T 1 P S) ∧
      ∃ (S : List (DataRun 2)) (P : Fam 2), S.length = 2 ∧ number P ≠ 0 ∧ shareOne eps T 1 P S < 0 := by
  have nz : number [like] ≠ 0 := fun q => by have := size_of_one like; rw [q] at this; simp [twoEnded] at this
  refine ⟨⟨[nothing, theExchange], [like], rfl, nz, ?_⟩, ⟨[(knock 2).andThen (knock 2), (knock 2).andThen (knock 2)], [like], rfl, nz, ?_⟩⟩
  · rw [(nothing_and_the_exchange h hT).2.1]; norm_num
  · rw [and_less_than_nought h hT _ nz]; norm_num

end APFSib.Lines
