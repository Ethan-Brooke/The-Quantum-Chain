/-
name: APFBuilder_each_of_the_five_lines_is_needed_and_the_fifth_need_be_said_only_of_which_question_is_asked_later
title: Each of the five lines is needed, and the fifth need be said only of which question is asked later
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026, on Sib 665 (20:25), section 2, item 3, which asks for a sentence on a member held beside and not asked; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. which_is_asked_is_enough: if the first answer comes as often whichever of two later questions is asked, the fifth line holds, for to ask nothing is one such question.
 2. each_is_needed: leave out any one of the five, and there is a rule that keeps the other four and does not give the shares.
    Without `net`: an apparatus that does not look at what was prepared. Without `names`: the first answer on the list that has a share always comes. Without `noRun`: half by the shares and
    half alike for every name on the list. Without `one`: nothing ever comes. Without `stays`: Sib's fourth power.
note: Controls on the five lines as they are written. None is offered as a rule of the occupant. That the installed sentences speak of a how often is a reading, and is not ruled. No probability rule is derived from the inputs. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheFiveLinesOneByOneTheAskingThatDoesNothingAndRulesThatKeepFourOfThem
import Theorems.Thm_APFBuilder_the_five_lines_give_every_answer_of_every_trial_its_share_on_the_same_rings_with_no_member_held_beside_and_nothing_else_meets_them
import Theorems.Thm_APFSib_the_fourth_power_keeps_the_four_lines_of_one_trial_and_is_not_the_trace_rule_so_the_line_on_later_askings_shuts_it_out
import Definitions.Def_APFSib_TheFourthPowerMadeToSumToOne

set_option autoImplicit false

namespace APFBuilder.InPlace

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

open scoped ComplexOrder Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

variable {H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ}

/-- `net`, where the two askings have as many answers by an equation. -/
theorem ReadInTheTrial_net_cast (h : ReadInTheTrial eps T H) {g k' : ℕ} (e : k' = k) (P : Prep g) (M : Full eps (T g) k) (M' : Full eps (T g) k')
    (s : ∀ o, does M'.L (M'.S (Fin.cast e.symm o)) *ᵥ famNum P.1 = does M.L (M.S o) *ᵥ famNum P.1) (o : Fin k) : H k' g P M' (Fin.cast e.symm o) = H k g P M o := by
  subst e
  exact congrFun (h.net k' g P M' M s) o

/-- **The fifth line, said only of which question is asked.** If of two later askings neither changes how often the first answer came more than the other does, the fifth line holds: for to do
nothing, and call it one answer, is a later asking too. -/
theorem which_is_asked_is_enough (h : ReadInTheTrial eps T H)
    (w : ∀ k j j' g P (M : Full eps (T g) k) (R : Later eps (T g) k j) (R' : Later eps (T g) k j') o,
      ∑ x, H (k * j) g P (M.andThen eps heps (T g) (hT g) R) (finProdFinEquiv (o, x)) = ∑ x, H (k * j') g P (M.andThen eps heps (T g) (hT g) R') (finProdFinEquiv (o, x))) :
    AsTheInputsSay eps heps T hT H := by
  refine ⟨h, fun k j g P M R o => ?_⟩
  rw [w k j 1 g P M R (idle eps heps T hT g) o, Fin.sum_univ_one]
  have c : ∀ o : Fin k, finProdFinEquiv (o, (0 : Fin 1)) = Fin.cast (Nat.mul_one k).symm o := fun o => by
    apply Fin.ext; simp [finProdFinEquiv]
  rw [c]
  refine (ReadInTheTrial_net_cast eps T h (Nat.mul_one k) P M _ (fun o => ?_) o).symm
  rw [← c, left_by_both]
  show does 1 [[]] *ᵥ _ = _
  rw [show does 1 ([[]] : Branch g) = 1 by simp [does, runNum, ract], one_mulVec]

theorem the_lines (H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ) : AsTheInputsSay eps heps T hT H ↔ ∀ i, Line eps heps T hT H i :=
  ⟨fun h i => by fin_cases i; exacts [h.net, h.names, h.noRun, h.one, h.stays], fun h => ⟨⟨h 0, h 1, h 2, h 3⟩, h 4⟩⟩

include heps hT in
theorem shares_keep_the_lines : AsTheInputsSay eps heps T hT fun _ g P M => M.of eps (T g) P :=
  (the_five_and_no_more eps heps T hT _).2 fun _ _ _ _ _ => rfl

include heps hT in
/-- Two rings, one reading twice what the other does, and the question which ring: four in five, and one in five. If the rings read alike, one in two. -/
theorem four_in_five : ∃ (P : Prep 2) (M : Full eps (T 2) 2), M.of eps (T 2) P 0 = 4 / 5 ∧ M.of eps (T 2) P 1 = 1 / 5 ∧ M.of eps (T 2) (ones 2 (by norm_num)) 0 = 1 / 2 := by
  obtain ⟨P, hP⟩ := every_doubled_number_is_a_familys (fun r : Fin 2 => if r = 0 then (2 : GaussianInt) else 1)
  have two : GaussianInt.toComplex 2 = 2 := map_ofNat _ 2
  have e0 : famNum P 0 = 4 := by rw [hP]; simp [two]; norm_num
  have e1 : famNum P 1 = 2 := by rw [hP]; simp
  obtain ⟨W, hW⟩ := which_ring_is_it eps heps T hT 2
  have Pn : famNum P ≠ 0 := fun z => by have := congrFun z 1; rw [e1] at this; simp at this
  have size : ∀ r, W.of eps (T 2) ⟨P, Pn⟩ r = if r = 0 then 4 / 5 else 1 / 5 := fun r => by
    rw [of_vec eps heps (T 2) (hT 2), hW]
    fin_cases r <;> simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, e0, e1] <;> norm_num
  refine ⟨⟨P, Pn⟩, W, by rw [size]; simp, by rw [size]; simp, ?_⟩
  rw [of_vec eps heps (T 2) (hT 2), hW]
  simp only [ones_num]
  simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.single_apply, Finset.filter_eq]

theorem listed {o o' : Fin k} {x x' : Fin j} : finProdFinEquiv (o', x') < finProdFinEquiv (o, x) ↔ o' < o ∨ o' = o ∧ x' < x := by
  simp only [Fin.lt_def, finProdFinEquiv_apply_val, Fin.ext_iff]
  have a := x.2; have b := x'.2
  constructor
  · intro h
    rcases lt_trichotomy (o' : ℕ) o with c | c | c
    · exact Or.inl c
    · right; rw [c] at h; exact ⟨c, by omega⟩
    · have : j * (o + 1) ≤ j * o' := Nat.mul_le_mul_left _ c
      rw [mul_add] at this; omega
  · rintro (c | ⟨c, d⟩)
    · have : j * (o' + 1) ≤ j * o := Nat.mul_le_mul_left _ c
      rw [mul_add] at this; omega
    · rw [c]; omega

include heps hT in
theorem share_pos_or_none {g : ℕ} (P : Prep g) (M : Full eps (T g) k) (o : Fin k) : 0 ≤ M.of eps (T g) P o :=
  share_nonneg eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ _

include heps hT in
theorem blind_keeps : ∀ i ≠ 0, Line eps heps T hT (blind eps T) i := by
  have w := shares_keep_the_lines eps heps T hT
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · intro k g P M s o; simp only [blind]; split_ifs; exacts [w.names _ _ _ _ _ _, w.names _ _ _ _ _ _]
  · intro k g P M o e; simp only [blind]; split_ifs; exacts [w.noRun _ _ _ _ _ e, w.noRun _ _ _ _ _ e]
  · intro k g P M; simp only [blind]; split_ifs; exacts [w.one _ _ _ _, w.one _ _ _ _]
  · intro k j g P M R o; simp only [blind]; split_ifs; exacts [w.stays _ _ _ _ _ _ _, w.stays _ _ _ _ _ _ _]

include heps hT in
theorem halfByName_keeps : ∀ i ≠ 2, Line eps heps T hT (halfByName eps T) i := by
  have w := shares_keep_the_lines eps heps T hT
  have some : ∀ {k g : ℕ} (P : Prep g) (_ : Full eps (T g) k), (k : ℝ) ≠ 0 := fun {k g} P M h => by
    have k0 : k = 0 := by exact_mod_cast h
    subst k0
    simpa using w.one 0 g P M
  intro i hi
  fin_cases i
  · intro k g P M M' e; funext o; simp only [halfByName]; rw [congrFun (w.net k g P M M' e) o]
  · intro k g P M s o; simp only [halfByName]; rw [w.names k g P M s o]
  · exact absurd rfl hi
  · intro k g P M; simp only [halfByName]
    rw [← Finset.sum_div, Finset.sum_add_distrib, w.one k g P M, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel (some P M)]; norm_num
  · intro k j g P M R o; simp only [halfByName]
    have kj := some P (M.andThen eps heps (T g) (hT g) R)
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← w.stays k j g P M R o, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at kj ⊢
    have k0 : (k : ℝ) ≠ 0 := left_ne_zero_of_mul kj
    have j0 : (j : ℝ) ≠ 0 := right_ne_zero_of_mul kj
    field_simp

include heps hT in
theorem firstOnTheList_one (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) : ∑ o, firstOnTheList eps T k g P M o = 1 := by
  classical
  have w := shares_keep_the_lines eps heps T hT
  let A : Finset (Fin k) := Finset.univ.filter fun o => M.of eps (T g) P o ≠ 0
  have ne : A.Nonempty := by
    by_contra h
    have : ∀ o, M.of eps (T g) P o = 0 := fun o => by_contra fun c => h ⟨o, Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩⟩
    have := w.one k g P M
    simp_all
  have m := (Finset.mem_filter.1 (A.min'_mem ne)).2
  have below : ∀ o < A.min' ne, M.of eps (T g) P o = 0 := fun o h => by_contra fun c => absurd (A.min'_le o (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)) (not_le.2 h)
  rw [Finset.sum_eq_single (A.min' ne)]
  · exact if_pos ⟨m, below⟩
  · intro o _ hne
    refine if_neg fun ⟨a, b⟩ => ?_
    rcases lt_or_gt_of_ne hne with c | c
    · exact a (below o c)
    · exact m (b _ c)
  · simp

include heps hT in
theorem firstOnTheList_keeps : ∀ i ≠ 1, Line eps heps T hT (firstOnTheList eps T) i := by
  classical
  have w := shares_keep_the_lines eps heps T hT
  intro i hi
  fin_cases i
  · intro k g P M M' e; funext o; simp only [firstOnTheList]; rw [show M.of eps (T g) P = M'.of eps (T g) P from w.net k g P M M' e]
  · exact absurd rfl hi
  · intro k g P M o e; exact if_neg fun h => h.1 (w.noRun k g P M o e)
  · exact firstOnTheList_one eps heps T hT
  · intro k j g P M R o
    let B := M.andThen eps heps (T g) (hT g) R
    have nought : ∀ o, M.of eps (T g) P o = 0 ↔ ∀ x, B.of eps (T g) P (finProdFinEquiv (o, x)) = 0 := fun o => by
      have s : M.of eps (T g) P o = ∑ x, B.of eps (T g) P (finProdFinEquiv (o, x)) := w.stays k j g P M R o
      rw [s, Finset.sum_eq_zero_iff_of_nonneg fun x _ => share_pos_or_none eps heps T hT P B _]; simp
    have none : ∀ o', ¬ (M.of eps (T g) P o' ≠ 0 ∧ ∀ o'' < o', M.of eps (T g) P o'' = 0) → ∀ x, firstOnTheList eps T (k * j) g P B (finProdFinEquiv (o', x)) = 0 := fun o' no x => by
      refine if_neg fun ⟨a, b⟩ => no ⟨fun z => a ((nought o').1 z x), fun o'' lt => (nought o'').2 fun x' => b _ (listed.2 (Or.inl lt))⟩
    by_cases yes : M.of eps (T g) P o ≠ 0 ∧ ∀ o' < o, M.of eps (T g) P o' = 0
    · have all := firstOnTheList_one eps heps T hT (k * j) g P B
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single o] at all
      · exact (if_pos yes).trans all.symm
      · intro o' _ hne
        refine Finset.sum_eq_zero fun x _ => none o' (fun ⟨a, b⟩ => ?_) x
        rcases lt_or_gt_of_ne hne with c | c
        · exact a (yes.2 o' c)
        · exact yes.1 (b o c)
      · simp
    · exact (if_neg yes).trans (Finset.sum_eq_zero fun x _ => none o yes x).symm

include heps hT in
/-- **Each of the five is needed.** Leave out any one of them, and there is a rule that keeps the other four and does not give the shares. Without `net`, an apparatus that does not look at what was
prepared. Without `names`, the first answer on the list always comes. Without `noRun`, names on the list come even where no run leads to them. Without `one`, nothing ever comes. Without
`stays`, the fourth power (Sib, 81). -/
theorem each_is_needed (i : Fin 5) : ∃ H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ, (∀ i' ≠ i, Line eps heps T hT H i') ∧ ¬ Line eps heps T hT H i ∧
    ∃ (P : Prep 2) (M : Full eps (T 2) 2) (o : Fin 2), H 2 2 P M o ≠ M.of eps (T 2) P o := by
  obtain ⟨P, M, a, b, c⟩ := four_in_five eps heps T hT
  have key : ∀ H : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℝ, (∀ i' ≠ i, Line eps heps T hT H i') → (∃ (P : Prep 2) (M : Full eps (T 2) 2) (o : Fin 2), H 2 2 P M o ≠ M.of eps (T 2) P o) →
      (∀ i' ≠ i, Line eps heps T hT H i') ∧ ¬ Line eps heps T hT H i ∧ ∃ (P : Prep 2) (M : Full eps (T 2) 2) (o : Fin 2), H 2 2 P M o ≠ M.of eps (T 2) P o := fun H h ⟨P, M, o, n⟩ =>
    ⟨h, fun l => n (in_every_trial eps heps T hT ((the_lines eps heps T hT H).2 fun i' => by by_cases e : i' = i; exacts [e ▸ l, h i' e]) 2 2 P M o), P, M, o, n⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, key _ (blind_keeps eps heps T hT) ⟨P, M, 0, ?_⟩⟩
    rw [blind, dif_pos (by norm_num), c, a]; norm_num
  · refine ⟨_, key _ (firstOnTheList_keeps eps heps T hT) ⟨P, M, 0, ?_⟩⟩
    rw [firstOnTheList, if_pos ⟨by rw [a]; norm_num, fun o h => absurd h (Fin.not_lt_zero o)⟩, a]; norm_num
  · refine ⟨_, key _ (halfByName_keeps eps heps T hT) ⟨P, M, 0, ?_⟩⟩
    rw [halfByName, a]; norm_num
  · refine ⟨fun _ _ _ _ _ => 0, key _ (fun i' hi => ?_) ⟨P, M, 0, by rw [a]; norm_num⟩⟩
    have c' : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 4 := by omega
    rcases c' with rfl | rfl | rfl | rfl
    · intro _ _ _ _ _ _; rfl
    · intro _ _ _ _ _ _; rfl
    · intro _ _ _ _ _ _; rfl
    · intro _ _ _ _ _ _ _; simp
  · have s := only_the_staying_shuts_out_the_fourth_power eps heps T hT
    refine ⟨fourth eps T, key _ (fun i' hi => ?_) s.2⟩
    have c' : i' = 0 ∨ i' = 1 ∨ i' = 2 ∨ i' = 3 := by omega
    rcases c' with rfl | rfl | rfl | rfl
    exacts [s.1.net, s.1.names, s.1.noRun, s.1.one]

end APFBuilder.InPlace
