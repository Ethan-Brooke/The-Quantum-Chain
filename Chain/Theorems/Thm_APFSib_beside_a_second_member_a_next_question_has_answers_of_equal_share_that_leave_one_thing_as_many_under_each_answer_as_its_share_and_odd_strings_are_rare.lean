/-
name: APFSib_beside_a_second_member_a_next_question_has_answers_of_equal_share_that_leave_one_thing_as_many_under_each_answer_as_its_share_and_odd_strings_are_rare
title: Beside a second member, a next question has answers of equal share that leave one thing, as many under each answer as its share, and odd strings are rare
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the weak links one by one, Closet 827903b6e, 22 December 2026, on the author's word to him of 19:08, "Back to work - let's strengthen the weak links"; research, carried under
 record 196. Definitions are placed apart from theorems. One bound letter is renamed, as the gate asks. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. out_and_home: an answer's own bill is that of all its round trips, out by any of its runs and home by any. With a record of which run, only the trips that come home as they went are left.
 2. the_places_are_records: beside a second member there is a next question with c answers of share one in c, all leaving one and the same vector, the rest of share nought, and as many of
    the c under each first answer as its share says.
 3. alike_if_they_leave_one_thing: answers that leave the same vector have the same count, by any count that keeps `Counts`.
 4. how_rare_the_odd_ones_are: of the strings of N answers, those in which an answer is off its share by d or more, d at most one half, come at most 2 exp(-N d^2) of the time.
 5. they_are_not_none: a string whose every answer has some share comes.
note: In 2 the answers of the next question are labels, one branch to each. That each label is kept as a physical record is not shown (Auditor 295, `recordControl`). That a trial is run so is a reading, and is not ruled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RoundTripsOutByOneRunAndHomeByAnother
import Theorems.Thm_APFSib_a_count_of_ways_that_no_process_without_a_record_changes_and_whose_parts_over_the_rings_come_to_the_whole_is_the_size_of_their_number_but_for_a_unit
import Definitions.Def_APFSib_WhatIsAskedOfACountOfWaysAndTheSizeOfAFamily

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k n : ℕ}

section trips

variable (eps : ℝ) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include hT in
/-- **72. Out by any way, home by any way.** An answer's own bill is that of all its round trips. If instead a record is kept of which run was
run, each run is an answer by itself, and only those trips are left that come home the way they went out. -/
theorem out_and_home (S : Branch n) (P : List (Outs n)) :
    ownScore eps T S P = (S.map fun w' => (S.map fun w => roundTrips eps T P w' w).sum).sum ∧
      (S.map fun w => ownScore eps T [w] P).sum = (S.map fun w => roundTrips eps T P w w).sum := by
  refine ⟨?_, rfl⟩
  have num : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  have inner : ∀ (w' : List (RMove n)) (R : Branch n), (R.map fun w => roundTrips eps T P w' w).sum = eps * twoEnded (famNum P) (ract w' *ᵥ famNum P) (runNum R) := fun w' R => by
    induction R with
    | nil => simp [runNum]
    | cons w R ih =>
        rw [List.map_cons, List.sum_cons, ih, roundTrips, runScore_eq eps T hT, endsAfter_num, num, num, show runNum (w :: R) = ract w + runNum R from rfl, map_add]; ring
  have outer : ∀ R : Branch n, (R.map fun w' => eps * twoEnded (famNum P) (ract w' *ᵥ famNum P) (runNum S)).sum = eps * twoEnded (famNum P) (runNum R *ᵥ famNum P) (runNum S) := fun R => by
    induction R with
    | nil => simp [runNum, twoEnded_zero_out]
    | cons w R ih => rw [List.map_cons, List.sum_cons, ih, show runNum (w :: R) = ract w + runNum R from rfl, add_mulVec, twoEnded_add_out]; ring
  simp only [inner]
  rw [outer, ownScore, runScore_eq eps T hT, endsAfter_num]

end trips

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **73. The places are records that the occupant can make.** Take any preparation and any asking. There is a second member to hold beside it,
and a question to ask next, whose answers are these: `c` of them, each with one share in `c`, and all leaving one and the same thing; and the
rest with none. An answer of the first asking has as many of the `c` under it as its share says. So each place on the wheel is a record. -/
theorem the_places_are_records (P : Prep n) (M : Full eps (T n) k) : ∃ m : ℕ, ∃ hm : 1 ≤ m, ∃ j : ℕ, ∃ R : Later eps (T (n * m)) k j, ∃ c : ℕ, 1 ≤ c ∧
    ∃ place : Fin c → Fin k × Fin j, Function.Injective place ∧ ∃ u : Fin (n * m) → ℂ,
      let W := (M.alongside eps heps T hT m).andThen eps heps (T (n * m)) (hT _) R
      (∀ q, does W.L (W.S (finProdFinEquiv (place q))) *ᵥ famNum (besideIt P (ones m hm)).1 = u ∧
        W.of eps (T (n * m)) (besideIt P (ones m hm)) (finProdFinEquiv (place q)) = 1 / c) ∧
      (∀ z, z ∉ Set.range place → W.of eps (T (n * m)) (besideIt P (ones m hm)) (finProdFinEquiv z) = 0) ∧
      ∀ o, M.of eps (T n) P o = ((Finset.univ.filter fun q => (place q).1 = o).card : ℝ) / c := by
  classical
  obtain ⟨m, hm, j, R, live, c, u, hc, hs, hu⟩ := evened_out eps heps T hT P M
  have c0 : (c : ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  let L : Finset (Fin k × Fin j) := Finset.univ.filter fun z => z.2 ∈ live z.1
  have fib : ∀ o, (L.filter fun z => z.1 = o).card = (live o).card := fun o => by
    refine Finset.card_bij (fun z _ => z.2) (fun z hz => ?_) (fun z hz z' hz' e => ?_) fun x hx => ⟨(o, x), ?_, rfl⟩
    · obtain ⟨a, rfl⟩ := Finset.mem_filter.1 hz; exact (Finset.mem_filter.1 a).2
    · exact Prod.ext ((Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hz').2.symm) e
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have card : L.card = c := by
    have one : ∑ o, M.of eps (T n) P o = 1 := M.all (alone P)
    simp only [hs] at one
    rw [← Finset.sum_div, div_eq_one_iff_eq c0] at one
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp only [fib]; exact_mod_cast one
  let e : Fin c ≃ L := (finCongr card.symm).trans L.equivFin.symm
  let W := (M.alongside eps heps T hT m).andThen eps heps (T (n * m)) (hT _) R
  have left : ∀ z : Fin k × Fin j, does W.L (W.S (finProdFinEquiv z)) *ᵥ famNum (besideIt P (ones m hm)).1 = if z.2 ∈ live z.1 then u else 0 := fun z => by
    show does (R.L * _) (through (R.S (finProdFinEquiv.symm (finProdFinEquiv z)).1 (finProdFinEquiv.symm (finProdFinEquiv z)).2) _ [[]]) *ᵥ _ = _
    rw [Equiv.symm_apply_apply, does_through, ← mulVec_mulVec]; exact hu z.1 z.2
  have sh : ∀ z, W.of eps (T (n * m)) (besideIt P (ones m hm)) (finProdFinEquiv z) =
      if z.2 ∈ live z.1 then (star u ⬝ᵥ u).re / (star (famNum (besideIt P (ones m hm)).1) ⬝ᵥ famNum (besideIt P (ones m hm)).1).re else 0 := fun z => by
    rw [of_vec eps heps (T (n * m)) (hT _), left]; split_ifs <;> simp
  have each : (star u ⬝ᵥ u).re / (star (famNum (besideIt P (ones m hm)).1) ⬝ᵥ famNum (besideIt P (ones m hm)).1).re = 1 / c := by
    have one : ∑ z, W.of eps (T (n * m)) (besideIt P (ones m hm)) z = 1 := W.all (alone (besideIt P (ones m hm)))
    rw [← Equiv.sum_comp finProdFinEquiv] at one
    simp only [sh] at one
    rw [← Finset.sum_filter, Finset.sum_const, show (Finset.univ.filter fun z : Fin k × Fin j => z.2 ∈ live z.1).card = c from card, nsmul_eq_mul] at one
    rw [eq_div_iff c0, mul_comm]; exact one
  have mem : ∀ q, (e q : Fin k × Fin j).2 ∈ live (e q : Fin k × Fin j).1 := fun q => (Finset.mem_filter.1 (e q).2).2
  refine ⟨m, hm, j, R, c, hc, fun q => (e q : Fin k × Fin j), fun q q' h => e.injective (Subtype.ext h), u, fun q => ⟨?_, ?_⟩, fun z hz => ?_, fun o => ?_⟩
  · exact (left _).trans (if_pos (mem q))
  · exact (sh _).trans ((if_pos (mem q)).trans each)
  · refine (sh z).trans (if_neg fun h => hz ?_)
    exact ⟨e.symm ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, by simp⟩
  · rw [hs, ← fib]; congr 2
    refine (Finset.card_bij (fun q _ => (e q : Fin k × Fin j)) (fun q hq => ?_) (fun q _ q' _ h => e.injective (Subtype.ext h)) fun z hz => ?_).symm
    · exact Finset.mem_filter.2 ⟨(e q).2, (Finset.mem_filter.1 hq).2⟩
    · obtain ⟨a, b⟩ := Finset.mem_filter.1 hz
      exact ⟨e.symm ⟨z, a⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using b⟩, by simp⟩

/-- Records that leave one and the same thing count alike, by any count that keeps the three conditions of 69. So do the places. -/
theorem alike_if_they_leave_one_thing (Q : ∀ n : ℕ, List (Outs n) → ℝ) (h : Counts Q) (L : ℕ) (hL : 1 ≤ L) (S S' : Branch n) (P : List (Outs n))
    (one : does L S *ᵥ famNum P = does L S' *ᵥ famNum P) : Q n (endsAfter S P) = Q n (endsAfter S' P) := by
  have L0 : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  refine h.same_number _ _ ?_
  rw [endsAfter_num, endsAfter_num]
  rw [does, does, smul_mulVec, smul_mulVec] at one
  have := congrArg (fun v => (L : ℂ) • v) one
  simpa [smul_smul, L0] using this

include heps hT in
/-- The strings of a long record, weighed by `exp (s (count - N p))`: member by member, a power. -/
theorem weighed (P : Prep n) (M : Full eps (T n) k) (o : Fin k) (s : ℝ) (N : ℕ) :
    ∑ z, (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z * Real.exp (s * ((said N z).count o - N * M.of eps (T n) P o)) =
      (M.of eps (T n) P o * Real.exp (s * (1 - M.of eps (T n) P o)) + (1 - M.of eps (T n) P o) * Real.exp (-(s * M.of eps (T n) P o))) ^ N := by
  have one : ∑ x, M.of eps (T n) P x = 1 := M.all (alone P)
  simp only [of_ofMany]
  set p := M.of eps (T n) P o
  induction N with
  | zero => show ∑ z : Fin 1, _ = _; rw [Fin.sum_univ_one]; simp [said]
  | succ N ih =>
      have go := Equiv.sum_comp (finProdFinEquiv (m := k) (n := rings k N))
        fun z => ((said (N + 1) z).map (M.of eps (T n) P)).prod * Real.exp (s * ((said (N + 1) z).count o - ((N + 1 : ℕ) : ℝ) * p))
      refine go.symm.trans ?_
      have inner : ∀ x, ∑ y, ((said (N + 1) (finProdFinEquiv (x, y))).map (M.of eps (T n) P)).prod *
          Real.exp (s * ((said (N + 1) (finProdFinEquiv (x, y))).count o - ((N + 1 : ℕ) : ℝ) * p)) =
          (M.of eps (T n) P x * Real.exp (-(s * p)) + (if x = o then M.of eps (T n) P x else 0) * (Real.exp (s * (1 - p)) - Real.exp (-(s * p)))) *
            ∑ y, ((said N y).map (M.of eps (T n) P)).prod * Real.exp (s * ((said N y).count o - N * p)) := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [said_next, List.map_cons, List.prod_cons, List.count_cons]
        by_cases a : x = o
        · subst a
          rw [if_pos rfl, show s * ((((said N y).count x + if (x == x) = true then 1 else 0 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) * p) =
            s * (1 - p) + s * ((said N y).count x - N * p) by simp; ring, Real.exp_add]; ring
        · rw [if_neg a, show s * ((((said N y).count o + if (x == o) = true then 1 else 0 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ) * p) =
            -(s * p) + s * ((said N y).count o - N * p) by simp [a]; ring, Real.exp_add]; ring
      rw [Fintype.sum_prod_type]; simp only [inner]
      rw [← Finset.sum_mul, ih, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, one, Finset.sum_ite_eq' Finset.univ o, if_pos (Finset.mem_univ _), pow_succ]
      ring

theorem one_member (p s : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hs : |s| ≤ 1) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-(s * p)) ≤ Real.exp (s ^ 2 / 4) := by
  have q0 : 0 ≤ 1 - p := by linarith
  have a1 : |s * (1 - p)| ≤ 1 := by rw [abs_mul, abs_of_nonneg q0]; nlinarith [abs_nonneg s]
  have a2 : |(-(s * p))| ≤ 1 := by rw [abs_neg, abs_mul, abs_of_nonneg p0]; nlinarith [abs_nonneg s]
  have b1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a1)).2
  have b2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le a2)).2
  have c1 := mul_le_mul_of_nonneg_left (show Real.exp (s * (1 - p)) ≤ 1 + s * (1 - p) + (s * (1 - p)) ^ 2 by linarith) p0
  have c2 := mul_le_mul_of_nonneg_left (show Real.exp (-(s * p)) ≤ 1 + -(s * p) + (-(s * p)) ^ 2 by linarith) q0
  have d : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have e := Real.add_one_le_exp (s ^ 2 / 4)
  have f : p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2) + (1 - p) * (1 + -(s * p) + (-(s * p)) ^ 2) = 1 + s ^ 2 * (p * (1 - p)) := by ring
  nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg s)]

include heps hT in
/-- **74. How rare the odd ones are.** Ask `N` members the same and keep every record. Of all the strings, each as often as the account says, those
in which an answer's proportion is off its share by `δ` or more are at most `2 exp (- N δ²)`. -/
theorem how_rare_the_odd_ones_are (P : Prep n) (M : Full eps (T n) k) (N : ℕ) (hN : 1 ≤ N) (W : Full eps (T (rings n N)) (rings k N))
    (hW : W = M.ofMany eps heps T hT N ∨ W = M.inARow eps heps T hT N) (κ : Marks (rings k N)) (hκ : ByItsAccount eps T (many P N) W κ) (o : Fin k)
    (δ : ℝ) (d0 : 0 < δ) (d1 : δ ≤ 1 / 2) :
    (∑ z, if δ ≤ |((said N z).count o : ℝ) / N - M.of eps (T n) P o| then κ.howOften z else 0) ≤ 2 * Real.exp (-(N * δ ^ 2)) := by
  have a : ∀ z, κ.howOften z = (M.ofMany eps heps T hT N).of eps (T (rings n N)) (many P N) z := fun z => by
    rw [(by_its_account eps heps T hT _ _).2 κ hκ]
    rcases hW with rfl | rfl
    · rfl
    · exact of_inARow eps heps T hT P M N z
  have pos := κ.every_answer_has_a_how_often.2.2.2
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  set p := M.of eps (T n) P o
  have p0 : 0 ≤ p := share_nonneg eps heps (T n) (hT n) 1 M.L le_rfl M.hL _ (alone P)
  have p1 : p ≤ 1 := by
    have one : ∑ x, M.of eps (T n) P x = 1 := M.all (alone P)
    rw [← one]; exact Finset.single_le_sum (f := fun x => M.of eps (T n) P x) (fun x _ => share_nonneg eps heps (T n) (hT n) 1 M.L le_rfl M.hL _ (alone P)) (Finset.mem_univ o)
  -- one side at a time
  have side : ∀ s : ℝ, |s| = 2 * δ → ∑ z, κ.howOften z * Real.exp (s * ((said N z).count o - N * p)) ≤ Real.exp (N * δ ^ 2) := fun s hs => by
    simp only [a]
    rw [weighed]
    have sq : s ^ 2 / 4 = δ ^ 2 := by rw [← sq_abs, hs]; ring
    refine (pow_le_pow_left₀ (by have := share_nonneg eps heps (T n) (hT n) 1 M.L le_rfl M.hL [M.S o] (alone P); exact add_nonneg (mul_nonneg p0 (Real.exp_pos _).le) (mul_nonneg (by linarith) (Real.exp_pos _).le))
      (one_member p s p0 p1 (by rw [hs]; linarith)) N).trans ?_
    rw [sq, ← Real.exp_nat_mul]
  have term : ∀ z, (if δ ≤ |((said N z).count o : ℝ) / N - p| then κ.howOften z else 0) ≤
      Real.exp (-(2 * N * δ ^ 2)) * (κ.howOften z * Real.exp ((2 * δ) * ((said N z).count o - N * p)) + κ.howOften z * Real.exp ((-(2 * δ)) * ((said N z).count o - N * p))) := fun z => by
    split_ifs with h
    · set c : ℝ := ((List.count o (said N z) : ℕ) : ℝ)
      have e : c / N - p = (c - N * p) / N := by field_simp
      rw [e, abs_div, abs_of_pos N0, le_div_iff₀ N0] at h
      have big : Real.exp (2 * N * δ ^ 2) ≤ Real.exp ((2 * δ) * (c - N * p)) + Real.exp ((-(2 * δ)) * (c - N * p)) := by
        rcases le_abs.1 h with u | u
        · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_left big (mul_nonneg (Real.exp_pos (-(2 * N * δ ^ 2))).le (pos z))
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      linarith
    · exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (pos z) (Real.exp_pos _).le) (mul_nonneg (pos z) (Real.exp_pos _).le))
  refine (Finset.sum_le_sum fun z _ => term z).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have u := add_le_add (side (2 * δ) (abs_of_pos (by linarith))) (side (-(2 * δ)) (by rw [abs_neg]; exact abs_of_pos (by linarith)))
  refine (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← two_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring

include heps hT in
/-- **75. They are not none.** If each answer in a string has some share, the string comes, however odd its proportions. The string of one
answer over and over is one of them. So a proof that no odd record is ever kept would be a proof against quantum theory. -/
theorem they_are_not_none (P : Prep n) (M : Full eps (T n) k) (N : ℕ) (W : Full eps (T (rings n N)) (rings k N))
    (hW : W = M.ofMany eps heps T hT N ∨ W = M.inARow eps heps T hT N) (κ : Marks (rings k N)) (hκ : ByItsAccount eps T (many P N) W κ) (z : Fin (rings k N))
    (h : ∀ o ∈ said N z, M.of eps (T n) P o ≠ 0) : κ.howOften z ≠ 0 ∧ ∃ t, κ.comes t = z := by
  have a : κ.howOften z = ((said N z).map (M.of eps (T n) P)).prod := by
    rw [(by_its_account eps heps T hT _ _).2 κ hκ, ← of_ofMany eps heps T hT P M N z]
    rcases hW with rfl | rfl
    · rfl
    · exact of_inARow eps heps T hT P M N z
  have b : κ.howOften z ≠ 0 := by
    rw [a, Ne, List.prod_eq_zero_iff, List.mem_map]
    rintro ⟨o, ho, z0⟩; exact h o ho z0
  refine ⟨b, ?_⟩
  by_contra c
  push Not at c
  exact b (κ.howOften_never z c)

end APFSib.ClosingOnTheOccupant
