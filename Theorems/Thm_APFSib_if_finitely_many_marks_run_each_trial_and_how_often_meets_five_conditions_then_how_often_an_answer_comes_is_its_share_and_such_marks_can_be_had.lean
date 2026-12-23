/-
name: APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had
title: If finitely many marks run each trial, and how often meets five conditions, then how often an answer comes is its share, and such marks can be had
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, three packets on chance, Closet 81079bedc, 97ebe3d91 and d076520d4, 22 December 2026, on the author's words to him of 16:56, "I do read it that way",
 17:44, "we have that or can prove it - the answer that pays nothing", and 17:55, "derive that answers have chances"; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. loop_comes, loop_howOften: a loop of 2b crosses, with one place drawn, comes round, and an answer read off the place comes as often as it has places.
 2. the_start_can_matter: two marks, each drawn when the other is not; begun one way an answer always comes, and begun the other way never.
 3. how_often_is_the_share: with marks that meet `RunByMarks`, the long run of each answer's comings is the trace rule.
 4. every_trial_can_be_run_by_marks: there are such marks for every trial.
note: In 4 the shares are put into the loops. That a trial, run over and over, is run by finitely many marks and nothing else is a reading, and is not ruled. By 2 it is the
 condition `whole`, and not the marks, that makes a how often belong to the trial. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks
import Theorems.Thm_APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike
import Theorems.Thm_APFSib_every_answer_read_off_finitely_many_marks_comes_a_fixed_fraction_of_the_time_and_the_fractions_sum_to_one
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Definitions.Def_APFSib_HowOftenAnAnswerOfMarksComes

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k j : ℕ} (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

theorem place_goes_on (b : ℕ) (hb : 1 ≤ b) (q : ℕ) : finRotate b (placeAt b hb q) = placeAt b hb (q + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [finRotate_apply]; apply Fin.ext
  simp [placeAt, Fin.val_add]

theorem loop_drawn (b : ℕ) (hb : 1 ≤ b) (r : Fin b → Fin k) (q : ℕ) :
    ((loop b hb r).drawnAt (2 * q) = fun i => xor (decide (i.1 = placeAt b hb q)) (!i.2)) ∧
      (loop b hb r).drawnAt (2 * q + 1) = fun i => if i.2 then decide (i.1 = placeAt b hb q) else !decide (i.1 = placeAt b hb (q + 1)) := by
  have succ : ∀ t, (loop b hb r).drawnAt (t + 1) = (loop b hb r).next ((loop b hb r).drawnAt t) := fun t => Function.iterate_succ_apply' _ _ _
  have back : ∀ i : Fin b, ∀ q, ((finRotate b).symm i = placeAt b hb q) ↔ i = placeAt b hb (q + 1) := fun i q => by
    rw [Equiv.symm_apply_eq, place_goes_on]
  have bd : ∀ (i : Fin b) q, decide ((finRotate b).symm i = placeAt b hb q) = decide (i = placeAt b hb (q + 1)) := fun i q => decide_eq_decide.2 (back i q)
  have odd : ∀ q, ((loop b hb r).drawnAt (2 * q) = fun i => xor (decide (i.1 = placeAt b hb q)) (!i.2)) →
      (loop b hb r).drawnAt (2 * q + 1) = fun i => if i.2 then decide (i.1 = placeAt b hb q) else !decide (i.1 = placeAt b hb (q + 1)) := fun q h => by
    rw [succ, h]; funext i; obtain ⟨i, c⟩ := i
    cases c
    · show (!(xor (decide ((finRotate b).symm i = placeAt b hb q)) (!true) || false)) = !decide (i = placeAt b hb (q + 1))
      rw [bd]; simp
    · show (!(xor (decide (i = placeAt b hb q)) (!false) || false)) = decide (i = placeAt b hb q)
      simp
  induction q with
  | zero =>
      have z : (loop b hb r).drawnAt (2 * 0) = fun i => xor (decide (i.1 = placeAt b hb 0)) (!i.2) := by
        funext i; show xor (decide (i.1 = ⟨0, hb⟩)) (!i.2) = _
        rw [show placeAt b hb 0 = ⟨0, hb⟩ from Fin.ext (Nat.zero_mod b)]
      exact ⟨z, odd 0 z⟩
  | succ q ih =>
      have z : (loop b hb r).drawnAt (2 * (q + 1)) = fun i => xor (decide (i.1 = placeAt b hb (q + 1))) (!i.2) := by
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, succ, ih.2]; funext i; obtain ⟨i, c⟩ := i
        cases c
        · show (!(decide ((finRotate b).symm i = placeAt b hb q) || false)) = xor (decide (i = placeAt b hb (q + 1))) (!false)
          rw [bd]; simp
        · show (!((!decide (i = placeAt b hb (q + 1))) || false)) = xor (decide (i = placeAt b hb (q + 1))) (!true)
          simp
      exact ⟨z, odd _ z⟩

theorem loop_comes (b : ℕ) (hb : 1 ≤ b) (r : Fin b → Fin k) (t : ℕ) : (loop b hb r).comes t = r (placeAt b hb (t / 2)) := by
  have at_ : ∀ i, (loop b hb r).drawnAt t (i, true) = decide (i = placeAt b hb (t / 2)) := fun i => by
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · rw [(loop_drawn b hb r q).1, show 2 * q / 2 = q by omega]; simp
    · rw [(loop_drawn b hb r q).2, show (2 * q + 1) / 2 = q by omega]; simp
  have ex : ∃ q, (loop b hb r).drawnAt t (q, true) = true := ⟨placeAt b hb (t / 2), by rw [at_]; simp⟩
  show (if h : ∃ q, (loop b hb r).drawnAt t (q, true) = true then r h.choose else r ⟨0, hb⟩) = _
  rw [dif_pos ex]; congr 1
  have := ex.choose_spec
  rw [at_] at this; exact of_decide_eq_true this

/-- **46. Any fractions can be had.** In the loop, an answer comes as often as the places read as it, out of all the places. -/
theorem loop_howOften (b : ℕ) (hb : 1 ≤ b) (r : Fin b → Fin k) (o : Fin k) :
    (loop b hb r).howOften o = ((Finset.univ.filter fun x => r x = o).card : ℝ) / b := by
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [(loop b hb r).howOften_eq 0 (2 * b) (by omega) (fun t _ => by
    rw [loop_comes, loop_comes]; congr 1; apply Fin.ext
    simp only [placeAt]; rw [show (t + 2 * b) / 2 = t / 2 + b by omega, Nat.add_mod_right]) o]
  have two : ∀ N, comings (loop b hb r).comes o (2 * N) = 2 * ((Finset.range N).filter fun q => r (placeAt b hb q) = o).card := fun N => by
    induction N with
    | zero => simp [comings]
    | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, comings_succ, comings_succ, ih, loop_comes, loop_comes,
          show 2 * N / 2 = N by omega, show (2 * N + 1) / 2 = N by omega, Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]; ring
        · ring
  have same : ((Finset.range b).filter fun q => r (placeAt b hb q) = o).card = (Finset.univ.filter fun x => r x = o).card := by
    refine Finset.card_bij (fun q _ => placeAt b hb q) (fun q hq => by simpa using (Finset.mem_filter.1 hq).2) (fun q hq q' hq' e => ?_) fun x hx => ?_
    · have := congrArg Fin.val e
      simp only [placeAt] at this
      rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hq).1), Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hq').1)] at this
    · have e : placeAt b hb x = x := Fin.ext (Nat.mod_eq_of_lt x.2)
      exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_range.2 x.2, by rw [e]; exact (Finset.mem_filter.1 hx).2⟩, e⟩
  rw [zero_add, two, show comings (loop b hb r).comes o 0 = 0 by simp [comings], Nat.sub_zero, same]
  push_cast; field_simp

/-- **49. Where the marks start can matter.** Two marks, each drawn when the other is not. Begun one way the first is always drawn, and begun
the other way it never is. So that a how often is a fact of the trial, and not of where the marks began, is no theorem of marks. -/
theorem the_start_can_matter : ∃ m m' : Marks 2, m.ι = m'.ι ∧ HEq m.reads m'.reads ∧ HEq m.answer m'.answer ∧ m.howOften 1 = 1 ∧ m'.howOften 1 = 0 := by
  let two : (Fin 2 → Bool) → Marks 2 := fun s => ⟨Fin 2, inferInstance, inferInstance, ![[1], [0]], s, fun s => if s 0 then 1 else 0⟩
  have stay : ∀ s : Fin 2 → Bool, s 1 = !s 0 → ∀ t, (two s).drawnAt t = s := fun s h t => by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [show (two s).drawnAt (t + 1) = (two s).next ((two s).drawnAt t) from Function.iterate_succ_apply' _ _ _, ih]
        funext i; revert i
        show ∀ i : Fin 2, (!((![[1], [0]] : Fin 2 → List (Fin 2)) i).any s) = s i
        intro i; fin_cases i <;> simp [h]
  have com : ∀ s : Fin 2 → Bool, s 1 = !s 0 → ∀ t, (two s).comes t = if s 0 then 1 else 0 := fun s h t => by
    show (two s).answer ((two s).drawnAt t) = _; rw [stay s h]
  refine ⟨two ![true, false], two ![false, true], rfl, HEq.rfl, HEq.rfl, ?_, ?_⟩
  · rw [(two ![true, false]).howOften_eq 0 1 le_rfl (fun t _ => by rw [com _ rfl, com _ rfl]) 1]
    simp [comings, com _ (show (![true, false] : Fin 2 → Bool) 1 = !(![true, false] : Fin 2 → Bool) 0 from rfl)]
  · exact (two ![false, true]).howOften_never 1 fun t => by rw [com _ rfl]; simp

/-- **47. How often an answer comes is its share.** Run any trial over and over by its marks. The long run of each answer's comings is
there, and it is the trace rule. -/
theorem how_often_is_the_share (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) (h : RunByMarks eps heps T hT run)
    (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings (run k g P M).comes o N : ℝ) / N) Filter.atTop (𝓝 (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re) := by
  have c : ChancesOfRuns eps heps T hT fun k g P M o => (run k g P M).howOften o :=
    ⟨fun k g P P' M M' t => funext (h.whole k g P P' M M' t), h.stays, fun k g m P Q M => funext (h.beside k g m P Q M), h.names,
      fun k g P M o e => (run k g P M).howOften_never o (h.noRun k g P M o e), fun k g P M => (run k g P M).every_answer_has_a_how_often.2.2.1⟩
  have e := (the_chance_is_the_share_of_runs eps heps T hT _).1 c k g P M o
  have r : M.of eps (T g) P o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re := (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1
  rw [← r, ← e]
  exact (run k g P M).every_answer_has_a_how_often.1 o

include heps hT in
/-- The shares of a trial's answers are as the places of some loop. -/
theorem shared_out_as_places {g : ℕ} (P : Prep g) (M : Full eps (T g) k) : ∃ b : ℕ, ∃ _ : 1 ≤ b, ∃ r : Fin b → Fin k,
    ∀ o, M.of eps (T g) P o = ((Finset.univ.filter fun x => r x = o).card : ℝ) / b := by
  classical
  choose a d hd _ e using fun o => every_share_is_a_fraction eps heps (T g) (hT g) (part eps heps (T g) (hT g) ⟨k, 1, M.L, fun o => [M.S o], le_rfl, M.hL, M.all⟩ o) (alone P)
  let D := ∏ j, d j
  let A : Fin k → ℕ := fun o => a o * ∏ j ∈ Finset.univ.erase o, d j
  have D1 : 1 ≤ D := Nat.succ_le_of_lt (Finset.prod_pos fun j _ => Nat.lt_of_succ_le (hd j))
  have D0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have eA : ∀ o, M.of eps (T g) P o = (A o : ℝ) / D := fun o => by
    have split : (D : ℝ) = d o * ((∏ j ∈ Finset.univ.erase o, d j : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ o)]
    have p0 : ((∏ j ∈ Finset.univ.erase o, d j : ℕ) : ℝ) ≠ 0 := fun h => D0 (by rw [split, h, mul_zero])
    refine (e o).trans ?_
    rw [split]; simp only [A]; push_cast at p0 ⊢; field_simp
  have sum : ∑ o, A o = D := by
    have tot : ∑ o, (A o : ℝ) / D = 1 := by rw [← Finset.sum_congr rfl fun o _ => eA o]; exact M.all (alone P)
    rw [← Finset.sum_div, div_eq_one_iff_eq D0] at tot
    exact_mod_cast tot
  have fib : ∀ o, (Finset.univ.filter fun x : Fin (∑ o, A o) => (finSigmaFinEquiv.symm x).1 = o).card = A o := fun o => by
    rw [Finset.card_filter, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
    simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ o A, if_pos (Finset.mem_univ _)]
  refine ⟨∑ o, A o, by rw [sum]; exact D1, fun x => (finSigmaFinEquiv.symm x).1, fun o => ?_⟩
  rw [eA, fib, sum]

/-- **48. Such marks can be had.** Every trial can be run by a loop of crosses, and all that is asked in 47 is met. -/
theorem every_trial_can_be_run_by_marks : ∃ run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k, RunByMarks eps heps T hT run := by
  classical
  choose b hb r hr using fun (k g : ℕ) (P : Prep g) (M : Full eps (T g) k) => shared_out_as_places eps heps T hT P M
  let run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k := fun k g P M => loop (b k g P M) (hb k g P M) (r k g P M)
  have e : ∀ k g P (M : Full eps (T g) k) o, (run k g P M).howOften o = M.of eps (T g) P o := fun k g P M o => by
    rw [hr]; exact loop_howOften _ _ _ o
  have w := the_shares_are_chances_of_records eps heps T hT
  refine ⟨run, fun k g P P' M M' h o => ?_, fun k j g P M R o => ?_, fun k g m P Q M o => ?_, fun k g P M s o => ?_, fun k g P M o h t c => ?_⟩
  · rw [e, e]; exact congrFun (w.whole k g P P' M M' h) o
  · simp only [e]; exact w.stays k j g P M R o
  · rw [e, e]; exact congrFun (w.beside k g m P Q M) o
  · rw [e, e]; exact w.names k g P M s o
  · have z : M.of eps (T g) P o = 0 := by rw [of_vec eps heps (T g) (hT g), h]; simp [does, runNum]
    rw [hr, div_eq_zero_iff, or_iff_left (by have := hb k g P M; exact_mod_cast (show b k g P M ≠ 0 by omega))] at z
    have n := Finset.card_eq_zero.1 (by exact_mod_cast z : (Finset.univ.filter fun x => r k g P M x = o).card = 0)
    have m : placeAt (b k g P M) (hb k g P M) (t / 2) ∈ Finset.univ.filter fun x => r k g P M x = o :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (loop_comes _ _ _ t).symm.trans c⟩
    rw [n] at m; exact Finset.notMem_empty _ m

end APFSib.ClosingOnTheOccupant
