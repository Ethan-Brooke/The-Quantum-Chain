/-
name: APFBuilder_marks_that_run_one_twofold_trial_over_and_over_miss_some_string_of_answers_while_the_one_trial_of_many_members_has_every_string_so_its_round_is_long
title: Marks that run one twofold trial over and over miss some string of answers, while the one trial of many members has every string, so its round is long
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 22 December 2026 (builder/628 in the Closet), a check on Sib's reading of rows 4400 and 4403; research under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. one_round_settles_the_rest: two sequences that come round in p steps and are alike for one round are alike ever after.
 2. some_string_never_comes: a sequence of two answers that comes round in p steps misses, from then on, some string of N answers in a row, when 2^N is more than p.
 3. marks_miss_a_string: so do any finitely many marks with two answers, for some N.
 4. a_long_round: an answer that comes one time in b needs a round of b steps or more.
 5. which_ring: asked which of b rings that read alike, there is a trial of b answers, each of share one in b.
 6. runs_in_a_row_are_not_the_trial_of_many: let trials be run by marks as row 4400's `RunByMarks` asks. For each N one trial has 2^N answers, one for each string of N twofold
    answers; by its marks each comes one time in 2^N, and their round has 2^N steps or more. But of the marks that run any one twofold trial, some string never comes in a row.
note: Row 4403 stands as stated. This is a limit on the reading that a trial, run over and over without end, is run by finitely many marks and nothing else: then runs in a row
 do not come as the one trial of many members does. It is no contradiction where the round is longer than any string of answers that can be kept. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks
import Theorems.Thm_APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had
import Definitions.Def_APFSib_HowOftenAnAnswerOfMarksComes
import Theorems.Thm_APFSib_every_answer_read_off_finitely_many_marks_comes_a_fixed_fraction_of_the_time_and_the_fractions_sum_to_one
import Definitions.Def_APFSib_MarksThatRunByThemselvesTheirAnswersAndTheModulatorKnockedByALoopOfFiveCrosses
import Theorems.Thm_APFSib_finitely_many_marks_come_round_the_modulator_in_a_loop_of_five_crosses_after_twenty_steps_and_a_completed_runs_bill_over_the_whole_is_how_often_two_readings_are_alike

set_option autoImplicit false

namespace APFBuilder.RoundAndRound

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.ClosingOnTheOccupant

open scoped ComplexOrder

/-- **1. Once a round has been seen, it settles the rest.** If two such sequences come round in `p` steps from `a` on, and are alike for one round, they are
alike ever after. -/
theorem one_round_settles_the_rest {α : Type*} (x y : ℕ → α) (a p : ℕ) (hp : 1 ≤ p) (hx : ∀ t, a ≤ t → x (t + p) = x t) (hy : ∀ t, a ≤ t → y (t + p) = y t)
    (seen : ∀ t, a ≤ t → t < a + p → x t = y t) : ∀ t, a ≤ t → x t = y t := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      by_cases h : t < a + p
      · exact seen t ht h
      · have e : t = (t - p) + p := by omega
        rw [e, hx _ (by omega), hy _ (by omega)]; exact ih _ (by omega) (by omega)

/-- **2. Some string never comes.** If a sequence of two answers comes round in `p` steps from `a` on, and `2 ^ N` is more than `p`, then some string of `N`
answers never comes in a row from `a` on. -/
theorem some_string_never_comes (x : ℕ → Fin 2) (a p : ℕ) (hp : 1 ≤ p) (round : ∀ t, a ≤ t → x (t + p) = x t) (N : ℕ) (big : p < 2 ^ N) :
    ∃ w : Fin N → Fin 2, ∀ t, a ≤ t → ¬∀ i : Fin N, x (t + i) = w i := by
  classical
  by_contra all
  push Not at all
  -- every string comes, so it comes from one of the `p` places of a round
  have on : Function.Surjective fun (q : Fin p) (i : Fin N) => x (a + q + i) := fun w => by
    obtain ⟨t, ht, h⟩ := all w
    have back : ∀ m s : ℕ, a ≤ s → x (s + m * p) = x s := fun m s hs => by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, round _ (by omega), ih]
    refine ⟨⟨(t - a) % p, Nat.mod_lt _ hp⟩, funext fun i => ?_⟩
    show x (a + (t - a) % p + i) = w i
    rw [← h i, ← back ((t - a) / p) (a + (t - a) % p + i) (by omega)]
    congr 1
    have := Nat.div_add_mod (t - a) p
    have c : (t - a) / p * p = p * ((t - a) / p) := Nat.mul_comm _ _
    show a + (t - a) % p + i + (t - a) / p * p = t + i
    omega
  have := Fintype.card_le_of_surjective _ on
  simp only [Fintype.card_fin, Fintype.card_fun] at this
  omega

/-- **3. So of any marks with two answers,** however many they are: from some step on, some string of answers never comes in a row. -/
theorem marks_miss_a_string (m : Marks 2) : ∃ (a N : ℕ) (w : Fin N → Fin 2), ∀ t, a ≤ t → ¬∀ i : Fin N, m.comes (t + i) = w i := by
  obtain ⟨a, p, hp, h⟩ := m.come_round
  obtain ⟨w, hw⟩ := some_string_never_comes m.comes a p hp (fun t ht => congrArg m.answer (h t ht)) p Nat.lt_two_pow_self
  exact ⟨a, p, w, hw⟩

/-- **4. A how often of one in `b` takes a round of `b` steps or more.** -/
theorem a_long_round {k : ℕ} (m : Marks k) (a p : ℕ) (hp : 1 ≤ p) (round : ∀ t, a ≤ t → m.comes (t + p) = m.comes t) (o : Fin k) (b : ℕ) (hb : 1 ≤ b)
    (h : m.howOften o = 1 / b) : b ≤ p := by
  rw [m.howOften_eq a p hp round o] at h
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [div_eq_div_iff p0 b0, one_mul] at h
  have e : (comings m.comes o (a + p) - comings m.comes o a) * b = p := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos (comings m.comes o (a + p) - comings m.comes o a) with z | z
  · rw [z, zero_mul] at e; omega
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ _ := Nat.mul_le_mul_right b z
      _ = p := e

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **5. Which of `b` rings that read alike:** a trial of `b` answers, each of share one in `b`. -/
theorem which_ring (b : ℕ) (hb : 1 ≤ b) : ∃ W : Full eps (T b) b, ∀ o, W.of eps (T b) (ones b hb) o = 1 / b := by
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  obtain ⟨L, hL, S, hS⟩ := branches_that_do (n := b) (fun o : Fin b => Matrix.single o o (1 : ℂ)) fun o x y => by
    rw [Matrix.single_apply]; split_ifs; exacts [ratParts.one_mem, ratParts.zero_mem]
  have keep : ∑ o, (does L (S o))ᴴ * does L (S o) = 1 := by
    simp only [hS, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
    ext x y
    rw [Matrix.sum_apply, one_apply]
    simp only [Matrix.single_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h]; exact Finset.sum_eq_zero fun o _ => if_neg fun ⟨p, q⟩ => h (p.symm.trans q)
  refine ⟨⟨L, S, hL, (all_iff eps heps (T b) (hT b) L hL S).2 keep⟩, fun o => ?_⟩
  rw [of_vec eps heps (T b) (hT b)]
  show (star (does L (S o) *ᵥ _) ⬝ᵥ (does L (S o) *ᵥ _)).re / _ = _
  have v : does L (S o) *ᵥ famNum (ones b hb).1 = Pi.single o 1 := by
    rw [hS, ones_num]; funext x
    simp only [mulVec, dotProduct, Matrix.single_apply, mul_one, Pi.single_apply]
    by_cases h : x = o
    · subst h; simp
    · rw [if_neg h]; exact Finset.sum_eq_zero fun y _ => if_neg fun ⟨p, _⟩ => h p.symm
  rw [v, ones_num]
  simp [dotProduct, Pi.single_apply]

/-- **6. The two together.** Let trials be run by marks as Sib asks. Hold `N` members of two rings each, all alike, as one member of `2 ^ N` rings, and ask which ring:
one answer for each string of `N` twofold answers. By the marks that run that trial every string comes, one time in `2 ^ N`, and their round has `2 ^ N` steps or more.
But of any one set of marks with two answers, run over and over, some string of some length never comes in a row. So no finite marks that run one twofold
trial over and over give every string of its answers, as the one trial of many members does. -/
theorem runs_in_a_row_are_not_the_trial_of_many (run : ∀ k g : ℕ, Prep g → Full eps (T g) k → Marks k) (h : RunByMarks eps heps T hT run) :
    (∀ N : ℕ, ∃ W : Full eps (T (2 ^ N)) (2 ^ N), let m := run _ _ (ones (2 ^ N) Nat.one_le_two_pow) W
      (∀ o, m.howOften o = 1 / (2 : ℝ) ^ N) ∧ ∀ a p : ℕ, 1 ≤ p → (∀ t, a ≤ t → m.comes (t + p) = m.comes t) → 2 ^ N ≤ p) ∧
    ∀ (P : Prep 2) (M : Full eps (T 2) 2), ∃ (a N : ℕ) (w : Fin N → Fin 2), ∀ t, a ≤ t → ¬∀ i : Fin N, (run 2 2 P M).comes (t + i) = w i := by
  refine ⟨fun N => ?_, fun P M => marks_miss_a_string _⟩
  obtain ⟨W, hW⟩ := which_ring eps heps T hT (2 ^ N) Nat.one_le_two_pow
  have e : ∀ o, (run _ _ (ones (2 ^ N) Nat.one_le_two_pow) W).howOften o = 1 / ((2 ^ N : ℕ) : ℝ) := fun o => by
    have lim := how_often_is_the_share eps heps T hT run h _ _ (ones (2 ^ N) Nat.one_le_two_pow) W o
    have own := (run _ _ (ones (2 ^ N) Nat.one_le_two_pow) W).every_answer_has_a_how_often.1 o
    rw [tendsto_nhds_unique own lim, ← hW o]
    exact ((the_share_is_a_trace eps heps (T (2 ^ N)) (hT _) 1 W.L le_rfl W.hL _ (alone _)).1).symm
  exact ⟨W, fun o => (e o).trans (by push_cast; rfl), fun a p hp round => a_long_round _ a p hp round ⟨0, Nat.two_pow_pos N⟩ _ Nat.one_le_two_pow (e _)⟩

end APFBuilder.RoundAndRound
