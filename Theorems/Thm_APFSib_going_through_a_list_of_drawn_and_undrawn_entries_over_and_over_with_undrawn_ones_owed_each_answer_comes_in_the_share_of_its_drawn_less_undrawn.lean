/-
name: APFSib_going_through_a_list_of_drawn_and_undrawn_entries_over_and_over_with_undrawn_ones_owed_each_answer_comes_in_the_share_of_its_drawn_less_undrawn
title: Going through a list of drawn and undrawn entries over and over, with undrawn ones owed, each answer comes in the share of its drawn less undrawn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a list of entries, each an answer with drawn or undrawn. An undrawn entry leaves a debt to its answer, a drawn one pays a debt, and with nothing owed its answer comes.
 1. comings_are_the_tally: an answer's comings are its drawn entries less its undrawn ones, but for what is owed.
 2. no_more_is_owed: if each answer's drawn entries are as many as its undrawn ones or more, no more is ever owed than at the start and one time through.
 3. any_way_of_settling, of_all_the_comings: of all the comings, in the long run, each answer has its drawn less undrawn over that of all. It is so for any way of settling that
    keeps the books, and whatever is owed at the start. net_of_any_order: the order of the list does not matter for it.
note: Of lists alone. Nothing is said here of a trial or of a chance. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_AnAccountOfEntriesDrawnAndUndrawnWhatIsOwedAndWhatComes
import Theorems.Thm_APFSib_if_finitely_many_marks_run_each_trial_and_how_often_meets_five_conditions_then_how_often_an_answer_comes_is_its_share_and_such_marks_can_be_had
import Definitions.Def_APFSib_ALoopOfCrossesWithOnePlaceDrawnAndWhatIsAskedWhenTrialsAreRunByMarks

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

section going

variable {k : ℕ}

variable (A : List (Fin k × Bool)) (hA : 0 < A.length) (d₀ : Fin k → ℕ)

theorem worth_small (o : Fin k) (e : Fin k × Bool) : |worth o e| ≤ 1 := by unfold worth; split_ifs <;> simp

theorem owed_next (t : ℕ) (o : Fin k) : owed A hA d₀ (t + 1) o =
    if (entry A hA t).1 = o then (if (entry A hA t).2 = true then owed A hA d₀ t o - 1 else owed A hA d₀ t o + 1) else owed A hA d₀ t o := by
  by_cases h : (entry A hA t).1 = o
  · rw [if_pos h, owed, h, Function.update_self]
  · rw [if_neg h, owed, Function.update_of_ne (Ne.symm h)]

theorem coming_iff (t : ℕ) (o : Fin k) : coming A hA d₀ t = some o ↔ (entry A hA t).1 = o ∧ (entry A hA t).2 = true ∧ owed A hA d₀ t o = 0 := by
  unfold coming
  constructor
  · intro h
    split_ifs at h with c
    have := Option.some.inj h
    exact ⟨this, c.1, this ▸ c.2⟩
  · rintro ⟨a, b, c⟩
    rw [if_pos ⟨b, by rw [a]; exact c⟩, a]

theorem tally_next (o : Fin k) (t : ℕ) : tally A hA o (t + 1) = tally A hA o t + worth o (entry A hA t) := by rw [tally, Finset.sum_range_succ, ← tally]

/-- **50. The comings are the tally, and what is owed.** -/
theorem comings_are_the_tally (o : Fin k) (t : ℕ) :
    (comings (coming A hA d₀) (some o) t : ℤ) = tally A hA o t + owed A hA d₀ t o - d₀ o := by
  induction t with
  | zero => simp [comings, tally, owed]
  | succ t ih =>
      rw [comings_succ, tally_next, owed_next, Nat.cast_add, ih, worth]
      simp only [coming_iff]
      by_cases a : (entry A hA t).1 = o
      · cases b : (entry A hA t).2
        · simp [a]; ring
        · by_cases z : owed A hA d₀ t o = 0
          · simp [a, z]; ring
          · have : ((owed A hA d₀ t o - 1 : ℕ) : ℤ) = owed A hA d₀ t o - 1 := by omega
            simp [a, z, this]
      · simp [a]

/-- What is owed is what was owed at the start, or less, and some fall of the tally. -/
theorem owed_is_a_fall (o : Fin k) (t : ℕ) : ∃ s ≤ t, (owed A hA d₀ t o : ℤ) ≤ d₀ o + (tally A hA o s - tally A hA o t) := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp [owed]⟩
  | succ t ih =>
      obtain ⟨s, hs, h⟩ := ih
      by_cases z : (entry A hA t).1 = o ∧ (entry A hA t).2 = true ∧ owed A hA d₀ t o = 0
      · refine ⟨t + 1, le_rfl, ?_⟩
        rw [owed_next, if_pos z.1, if_pos z.2.1, z.2.2]; simp
      · refine ⟨s, by omega, ?_⟩
        rw [tally_next, owed_next, worth]
        by_cases a : (entry A hA t).1 = o
        · cases b : (entry A hA t).2
          · simp [a]; linarith
          · have n0 : owed A hA d₀ t o ≠ 0 := fun q => z ⟨a, b, q⟩
            have : ((owed A hA d₀ t o - 1 : ℕ) : ℤ) = owed A hA d₀ t o - 1 := by omega
            simp [a, this]; linarith
        · simp [a]; linarith

/-- The tally rises by the net at every time through. -/
theorem tally_through (o : Fin k) (t : ℕ) : tally A hA o (t + A.length) = tally A hA o t + net A o := by
  have first : tally A hA o A.length = net A o := by
    rw [tally, net, Finset.sum_range]
    have same : ∀ i : Fin A.length, worth o (entry A hA i) = worth o A[i.val] := fun i => by simp only [entry, Nat.mod_eq_of_lt i.2]
    simp only [same]
    exact Fin.sum_univ_fun_getElem A (worth o)
  induction t with
  | zero => rw [zero_add, first]; simp [tally]
  | succ t ih =>
      have e : entry A hA (t + A.length) = entry A hA t := by simp only [entry, Nat.add_mod_right]
      rw [show t + 1 + A.length = t + A.length + 1 by ring, tally_next, tally_next, ih, e]; ring

theorem tally_times (o : Fin k) (q t : ℕ) : tally A hA o (t + q * A.length) = tally A hA o t + q * net A o := by
  induction q with
  | zero => simp
  | succ q ih => rw [show t + (q + 1) * A.length = t + q * A.length + A.length by ring, tally_through, ih]; push_cast; ring

theorem tally_moves (o : Fin k) (t r : ℕ) : |tally A hA o (t + r) - tally A hA o t| ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [← add_assoc, tally_next, show tally A hA o (t + r) + worth o (entry A hA (t + r)) - tally A hA o t =
        (tally A hA o (t + r) - tally A hA o t) + worth o (entry A hA (t + r)) by ring]
      push_cast
      exact (abs_add_le _ _).trans (add_le_add ih (worth_small o _))

/-- **51. No more is ever owed than was owed at the start, and one time through.** So finitely many marks hold it. -/
theorem no_more_is_owed (o : Fin k) (g : 0 ≤ net A o) (t : ℕ) : owed A hA d₀ t o ≤ d₀ o + A.length := by
  obtain ⟨s, hs, h⟩ := owed_is_a_fall A hA d₀ o t
  have e : t = s + (t - s) % A.length + (t - s) / A.length * A.length := by
    have := Nat.mod_add_div' (t - s) A.length; omega
  have a := tally_times A hA o ((t - s) / A.length) (s + (t - s) % A.length)
  rw [← e] at a
  have b := (abs_le.1 (tally_moves A hA o s ((t - s) % A.length))).1
  have c : (((t - s) % A.length : ℕ) : ℤ) ≤ A.length := by exact_mod_cast (Nat.mod_lt _ hA).le
  have d : (0 : ℤ) ≤ ((t - s) / A.length : ℕ) * net A o := mul_nonneg (by positivity) g
  have : (owed A hA d₀ t o : ℤ) ≤ d₀ o + A.length := by linarith
  exact_mod_cast this

/-- The tally in the long run: its net, for each time through. -/
theorem tally_in_the_long_run (o : Fin k) (N : ℕ) : |(tally A hA o N : ℝ) - N * ((net A o : ℝ) / A.length)| ≤ A.length + |(net A o : ℝ)| := by
  have K0 : (0 : ℝ) < A.length := by exact_mod_cast hA
  have e : N = N % A.length + N / A.length * A.length := (Nat.mod_add_div' N A.length).symm
  have a := tally_times A hA o (N / A.length) (N % A.length)
  rw [← e] at a
  have b := tally_moves A hA o 0 (N % A.length)
  rw [zero_add, show tally A hA o 0 = 0 by simp [tally], sub_zero] at b
  have r : (((N % A.length : ℕ)) : ℝ) ≤ A.length := by exact_mod_cast (Nat.mod_lt _ hA).le
  have bR : |(tally A hA o (N % A.length) : ℝ)| ≤ (N % A.length : ℕ) := by
    have := (Int.cast_le (R := ℝ)).2 b; rwa [Int.cast_abs, Int.cast_natCast] at this
  have aR : (tally A hA o N : ℝ) = (tally A hA o (N % A.length) : ℝ) + (N / A.length : ℕ) * (net A o : ℝ) := by
    rw [a]; simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have eR : (N : ℝ) * ((net A o : ℝ) / A.length) = (N % A.length : ℕ) * ((net A o : ℝ) / A.length) + (N / A.length : ℕ) * (net A o : ℝ) := by
    conv_lhs => rw [e]
    push_cast; field_simp
  have small : |((N % A.length : ℕ) : ℝ) * ((net A o : ℝ) / A.length)| ≤ |(net A o : ℝ)| := by
    rw [mul_div_assoc', abs_div, abs_mul, abs_of_pos K0, Nat.abs_cast, div_le_iff₀ K0, mul_comm]
    exact mul_le_mul_of_nonneg_left r (abs_nonneg _)
  rw [aR, eR, show ∀ x y z : ℝ, x + z - (y + z) = x - y by intros; ring]
  exact (abs_sub _ _).trans (add_le_add (bR.trans r) small)

/-- **52. Any way of settling gives the same.** Let answers come in any way at all, so long as the books are kept: the comings of an
answer are its drawn outputs less its undrawn ones, but for so many still to settle. Then of all the comings an answer has the share
that its net has of the nets. -/
theorem any_way_of_settling (x : ℕ → Option (Fin k)) (C : ℝ) (books : ∀ o N, |(comings x (some o) N : ℝ) - tally A hA o N| ≤ C)
    (G : ∑ o, net A o ≠ 0) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings x (some o) N : ℝ) / ∑ o', (comings x (some o') N : ℝ)) Filter.atTop
      (𝓝 ((net A o : ℝ) / ∑ o', (net A o' : ℝ))) := by
  have K0 : (A.length : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have G0 : ∑ o', (net A o' : ℝ) ≠ 0 := by exact_mod_cast G
  have each : ∀ o, Filter.Tendsto (fun N : ℕ => (comings x (some o) N : ℝ) / N) Filter.atTop (𝓝 ((net A o : ℝ) / A.length)) := fun o => by
    have near : ∀ N : ℕ, |(comings x (some o) N : ℝ) - N * ((net A o : ℝ) / A.length)| ≤ C + (A.length + |(net A o : ℝ)|) := fun N => by
      rw [show (comings x (some o) N : ℝ) - N * ((net A o : ℝ) / A.length) =
        ((comings x (some o) N : ℝ) - tally A hA o N) + ((tally A hA o N : ℝ) - N * ((net A o : ℝ) / A.length)) by ring]
      exact (abs_add_le _ _).trans (add_le_add (books o N) (tally_in_the_long_run A hA o N))
    have zero : Filter.Tendsto (fun N : ℕ => (comings x (some o) N : ℝ) / N - (net A o : ℝ) / A.length) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (C + (A.length + |(net A o : ℝ)|)))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have N0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [Real.norm_eq_abs, show (comings x (some o) N : ℝ) / N - (net A o : ℝ) / A.length =
        ((comings x (some o) N : ℝ) - N * ((net A o : ℝ) / A.length)) / N by field_simp, abs_div, abs_of_pos N0]
      exact div_le_div_of_nonneg_right (near N) N0.le
    simpa using zero.add_const ((net A o : ℝ) / A.length)
  have q := (each o).div (tendsto_finsetSum Finset.univ fun o' _ => each o') (by rw [← Finset.sum_div]; exact div_ne_zero G0 K0)
  rw [← Finset.sum_div, div_div_div_cancel_right₀ K0] at q
  refine q.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  show (_ / (N : ℝ)) / (∑ o', _ / (N : ℝ)) = _
  rw [← Finset.sum_div, div_div_div_cancel_right₀ N0]

/-- The debts keep the books. -/
theorem the_debts_keep_the_books (g : ∀ o, 0 ≤ net A o) (o : Fin k) (N : ℕ) :
    |(comings (coming A hA d₀) (some o) N : ℝ) - tally A hA o N| ≤ ((∑ o, d₀ o + A.length : ℕ) : ℝ) := by
  have c := congrArg (fun z : ℤ => (z : ℝ)) (comings_are_the_tally A hA d₀ o N)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at c
  have w : (owed A hA d₀ N o : ℝ) ≤ d₀ o + A.length := by exact_mod_cast no_more_is_owed A hA d₀ o (g o) N
  have m : (d₀ o : ℝ) ≤ ((∑ o, d₀ o : ℕ) : ℝ) := by exact_mod_cast Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have o0 : (0 : ℝ) ≤ owed A hA d₀ N o := by positivity
  have d0 : (0 : ℝ) ≤ d₀ o := by positivity
  have L0 : (0 : ℝ) ≤ A.length := by positivity
  rw [c, Nat.cast_add, abs_le]; constructor <;> linarith

/-- **53. So the debts give it,** whatever is owed at the start. -/
theorem of_all_the_comings (g : ∀ o, 0 ≤ net A o) (G : ∑ o, net A o ≠ 0) (o : Fin k) :
    Filter.Tendsto (fun N : ℕ => (comings (coming A hA d₀) (some o) N : ℝ) / ∑ o', (comings (coming A hA d₀) (some o') N : ℝ)) Filter.atTop
      (𝓝 ((net A o : ℝ) / ∑ o', (net A o' : ℝ))) :=
  any_way_of_settling A hA _ _ (the_debts_keep_the_books A hA d₀ g) G o

/-- The order does not matter: the net is the same. -/
theorem net_of_any_order {A B : List (Fin k × Bool)} (h : A.Perm B) (o : Fin k) : net A o = net B o := (h.map _).sum_eq

end going

end APFSib.ClosingOnTheOccupant
