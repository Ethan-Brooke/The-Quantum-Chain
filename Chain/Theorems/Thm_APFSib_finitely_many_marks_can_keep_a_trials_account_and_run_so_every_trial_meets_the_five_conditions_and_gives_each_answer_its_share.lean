/-
name: APFSib_finitely_many_marks_can_keep_a_trials_account_and_run_so_every_trial_meets_the_five_conditions_and_gives_each_answer_its_share
title: Finitely many marks can keep a trial's account, and run so every trial meets the five conditions and gives each answer its share
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, a trial's own completed runs give how often each answer comes, Closet 6d9691890, 22 December 2026, on the author's word to him of 18:14, "Yes", to building a real trial's
 marks from the occupant's own rings; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. drawnAs_comes: any rule on finitely many states can be drawn as marks, each drawn exactly when nothing it reads is drawn, two steps for one.
 2. answer_by_answer: left out the steps at which nothing comes, the answers one after another are the comings.
 3. marksOf_howOften: the marks of an account give each answer its drawn less undrawn over that of all.
 4. every_trial_by_its_own_account: with each trial run by the marks of its own list, in any order and whatever is owed at the start, how often is the trace rule, and row 4400's
    `RunByMarks` is met.
note: The marks that keep the place and the debts are drawn for it, and are not found among the occupant's rings. Being finitely many they come round, so row 4404 applies to them. The rule
 is a reading, and is not ruled. No probability rule is derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFSib_ARuleOnFinitelyManyStatesDrawnAsMarksAndTheMarksOfAnAccount
import Theorems.Thm_APFSib_by_that_rule_on_the_list_of_a_trials_own_completed_runs_each_answer_comes_in_its_share_of_whole_bills_in_any_order_and_whatever_is_owed_at_the_start
import Definitions.Def_APFSib_TheListOfATrialsOwnCompletedRunsOutputByOutput

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open scoped ComplexOrder Topology

variable {k : ℕ}

section drawn

variable {σ : Type} [Fintype σ] [DecidableEq σ] (on : σ → σ) (r : σ → Fin k) (s₀ : σ)

theorem drawnAs_drawn (q : ℕ) : ((drawnAs on r s₀).drawnAt (2 * q) = fun i => xor (decide (i.1 = on^[q] s₀)) (!i.2)) ∧
    (drawnAs on r s₀).drawnAt (2 * q + 1) = fun i => if i.2 then decide (i.1 = on^[q] s₀) else !decide (i.1 = on^[q + 1] s₀) := by
  have succ : ∀ t, (drawnAs on r s₀).drawnAt (t + 1) = (drawnAs on r s₀).next ((drawnAs on r s₀).drawnAt t) := fun t => Function.iterate_succ_apply' _ _ _
  have low : ∀ (f : σ × Bool → Bool) (q : ℕ), (∀ s, f (s, true) = decide (s = on^[q] s₀)) → ∀ i,
      (drawnAs on r s₀).next f (i, false) = !decide (i = on^[q + 1] s₀) := fun f q h i => by
    show (!((Finset.univ.filter fun s => on s = i).toList.map fun s => (s, true)).any f) = _
    congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, Function.iterate_succ_apply']
    constructor
    · rintro ⟨x, hx, fx⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      rw [h, decide_eq_true_iff] at fx
      rw [← fx]; exact ((Finset.mem_filter.1 (Finset.mem_toList.1 hs)).2).symm
    · intro e
      exact ⟨(on^[q] s₀, true), List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩), rfl⟩, by rw [h]; simp⟩
  have high : ∀ (f : σ × Bool → Bool) i, (drawnAs on r s₀).next f (i, true) = !f (i, false) := fun f i => by
    show (!([(i, false)] : List (σ × Bool)).any f) = _; simp
  have odd : ∀ q, ((drawnAs on r s₀).drawnAt (2 * q) = fun i => xor (decide (i.1 = on^[q] s₀)) (!i.2)) →
      (drawnAs on r s₀).drawnAt (2 * q + 1) = fun i => if i.2 then decide (i.1 = on^[q] s₀) else !decide (i.1 = on^[q + 1] s₀) := fun q h => by
    rw [succ, h]; funext i; obtain ⟨i, c⟩ := i
    cases c
    · exact low _ q (fun s => by simp) i
    · exact (high _ i).trans (by simp)
  induction q with
  | zero => exact ⟨rfl, odd 0 rfl⟩
  | succ q ih =>
      have z : (drawnAs on r s₀).drawnAt (2 * (q + 1)) = fun i => xor (decide (i.1 = on^[q + 1] s₀)) (!i.2) := by
        rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, succ, ih.2]; funext i; obtain ⟨i, c⟩ := i
        cases c
        · refine (low _ q (fun s => by simp) i).trans (by simp)
        · exact (high _ i).trans (by simp)
      exact ⟨z, odd _ z⟩

/-- **58. The marks say what the rule says.** Any rule on finitely many states can be drawn, and the drawing takes two steps for one. -/
theorem drawnAs_comes (t : ℕ) : (drawnAs on r s₀).comes t = r (on^[t / 2] s₀) := by
  have at_ : ∀ i, (drawnAs on r s₀).drawnAt t (i, true) = decide (i = on^[t / 2] s₀) := fun i => by
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · rw [(drawnAs_drawn on r s₀ q).1, show 2 * q / 2 = q by omega]; simp
    · rw [(drawnAs_drawn on r s₀ q).2, show (2 * q + 1) / 2 = q by omega]; simp
  have ex : ∃ q, (drawnAs on r s₀).drawnAt t (q, true) = true := ⟨on^[t / 2] s₀, by rw [at_]; simp⟩
  show (if h : ∃ q, (drawnAs on r s₀).drawnAt t (q, true) = true then r h.choose else r s₀) = _
  rw [dif_pos ex]; congr 1
  have := ex.choose_spec
  rw [at_] at this; exact of_decide_eq_true this

/-- So how often they give an answer is how often the rule does. -/
theorem drawnAs_howOften (o : Fin k) (c : ℝ)
    (h : Filter.Tendsto (fun N : ℕ => (comings (fun q => r (on^[q] s₀)) o N : ℝ) / N) Filter.atTop (𝓝 c)) : (drawnAs on r s₀).howOften o = c := by
  have two : ∀ N, comings (drawnAs on r s₀).comes o (2 * N) = 2 * comings (fun q => r (on^[q] s₀)) o N := fun N => by
    induction N with
    | zero => simp [comings]
    | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, comings_succ, comings_succ, ih, drawnAs_comes, drawnAs_comes,
          show 2 * N / 2 = N by omega, show (2 * N + 1) / 2 = N by omega, comings_succ]
        ring
  have a := ((drawnAs on r s₀).every_answer_has_a_how_often.1 o).comp (Filter.tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  refine tendsto_nhds_unique a (h.congr fun N => ?_)
  show _ = (comings (drawnAs on r s₀).comes o (2 * N) : ℝ) / ((2 * N : ℕ) : ℝ)
  rw [two]; push_cast; rw [mul_div_mul_left _ _ (two_ne_zero)]

end drawn

section answers

variable {σ : Type} (f : σ → σ) (c : σ → Option (Fin k)) (o₀ : Fin k) (s₀ : σ)

theorem past_when (m : ℕ) : (past f c)^[m] s₀ = f^[when f c s₀ m] s₀ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, past, when, add_comm (when f c s₀ m), Function.iterate_add_apply f (wait f c (f^[when f c s₀ m] s₀) + 1)]

theorem when_grows (m : ℕ) : m ≤ when f c s₀ m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [when]; omega

/-- **59. Answer by answer.** Leave out the steps at which nothing comes. The answers, one after another, are the comings. -/
theorem answer_by_answer (more : ∀ N, ∃ t, N ≤ t ∧ c (f^[t] s₀) ≠ none) (o : Fin k) (m : ℕ) :
    comings (fun q => nextAnswer f c o₀ ((past f c)^[q] s₀)) o m = comings (fun t => c (f^[t] s₀)) (some o) (when f c s₀ m) := by
  induction m with
  | zero => simp [comings, when]
  | succ m ih =>
      let s := f^[when f c s₀ m] s₀
      have ne : {t | c (f^[t] s) ≠ none}.Nonempty := by
        obtain ⟨t, ht, h⟩ := more (when f c s₀ m)
        refine ⟨t - when f c s₀ m, ?_⟩
        show c (f^[t - when f c s₀ m] (f^[when f c s₀ m] s₀)) ≠ none
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel ht]
      have hit : c (f^[wait f c s] s) ≠ none := Nat.sInf_mem ne
      have before : ∀ t < wait f c s, c (f^[t] s) = none := fun t ht => by
        by_contra h; exact Nat.notMem_of_lt_sInf ht h
      have at_ : ∀ t, c (f^[when f c s₀ m + t] s₀) = c (f^[t] s) := fun t => by rw [add_comm, Function.iterate_add_apply]
      have still : ∀ t ≤ wait f c s, comings (fun t => c (f^[t] s₀)) (some o) (when f c s₀ m + t) = comings (fun t => c (f^[t] s₀)) (some o) (when f c s₀ m) := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t it => rw [← add_assoc, comings_succ, it (by omega), at_, before t (by omega)]; simp
      have ans : (nextAnswer f c o₀ s = o) ↔ c (f^[wait f c s] s) = some o := by
        rw [nextAnswer]
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hit
        rw [ha]; simp
      rw [comings_succ, ih, past_when, when, ← add_assoc, comings_succ, still _ le_rfl, at_]
      exact congrArg (_ + ·) (if_congr ans rfl rfl)

/-- So how often an answer comes, of the answers, is what it is of all the comings. -/
theorem how_often_of_the_answers (more : ∀ N, ∃ t, N ≤ t ∧ c (f^[t] s₀) ≠ none) (o : Fin k) (v : ℝ)
    (h : Filter.Tendsto (fun N : ℕ => (comings (fun t => c (f^[t] s₀)) (some o) N : ℝ) / ∑ o', (comings (fun t => c (f^[t] s₀)) (some o') N : ℝ))
      Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun N : ℕ => (comings (fun q => nextAnswer f c o₀ ((past f c)^[q] s₀)) o N : ℝ) / N) Filter.atTop (𝓝 v) := by
  have all : ∀ (x : ℕ → Fin k) N, ∑ o, comings x o N = N := fun x N => by
    induction N with
    | zero => simp [comings]
    | succ N ih => simp only [comings_succ, Finset.sum_add_distrib, ih]; simp
  refine (h.comp (Filter.tendsto_atTop_mono (when_grows f c s₀) Filter.tendsto_id)).congr fun N => ?_
  show (comings (fun t => c (f^[t] s₀)) (some o) (when f c s₀ N) : ℝ) / ∑ o', (comings (fun t => c (f^[t] s₀)) (some o') (when f c s₀ N) : ℝ) = _
  simp only [← answer_by_answer f c o₀ s₀ more]
  rw [← Nat.cast_sum, all]

end answers

section account

variable (A : List (Fin k × Bool)) (hA : 0 < A.length) (d₀ : Fin k → ℕ)

theorem standing (g : ∀ o, 0 ≤ net A o) (t : ℕ) :
    (((settle A hA d₀)^[t] (atStart A hA d₀)).1 : ℕ) = t % A.length ∧ ∀ o, (((settle A hA d₀)^[t] (atStart A hA d₀)).2 o : ℕ) = owed A hA d₀ t o := by
  have low : ∀ t o, owed A hA d₀ t o ≤ most A d₀ := fun t o =>
    (no_more_is_owed A hA d₀ o (g o) t).trans (Nat.add_le_add_right (Finset.single_le_sum (f := d₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) _)
  induction t with
  | zero => exact ⟨(Nat.zero_mod _).symm, fun o => min_eq_left (low 0 o)⟩
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      generalize (settle A hA d₀)^[t] (atStart A hA d₀) = s at ih
      obtain ⟨i, d⟩ := s
      obtain ⟨hi, hd⟩ := ih
      have e : A[i] = entry A hA t := by simp only [entry, ← hi]; rfl
      refine ⟨by show ((i : ℕ) + 1) % A.length = _; rw [show (i : ℕ) = t % A.length from hi, Nat.mod_add_mod], fun o => ?_⟩
      have val : ∀ (x : Fin k × Bool) (p : min (if x.2 then (d x.1 : ℕ) - 1 else d x.1 + 1) (most A d₀) < most A d₀ + 1),
          ((Function.update d x.1 ⟨min (if x.2 then (d x.1 : ℕ) - 1 else d x.1 + 1) (most A d₀), p⟩ o : Fin (most A d₀ + 1)) : ℕ) =
            if x.1 = o then min (if x.2 then (d o : ℕ) - 1 else d o + 1) (most A d₀) else d o := fun x p => by
        obtain ⟨x, y⟩ := x
        by_cases a : x = o
        · cases a; rw [Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne (Ne.symm a), if_neg a]
      refine (val A[i] _).trans ?_
      have cap := low (t + 1) o
      rw [owed_next] at cap ⊢
      rw [e, show (d o : ℕ) = owed A hA d₀ t o from hd o]
      split_ifs at cap ⊢ <;> first | rfl | exact min_eq_left cap

theorem comesAt_eq (g : ∀ o, 0 ≤ net A o) (t : ℕ) : comesAt A d₀ ((settle A hA d₀)^[t] (atStart A hA d₀)) = coming A hA d₀ t := by
  obtain ⟨hi, hd⟩ := standing A hA d₀ g t
  generalize (settle A hA d₀)^[t] (atStart A hA d₀) = s at hi hd
  have e : A[s.1] = entry A hA t := by simp only [entry, ← hi]; rfl
  unfold comesAt coming
  rw [e, hd]

/-- Answers never stop coming. -/
theorem more_come (g : ∀ o, 0 ≤ net A o) (G : ∑ o, net A o ≠ 0) (N : ℕ) : ∃ t, N ≤ t ∧ coming A hA d₀ t ≠ none := by
  by_contra h
  push Not at h
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero G
  have pos : 1 ≤ net A o := by have := g o; omega
  have stop : ∀ q, comings (coming A hA d₀) (some o) (N + q) = comings (coming A hA d₀) (some o) N := fun q => by
    induction q with
    | zero => rfl
    | succ q ih => rw [← add_assoc, comings_succ, ih, h _ (Nat.le_add_right _ _)]; simp
  let q := 1 + d₀ o + comings (coming A hA d₀) (some o) N + (tally A hA o N).natAbs
  have c := comings_are_the_tally A hA d₀ o (N + q * A.length)
  rw [stop, tally_times] at c
  have qn : (q : ℤ) ≤ q * net A o := le_mul_of_one_le_right (by positivity) pos
  have ab := neg_abs_le (tally A hA o N)
  rw [← Int.natCast_natAbs] at ab
  have qe : (q : ℤ) = 1 + d₀ o + comings (coming A hA d₀) (some o) N + (tally A hA o N).natAbs := by simp only [q]; push_cast; ring
  have o0 : (0 : ℤ) ≤ owed A hA d₀ (N + q * A.length) o := by positivity
  linarith

/-- **60. They give each answer the share of its net,** whatever the order, and whatever is owed at the start. -/
theorem marksOf_howOften (g : ∀ o, 0 ≤ net A o) (G : ∑ o, net A o ≠ 0) (o : Fin k) :
    (marksOf A hA d₀).howOften o = (net A o : ℝ) / ∑ o', (net A o' : ℝ) := by
  refine drawnAs_howOften _ _ _ o _ (how_often_of_the_answers _ _ _ _ (fun N => ?_) o _ ?_)
  · obtain ⟨t, h, h'⟩ := more_come A hA d₀ g G N
    exact ⟨t, h, by rwa [comesAt_eq A hA d₀ g]⟩
  · simp only [comesAt_eq A hA d₀ g]
    exact of_all_the_comings A hA d₀ g G o

/-- An answer with no entry in the account never comes. -/
theorem no_entry_no_answer (o : Fin k) (h : ∀ e ∈ A, e.1 ≠ o) (t : ℕ) : (marksOf A hA d₀).comes t ≠ o := by
  rw [marksOf, drawnAs_comes, nextAnswer]
  generalize (settle A hA d₀)^[_] _ = s
  unfold comesAt
  split_ifs
  · exact h _ (List.getElem_mem _)
  · exact h _ (List.getElem_mem _)

end account

variable (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o)

include heps hT in
/-- **61. Every trial, by its own account.** Let each trial be run by the marks of its own account, in any order, whatever is owed at the
start. Then each answer comes as often as its share, and all six lines hold. None of them is asked. -/
theorem every_trial_by_its_own_account (A : ∀ k g : ℕ, Prep g → Full eps (T g) k → List (Fin k × Bool))
    (order : ∀ k g P M, (A k g P M).Perm (accountOf (T g) M.S P.1)) (d₀ : ∀ k g : ℕ, Prep g → Full eps (T g) k → Fin k → ℕ) :
    ∃ hA : ∀ k g P M, 0 < (A k g P M).length,
      (∀ k g P M o, (marksOf (A k g P M) (hA k g P M) (d₀ k g P M)).howOften o = (rho (alone P).1 * backOf 1 M.L [M.S o]).trace.re) ∧
      RunByMarks eps heps T hT fun k g P M => marksOf (A k g P M) (hA k g P M) (d₀ k g P M) := by
  have hA : ∀ k g P M, 0 < (A k g P M).length := fun k g P M => (out_of_its_own_runs eps heps T hT P M _ (order k g P M) (d₀ k g P M)).choose
  have e : ∀ k g P (M : Full eps (T g) k) o, (marksOf (A k g P M) (hA k g P M) (d₀ k g P M)).howOften o = M.of eps (T g) P o := fun k g P M o => by
    obtain ⟨G, sh⟩ := nets_and_share eps heps T hT P M
    have same := fun o => net_of_any_order (order k g P M) o
    rw [marksOf_howOften _ _ _ (fun o => by rw [same]; exact net_nonneg eps heps T hT P M o) (by simp only [same]; exact G)]
    simp only [same]; exact sh o
  have w := the_shares_are_chances_of_records eps heps T hT
  refine ⟨hA, fun k g P M o => (e k g P M o).trans (the_share_is_a_trace eps heps (T g) (hT g) 1 M.L le_rfl M.hL _ (alone P)).1,
    fun k g P P' M M' h o => ?_, fun k j g P M R o => ?_, fun k g m P Q M o => ?_, fun k g P M s o => ?_, fun k g P M o h t => ?_⟩
  · rw [e, e]; exact congrFun (w.whole k g P P' M M' h) o
  · simp only [e]; exact w.stays k j g P M R o
  · rw [e, e]; exact congrFun (w.beside k g m P Q M) o
  · rw [e, e]; exact w.names k g P M s o
  · refine no_entry_no_answer _ _ _ o (fun x hx => ?_) t
    rintro rfl
    have hx := (order k g P M).mem_iff.1 hx
    obtain ⟨o', -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨z, hz, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨r, -, hx⟩ := List.mem_flatMap.1 hx
    have : x.1 = o' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    rw [this] at h
    rw [endsOf, h] at hz; simp at hz

end APFSib.ClosingOnTheOccupant
