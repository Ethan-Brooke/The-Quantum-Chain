/-
name: APFSib_The_results_on_held_rings_need_no_two_rings_swapped_alone_but_only_that_no_ring_is_stuck_and_at_two_rings_that_asks_for_the_swap_itself
title: The results on held rings need no two rings swapped alone but only that no ring is stuck and at two rings that asks for the swap itself
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 G is any group of ring moves. A run is allowed when each of its exchanges is in G, and each ring may be knocked by itself. NoneStuck G says that any ring can be taken to the place of any other by a move of G.
 Proved here: evens_leave_none_stuck, evens_have_no_lone_swap, at_two_rings_both_are_stuck, knocks_num, round_num, round_ok, ok_app, run_form, runNum_app, runNum_flat, pick_num, pick_ok, twice_a_run, twice_a_family, every_event_has_an_allowed_twin, the_twin_returns_the_same, every_question_has_an_allowed_twin, every_measurement_has_an_allowed_twin, every_change_has_an_allowed_twin, complex_sound_with_fewer_moves, near_eq, the_far_end_with_fewer_moves, every_channel_is_approached_with_fewer_moves, run_form_ok, fam_in_span, all_the_matrices_exactly_when_none_is_stuck, allowed_moves_generate_every_complex_map, effects_of_allowed_runs_span, every_loop_has_an_allowed_twin, common_turns_need_no_exchange, readings_that_agree_on_allowed_runs_agree, strong_equivalence_needs_no_exchange, the_null_sums_of_allowed_runs, allowed_questions_tell_all, at_two_rings_allowed_questions_do_not_tell, whole_number_matrices, twice_any_whole_number_matrix, twice_any_whole_number_matrix_in_numbers, the_four_units, round_in_numbers, the_differences_of_allowed_runs_that_read_alike, what_allowed_runs_prepare_spans, own_knocks, allowed_holds_are_an_allowed_run, left_is_even, right_is_even, a_runs_holds_are_its_moves, one_allowed_run_does_all_the_members, first_is_even, second_is_even, first_run_is_even, second_run_is_even, the_two_members_allowed_runs_generate, a_question_of_both_is_allowed, an_allowed_step_that_respects_merging_is_an_allowed_run, with_two_rings_to_spare, one_step_on_leaves_none_stuck, one_step_on_moves_every_ring.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck

set_option autoImplicit false

namespace APFSib.FewerMoves

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open scoped ComplexOrder

variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))

theorem evens_leave_none_stuck (hn : n ≠ 2) : NoneStuck (evens n) := by
  intro i j
  by_cases h : i = j
  · exact ⟨1, (evens n).one_mem, h⟩
  have two : 2 ≤ n := by have := i.isLt; have := j.isLt; have : i.val ≠ j.val := fun e => h (Fin.ext e); omega
  obtain ⟨k, hi, hj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have lt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_pair h, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk⟩
  refine ⟨Equiv.swap i j * Equiv.swap j k, ?_, ?_⟩
  · show Equiv.Perm.sign _ = 1
    rw [map_mul, Equiv.Perm.sign_swap h, Equiv.Perm.sign_swap (Ne.symm hj)]; rfl
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h (Ne.symm hi), Equiv.swap_apply_left]

/-- none of them swaps two rings and leaves the rest -/
theorem evens_have_no_lone_swap (i j : Fin n) (h : i ≠ j) : Equiv.swap i j ∉ evens n := fun e => by
  have : Equiv.Perm.sign (Equiv.swap i j) = 1 := e
  rw [Equiv.Perm.sign_swap h] at this
  exact absurd this (by decide)

/-- with two rings and no lone swap both rings are stuck -/
theorem at_two_rings_both_are_stuck : ¬ NoneStuck (evens 2) := fun h => by
  obtain ⟨σ, hs, h0⟩ := h 0 1
  have h1 : σ 1 = 0 := by
    have : σ 1 ≠ 1 := fun e => absurd (σ.injective (h0.trans e.symm)) (by decide)
    omega
  have : σ = Equiv.swap 0 1 := by ext x; fin_cases x <;> simp [h0, h1]
  exact evens_have_no_lone_swap 0 1 (by decide) (this ▸ hs)

theorem knocks_num (l : List (Fin n)) : ract (l.map RMove.knock) = diagonal fun i => Complex.I ^ l.count i := by
  induction l with
  | nil => simp [ract]
  | cons k l ih =>
    rw [List.map_cons, ract, ih, rmat, APFOccupant.RingWords.D, diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : i = k
    · subst h; simp [pow_succ, mul_comm]
    · simp [h, List.count_cons_of_ne (Ne.symm h)]

theorem round_num (k : ℕ) : ract (round n k) = Complex.I ^ k • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  induction k with
  | zero => simp [round, ract]
  | succ k ih =>
    rw [round, List.replicate_succ, List.flatten_cons, ract_app]
    show _ * ract (round n k) = _
    rw [ih, knocks_num]
    have : (fun i : Fin n => Complex.I ^ (List.finRange n).count i) = fun _ => Complex.I := by
      funext i; rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i), pow_one]
    rw [this, Matrix.mul_smul, Matrix.mul_one, pow_succ, ← smul_one_eq_diagonal, smul_smul]

theorem round_ok (k : ℕ) : OkRun G (round n k) := fun σ h => by
  obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 h
  rw [List.eq_of_mem_replicate hl] at hm
  simp at hm

theorem ok_app {w w' : List (RMove n)} (h : OkRun G w) (h' : OkRun G w') : OkRun G (w ++ w') := fun σ m =>
  (List.mem_append.1 m).elim (h σ) (h' σ)

/-- a run's matrix: one entry to a row, a quarter turn some times over -/
theorem run_form (w : List (RMove n)) : ∃ (σ : Equiv.Perm (Fin n)) (m : Fin n → ℕ), ract w = diagonal (fun a => Complex.I ^ m a) * P σ := by
  induction w with
  | nil => exact ⟨1, 0, by ext a b; simp [ract, P, Matrix.one_apply, eq_comm]⟩
  | cons k w ih =>
    obtain ⟨σ, m, e⟩ := ih
    cases k with
    | knock k =>
      refine ⟨σ, fun a => (if a = k then 1 else 0) + m a, ?_⟩
      rw [ract, e, rmat, APFOccupant.RingWords.D, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2; funext a
      by_cases h : a = k
      · subst h; simp [pow_add]
      · simp [h]
    | exch τ =>
      refine ⟨σ * τ, fun a => m (τ a), ?_⟩
      rw [ract, e, rmat]
      ext a c
      rw [Matrix.mul_apply, Finset.sum_eq_single (τ a) (fun j _ hj => by simp [P, hj]) (by simp)]
      by_cases h : c = σ (τ a) <;> simp [P, Matrix.diagonal_mul, h]

theorem runNum_app (S S' : List (List (RMove n))) : runNum (S ++ S') = runNum S + runNum S' := by simp [runNum]

theorem runNum_flat {α : Type*} (l : List α) (f : α → List (List (RMove n))) : runNum (l.flatMap f) = (l.map fun a => runNum (f a)).sum := by
  induction l with
  | nil => simp [runNum]
  | cons a l ih => rw [List.flatMap_cons, runNum_app, ih, List.map_cons, List.sum_cons]

theorem pick_num (a : Fin n) (τ : Equiv.Perm (Fin n)) (m : ℕ) :
    runNum (pick a τ m) = (2 : ℂ) • Matrix.single a (τ a) (Complex.I ^ m) := by
  have sq : (APFOccupant.RingWords.D a * APFOccupant.RingWords.D a : Matrix (Fin n) (Fin n) ℂ) = diagonal fun x => if x = a then -1 else 1 := by
    rw [APFOccupant.RingWords.D, diagonal_mul_diagonal]; congr 1; funext x
    by_cases h : x = a
    · subst h; simp
    · simp [h]
  simp only [pick, runNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ract_app, round_num, ract, rmat, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul]
  rw [← Matrix.mul_assoc, sq]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, P, Matrix.of_apply, Matrix.diagonal_mul, Matrix.single_apply, smul_eq_mul, pow_add, Complex.I_sq]
  by_cases h : x = a
  · subst h
    by_cases h' : y = τ x <;> simp [h', eq_comm]; ring
  · by_cases h' : y = τ x <;> simp [h, Ne.symm h, h']

theorem pick_ok (a : Fin n) {τ : Equiv.Perm (Fin n)} (h : τ ∈ G) (m : ℕ) : OkFam G (pick a τ m) := by
  intro w hw
  simp only [pick, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ok_app G (round_ok G _) fun σ hs => by simp at hs; exact hs ▸ h
  · exact ok_app G (round_ok G _) fun σ hs => by simp at hs; exact hs ▸ h

variable {G}

/-- **Twice any run is a merge of allowed runs,** `2 n` of them, once no ring is stuck. -/
theorem twice_a_run (ns : NoneStuck G) (w : List (RMove n)) : ∃ S, OkFam G S ∧ runNum S = (2 : ℂ) • ract w ∧ S.length = 2 * n := by
  obtain ⟨σ, m, e⟩ := run_form w
  choose τ hτ ht using fun a => ns a (σ a)
  refine ⟨(List.finRange n).flatMap fun a => pick a (τ a) (m a), fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hs
    exact pick_ok G a (hτ a) _ s h
  · rw [runNum_flat, e]
    simp only [pick_num, ht]
    rw [← List.ofFn_eq_map, List.sum_ofFn, ← Finset.smul_sum]
    congr 1
    ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp [Matrix.single_apply, P, Matrix.diagonal_mul, eq_comm]
  · rw [List.length_flatMap]; simp [pick, mul_comm]

/-- so is twice any merged family -/
theorem twice_a_family (ns : NoneStuck G) (S : List (List (RMove n))) : ∃ S', OkFam G S' ∧ runNum S' = (2 : ℂ) • runNum S := by
  choose f hf hn _ using twice_a_run ns
  refine ⟨S.flatMap f, fun w hw => ?_, ?_⟩
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hw; exact hf a w h
  · rw [runNum_flat]; simp only [hn]
    induction S with
    | nil => simp [runNum]
    | cons a S ih => rw [List.map_cons, List.sum_cons, ih, ← smul_add]; simp [runNum]

/-- **The twin.** Every event has an allowed event with the same map and the same effect, against twice as many runs that do nothing. -/
theorem every_event_has_an_allowed_twin (ns : NoneStuck G) (E : Event n) :
    ∃ E' : Event n, OkEv G E' ∧ ∀ N L : ℕ, actOf N (2 * L) E' = actOf N L E ∧ backOf N (2 * L) E' = backOf N L E := by
  choose f hf hn using twice_a_family ns
  refine ⟨E.map f, fun S hS => ?_, fun N L => ⟨?_, ?_⟩⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hS; exact hf a
  · have c : ∀ S, conjBy (runNum (f S)) = (4 : ℂ) • conjBy (runNum S) := fun S => by
      rw [hn]; ext Z : 1
      simp [conjBy, Matrix.conjTranspose_smul, smul_smul]; norm_num
    rw [actOf, actOf, List.map_map]
    have : (E.map ((fun S => conjBy (runNum S)) ∘ f)).sum = (4 : ℂ) • (E.map fun S => conjBy (runNum S)).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S _ => c S
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp; ring
  · have c : ∀ S, (runNum (f S))ᴴ * runNum (f S) = (4 : ℂ) • ((runNum S)ᴴ * runNum S) := fun S => by
      rw [hn]; simp [Matrix.conjTranspose_smul, smul_smul]; norm_num
    rw [backOf, backOf, List.map_map]
    have : (E.map ((fun S => (runNum S)ᴴ * runNum S) ∘ f)).sum = (4 : ℂ) • (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S _ => c S
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp; ring

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem the_twin_returns_the_same {E E' : Event n} (h : ∀ N L : ℕ, actOf N (2 * L) E' = actOf N L E ∧ backOf N (2 * L) E' = backOf N L E)
    (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (F : Kept n) : share eps T N (2 * L) E' F.1 = share eps T N L E F.1 := by
  rw [(the_share_is_a_trace eps heps T hT N (2 * L) hN (by omega) E' F).1, (the_share_is_a_trace eps heps T hT N L hN hL E F).1, (h N L).2]

include heps hT in
/-- **Every question has an allowed twin:** the same share of whole bills on every state. -/
theorem every_question_has_an_allowed_twin (ns : NoneStuck G) (q : Question eps T) :
    ∃ q' : Question eps T, OkEv G q'.E ∧ q'.N = q.N ∧ q'.L = 2 * q.L ∧ (∀ F : Kept n, share eps T q'.N q'.L q'.E F.1 = share eps T q.N q.L q.E F.1) ∧
      backOf q'.N q'.L q'.E = backOf q.N q.L q.E ∧ actOf q'.N q'.L q'.E = actOf q.N q.L q.E := by
  obtain ⟨E', ok, h⟩ := every_event_has_an_allowed_twin ns q.E
  have s := the_twin_returns_the_same eps heps T hT h q.N q.L q.hN q.hL
  exact ⟨⟨q.N, 2 * q.L, E', q.hN, by have := q.hL; omega, fun F => (s F).trans_le (q.most F)⟩, ok, rfl, rfl, s, (h _ _).2, (h _ _).1⟩

include heps hT in
/-- So has every measurement, answer by answer. -/
theorem every_measurement_has_an_allowed_twin (ns : NoneStuck G) (M : Asked eps T) :
    ∃ (M' : Asked eps T) (c : M'.k = M.k), (∀ o, OkEv G (M'.E o)) ∧ M'.N = M.N ∧ M'.L = 2 * M.L ∧
      ∀ o, backOf M'.N M'.L (M'.E o) = backOf M.N M.L (M.E (Fin.cast c o)) := by
  choose f ok h using fun o => every_event_has_an_allowed_twin ns (M.E o)
  exact ⟨⟨M.k, M.N, 2 * M.L, f, M.hN, by have := M.hL; omega, fun F =>
    (Finset.sum_congr rfl fun o _ => the_twin_returns_the_same eps heps T hT (h o) M.N M.L M.hN M.hL F).trans (M.all F)⟩, rfl, ok, rfl, rfl, fun o => (h o _ _).2⟩

include heps hT in
/-- And every change: the same change of every state. -/
theorem every_change_has_an_allowed_twin (ns : NoneStuck G) (p : Change eps T) :
    ∃ p' : Change eps T, OkEv G p'.E ∧ (∀ F : Kept n, rho (endsKept p'.E F.1) = rho (endsKept p.E F.1)) ∧ actOf p'.N p'.L p'.E = actOf p.N p.L p.E := by
  obtain ⟨E', ok, h⟩ := every_event_has_an_allowed_twin ns p.E
  have s := the_twin_returns_the_same eps heps T hT h p.N p.L p.hN p.hL
  have hL' : 1 ≤ 2 * p.L := by have := p.hL; omega
  let p' : Change eps T := ⟨p.N, 2 * p.L, E', p.hN, hL', fun F => (s F).trans (p.all F)⟩
  refine ⟨p', ok, fun F => ?_, (h _ _).1⟩
  have a := (a_change_carries_states_on p'.N p'.L p'.hN p'.hL p'.E ((the_bills_say eps heps T hT p'.N p'.L p'.hN p'.hL p'.E).2.1 p'.all) F).2
  have b := (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all) F).2
  rw [a, b]; exact congrFun (congrArg _ (h _ _).1) _

/-- the complex sound form, for any `G` at all -/
theorem complex_sound_with_fewer_moves : APFTarget.ComplexSoundTarget (fragmentG G eps heps T hT) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨soundG G eps heps T hT, AlgHom.id ℝ _, fun _ _ h => h, fun _ => ⟨_, rfl⟩, fun a => ⟨Complex.I • a, rfl⟩⟩⟩

theorem near_eq {k : ℕ} {ε : ℝ} {A A' B : Matrix (Fin k) (Fin k) ℂ} (h : A' = A) (H : APFTarget.Near ε A B) : APFTarget.Near ε A' B := h ▸ H

/-- **The far end as ruled,** with allowed runs only, once no ring is stuck. -/
theorem the_far_end_with_fewer_moves (ns : NoneStuck G) : APFTarget.StrongTargetAsRuled (fragmentG G eps heps T hT) (changesG G eps heps T hT) := by
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : (fragmentG G eps heps T hT).Ms) (σ : Fin M.1.k ≃ Fin k), ∀ o, APFTarget.Near ε (backOf M.1.N M.1.L (M.1.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := every_measurement_is_approached eps heps T hT k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    obtain ⟨M', c, ok, _, _, b⟩ := every_measurement_has_an_allowed_twin eps heps T hT ns ⟨k, N, L, E, hN, hL, all⟩
    exact ⟨⟨M', ok⟩, finCongr c, fun o => near_eq (b o) (near_of (h (Fin.cast c o)))⟩
  refine ⟨soundG G eps heps T hT, fun p => every_change_is_a_channel eps heps T hT p.1, ⟨?_, ?_, meas⟩, ?_⟩
  · intro A hA ε hε
    change Matrix (Fin n) (Fin n) ℂ at A
    obtain ⟨M, σ, h⟩ := meas 2 ![A, 1 - A] (fun i => by
      fin_cases i
      · exact hA
      · refine ⟨hA.2, ?_⟩
        have : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - A) = A := by abel
        exact this.symm ▸ hA.1) (by simp) ε hε
    refine ⟨(fragmentG G eps heps T hT).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rw [σ.apply_symm_apply] at this
    exact this
  · intro ρ hρ ε hε
    obtain ⟨F, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    exact ⟨F, near_of h⟩
  · intro Q hQ ε hε
    change Matrix (Fin n) (Fin n) ℂ at Q
    obtain ⟨p, hp⟩ := every_channel_is_approached (r := 1) eps heps T hT (fun _ => Q)
      (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    obtain ⟨p', ok, st, _⟩ := every_change_has_an_allowed_twin eps heps T hT ns p
    refine ⟨⟨p', ok⟩, fun F => near_eq (st F) (near_of fun a b => ?_)⟩
    have := hp F a b
    rw [Fin.sum_univ_one] at this
    exact this

include heps hT in
/-- and every channel is approached by allowed changes -/
theorem every_channel_is_approached_with_fewer_moves (ns : NoneStuck G) {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ p : Change eps T, OkEv G p.E ∧ ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε := by
  obtain ⟨p, hp⟩ := every_channel_is_approached eps heps T hT K hK ε hε
  obtain ⟨p', ok, st, _⟩ := every_change_has_an_allowed_twin eps heps T hT ns p
  exact ⟨p', ok, fun F a b => by rw [st F]; exact hp F a b⟩

theorem run_form_ok (w : List (RMove n)) (h : OkRun G w) : ∃ σ ∈ G, ∃ m : Fin n → ℕ, ract w = diagonal (fun a => Complex.I ^ m a) * P σ := by
  induction w with
  | nil => exact ⟨1, G.one_mem, 0, by ext a b; simp [ract, P, Matrix.one_apply, eq_comm]⟩
  | cons k w ih =>
    obtain ⟨σ, hσ, m, e⟩ := ih fun τ ht => h τ (List.mem_cons_of_mem _ ht)
    cases k with
    | knock k =>
      refine ⟨σ, hσ, fun a => (if a = k then 1 else 0) + m a, ?_⟩
      rw [ract, e, rmat, APFOccupant.RingWords.D, ← Matrix.mul_assoc, diagonal_mul_diagonal]
      congr 2; funext a
      by_cases h : a = k
      · subst h; simp [pow_add]
      · simp [h]
    | exch τ =>
      refine ⟨σ * τ, G.mul_mem hσ (h τ (by simp)), fun a => m (τ a), ?_⟩
      rw [ract, e, rmat]
      ext a c
      rw [Matrix.mul_apply, Finset.sum_eq_single (τ a) (fun j _ hj => by simp [P, hj]) (by simp)]
      by_cases h : c = σ (τ a) <;> simp [P, Matrix.diagonal_mul, h]

theorem fam_in_span {S : List (List (RMove n))} (h : OkFam G S) : runNum S ∈ Submodule.span ℝ (ract '' {w | OkRun G w}) := by
  induction S with
  | nil => simp [runNum]
  | cons w S ih =>
    have : runNum (w :: S) = ract w + runNum S := by simp [runNum]
    rw [this]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨w, h w (by simp), rfl⟩) (ih fun w' h' => h w' (by simp [h']))

/-- **Exactly when.** Allowed runs give every complex matrix if and only if no ring is stuck. -/
theorem all_the_matrices_exactly_when_none_is_stuck : Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}) = ⊤ ↔ NoneStuck G := by
  constructor
  · intro top i j
    by_contra no
    push Not at no
    have zero : ∀ M ∈ Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}), M i j = 0 := fun M hM => by
      induction hM using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨σ, hσ, m, e⟩ := run_form_ok w hw
        rw [e]; simp [Matrix.diagonal_mul, P, Ne.symm (no σ hσ)]
      | zero => rfl
      | add x y _ _ hx hy => rw [Matrix.add_apply, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.smul_apply, hx, smul_zero]
    have := zero (Matrix.single i j 1) (top ▸ Submodule.mem_top)
    simp at this
  · intro ns
    refine Submodule.eq_top_iff'.2 fun M => ?_
    have one : ∀ (a b : Fin n) (k : ℕ), Matrix.single a b (Complex.I ^ k) ∈ Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}) := fun a b k => by
      obtain ⟨τ, ht, e⟩ := ns a b
      have := Submodule.smul_mem _ (1 / 2 : ℝ) (fam_in_span (pick_ok G a ht k))
      rw [pick_num, e] at this
      convert this using 1
      ext x y; simp [Matrix.single_apply]
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    have : Matrix.single a b (M a b) = (M a b).re • Matrix.single a b (Complex.I ^ 0) + (M a b).im • Matrix.single a b (Complex.I ^ 1) := by
      ext x y
      by_cases h : a = x ∧ b = y
      · obtain ⟨rfl, rfl⟩ := h
        simp [Complex.re_add_im]
      · simp [h]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one a b 0)) (Submodule.smul_mem _ _ (one a b 1))

/-- the moves themselves generate every complex map, as a real algebra: result 8 with allowed moves -/
theorem allowed_moves_generate_every_complex_map (ns : NoneStuck G) :
    Algebra.adjoin ℝ (rmat '' {m : RMove n | ∀ σ, m = .exch σ → σ ∈ G}) = ⊤ := by
  have sub : ract '' {w : List (RMove n) | OkRun G w} ⊆ (Algebra.adjoin ℝ (rmat '' {m : RMove n | ∀ σ, m = .exch σ → σ ∈ G}) : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    induction w with
    | nil => exact Subalgebra.one_mem _
    | cons k w ih => exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨k, fun σ e => hw σ (by simp [e]), rfl⟩) (ih fun σ h => hw σ (List.mem_cons_of_mem _ h))
  refine Algebra.eq_top_iff.2 fun M => ?_
  have := (all_the_matrices_exactly_when_none_is_stuck (G := G)).2 ns
  have le : Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}) ≤ Subalgebra.toSubmodule (Algebra.adjoin ℝ (rmat '' {m : RMove n | ∀ σ, m = .exch σ → σ ∈ G})) :=
    Submodule.span_le.2 sub
  exact le (this ▸ Submodule.mem_top)

/-- every self-adjoint matrix is made of the effects of single allowed runs: K2's clause -/
theorem effects_of_allowed_runs_span (ns : NoneStuck G) (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = A) :
    A ∈ Submodule.span ℝ ((fun w : List (RMove n) => effectAt 1 [w]) '' {w | OkRun G w}) := by
  set Uo := Submodule.span ℝ ((fun w : List (RMove n) => effectAt 1 [w]) '' {w | OkRun G w})
  have eff : ∀ w : List (RMove n), effectAt 1 [w] = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 / 4 : ℝ) • (ract w + (ract w)ᴴ) := fun w => by
    simp [effectAt, runNum]
  have o1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Uo := by
    have : effectAt 1 [([] : List (RMove n))] = 1 := by
      rw [eff]; simp only [ract, conjTranspose_one, ← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul, ← add_smul]; norm_num
    exact this ▸ Submodule.subset_span ⟨[], fun σ h => by simp at h, rfl⟩
  have re : ∀ M ∈ Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}), M + Mᴴ ∈ Uo := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have a : effectAt 1 [w] ∈ Uo := Submodule.subset_span ⟨w, hw, rfl⟩
      have := Submodule.smul_mem Uo (4 : ℝ) (Submodule.sub_mem Uo a (Submodule.smul_mem Uo (1 / 2 : ℝ) o1))
      rw [eff, add_sub_cancel_left, smul_smul] at this
      norm_num at this; exact this
    | zero => simp
    | add x y _ _ hx hy =>
      have : x + y + (x + y)ᴴ = (x + xᴴ) + (y + yᴴ) := by rw [conjTranspose_add]; abel
      rw [this]; exact Uo.add_mem hx hy
    | smul c x _ hx =>
      have : c • x + (c • x)ᴴ = c • (x + xᴴ) := by rw [conjTranspose_smul, smul_add]; simp
      rw [this]; exact Uo.smul_mem c hx
  have top := (all_the_matrices_exactly_when_none_is_stuck (G := G)).2 ns
  have := Uo.smul_mem (1 / 2 : ℝ) (re A (top ▸ Submodule.mem_top))
  rw [hA, ← two_smul ℝ A, smul_smul] at this
  norm_num at this; exact this

/-- **Every loop has an allowed loop that turns alike,** so the turns that loops make are the same turns. -/
theorem every_loop_has_an_allowed_twin (ns : NoneStuck G) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    ∃ S', OkFam G S' ∧ LoopNum (2 * L) S' ∧ turnOf (2 * L) S' = turnOf L S := by
  obtain ⟨S', ok, e⟩ := twice_a_family ns S
  refine ⟨S', ok, ⟨by have := h.1; omega, ?_⟩, ?_⟩
  · rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h.2, smul_smul]
    ext a b; simp; ring
  · rw [turnOf, turnOf, e]
    ext a b; simp; ring

/-- a run that does nothing but knock every ring alike may be swapped for knocks alone: K3's bound on how many runs a turn takes stands -/
theorem common_turns_need_no_exchange (S : List (List (RMove n))) (h : ∀ w ∈ S, ∃ k : ℕ, ract w = Complex.I ^ k • 1) :
    ∃ S', OkFam G S' ∧ S'.length = S.length ∧ runNum S' = runNum S ∧ ∀ w ∈ S', ∃ k : ℕ, ract w = Complex.I ^ k • 1 := by
  induction S with
  | nil => exact ⟨[], fun _ h => by simp at h, rfl, rfl, fun _ h => by simp at h⟩
  | cons w S ih =>
    obtain ⟨S', ok, l, e, q⟩ := ih fun w' h' => h w' (by simp [h'])
    obtain ⟨k, hk⟩ := h w (by simp)
    refine ⟨round n k :: S', fun w' h' => ?_, by simp [l], ?_, fun w' h' => ?_⟩
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact round_ok G k
      · exact ok w' h'
    · have a : ∀ (w : List (RMove n)) S, runNum (w :: S) = ract w + runNum S := fun w S => by simp [runNum]
      rw [a, a, e, round_num, hk]
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact ⟨k, round_num k⟩
      · exact q w' h'

/-- two readings of what a run does, each adding up over merged runs, are one reading once they agree on the allowed runs -/
theorem readings_that_agree_on_allowed_runs_agree (ns : NoneStuck G) {W : Type*} [AddCommGroup W] [Module ℝ W] (f g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] W)
    (h : ∀ w : List (RMove n), OkRun G w → f (ract w) = g (ract w)) : f = g :=
  LinearMap.ext_on ((all_the_matrices_exactly_when_none_is_stuck (G := G)).2 ns) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

include heps hT in
/-- strong equivalence asked in allowed contexts only is strong equivalence -/
theorem strong_equivalence_needs_no_exchange (S S' : List (List (RMove n))) :
    (∀ V Un, OkFam G V → OkFam G Un → ∀ E P : List (Outs n), runScore eps T E (through V S Un) P = runScore eps T E (through V S' Un) P) ↔ StrongEq eps T S S' := by
  refine ⟨fun h => ((strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').1).2 fun e p => ?_, fun h V Un _ _ => h V Un⟩
  have ok : OkFam G ([[]] : List (List (RMove n))) := fun w hw => by simp at hw; subst hw; exact fun σ h => by simp at h
  have := h [[]] [[]] ok ok [e] [p]
  simpa [through] using this

include heps hT in
/-- **K2's merged classes, with allowed runs only.** A formal sum of allowed runs is nought as a matrix exactly when it is made of differences of strongly
equivalent families of allowed runs. -/
theorem the_null_sums_of_allowed_runs (ns : NoneStuck G) (X : Formal n) (hX : X ∈ Submodule.span ℝ (run '' {w : List (RMove n) | OkRun G w})) :
    mat n X = 0 ↔ X ∈ Submodule.span ℝ {Y | ∃ S S' : List (List (RMove n)), OkFam G S ∧ OkFam G S' ∧ StrongEq eps T S S' ∧ Y = fam S - fam S'} := by
  set N := Submodule.span ℝ {Y | ∃ S S' : List (List (RMove n)), OkFam G S ∧ OkFam G S' ∧ StrongEq eps T S S' ∧ Y = fam S - fam S'} with hN
  have eqv : ∀ S S' : List (List (RMove n)), StrongEq eps T S S' ↔ runNum S = runNum S' := fun S S' => (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2
  constructor
  · intro h0
    choose f hf hn _ using twice_a_run ns
    have num : ∀ S : List (List (RMove n)), runNum (S.flatMap f) = (2 : ℂ) • runNum S := fun S => by
      rw [runNum_flat]; simp only [hn]
      induction S with
      | nil => simp [runNum]
      | cons a S ih => rw [List.map_cons, List.sum_cons, ih, ← smul_add]; simp [runNum]
    have okf : ∀ S : List (List (RMove n)), OkFam G (S.flatMap f) := fun S w hw => by
      obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hw; exact hf a w h
    -- every formal sum, carried to allowed runs
    let R : Formal n →ₗ[ℝ] Formal n := (Finsupp.linearCombination ℝ fun w : FreeMonoid (RMove n) => (1 / 2 : ℝ) • fam (f w.toList)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
    have Rrun : ∀ w, R (run w) = (1 / 2 : ℝ) • fam (f w) := fun w => by simp [R, run]
    have famapp : ∀ S S' : List (List (RMove n)), fam (S ++ S') = fam S + fam S' := fun S S' => by simp [fam]
    have Rfam : ∀ S, R (fam S) = (1 / 2 : ℝ) • fam (S.flatMap f) := fun S => by
      induction S with
      | nil => simp [fam]
      | cons w S ih => rw [show fam (w :: S) = run w + fam S from rfl, map_add, Rrun, ih, List.flatMap_cons, famapp, smul_add]
    have c1 : X - R X ∈ N := by
      have le : Submodule.span ℝ (run '' {w : List (RMove n) | OkRun G w}) ≤ N.comap (LinearMap.id - R) := Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        show run w - R (run w) ∈ N
        have : run w - R (run w) = (1 / 2 : ℝ) • (fam [w, w] - fam (f w)) := by
          rw [Rrun, show fam [w, w] = run w + run w by simp [fam], ← two_smul ℝ (run w), smul_sub, smul_smul]; norm_num
        rw [this]
        refine N.smul_mem _ (Submodule.subset_span ⟨[w, w], f w, fun v hv => by simp at hv; exact hv ▸ hw, hf w, (eqv _ _).2 ?_, rfl⟩)
        rw [hn, two_smul]; simp [runNum])
      exact le hX
    have c2 : R X ∈ N := by
      have := ((the_closed_readout_quotient eps heps T hT).2.1 X).1 h0
      have le : nullCont eps T ≤ N.comap R := Submodule.span_le.2 (by
        rintro _ ⟨S, S', e, rfl⟩
        show R (fam S - fam S') ∈ N
        rw [map_sub, Rfam, Rfam, ← smul_sub]
        exact N.smul_mem _ (Submodule.subset_span ⟨_, _, okf S, okf S', (eqv _ _).2 (by rw [num, num, (eqv _ _).1 e]), rfl⟩))
      exact le this
    have := N.add_mem c1 c2
    rwa [sub_add_cancel] at this
  · intro h
    have le : N ≤ LinearMap.ker (mat n).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨S, S', _, _, e, rfl⟩
      show mat n (fam S - fam S') = 0
      rw [map_sub, mat_fam, mat_fam, (eqv S S').1 e, sub_self])
    exact le h

include heps hT in
/-- **What two families are paid tells them apart by allowed questions alone.** If each single allowed run, asked against one run that does nothing, is paid alike
on both, then so is every question there is, after any runs at all. -/
theorem allowed_questions_tell_all (ns : NoneStuck G) (P P' : List (Outs n))
    (h : ∀ w : List (RMove n), OkRun G w → paidAt eps T 1 P [w] = paidAt eps T 1 P' [w]) (B : List (List (RMove n))) (L : ℕ) (S : List (List (RMove n))) :
    paidAt eps T L (endsAfter B P) S = paidAt eps T L (endsAfter B P') S := by
  have one : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  have e1 : ∀ w : List (RMove n), OkRun G w → twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (ract w) =
      twoEnded (famNum P') (famNum P') 1 + twoEnded (famNum P') (famNum P') (ract w) := fun w hw => by
    have := h w hw
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, one] at this
    simpa using mul_left_cancel₀ heps.ne' this
  have e0 := e1 [] fun σ h => by simp at h
  simp only [ract] at e0
  have e2 : ∀ M, twoEnded (famNum P) (famNum P) M = twoEnded (famNum P') (famNum P') M := fun M => by
    have le : Submodule.span ℝ (ract '' {w : List (RMove n) | OkRun G w}) ≤ LinearMap.ker (twoEnded (famNum P) (famNum P) - twoEnded (famNum P') (famNum P')) :=
      Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        show twoEnded (famNum P) (famNum P) (ract w) - twoEnded (famNum P') (famNum P') (ract w) = 0
        have := e1 w hw; linarith)
    have := le ((all_the_matrices_exactly_when_none_is_stuck (G := G)).2 ns ▸ Submodule.mem_top : M ∈ _)
    exact sub_eq_zero.1 this
  have ctx : ∀ (Q : List (Outs n)) (X : Matrix (Fin n) (Fin n) ℂ), twoEnded (famNum (endsAfter B Q)) (famNum (endsAfter B Q)) X =
      twoEnded (famNum Q) (famNum Q) ((runNum B)ᴴ * X * runNum B) := fun Q X => by
    rw [endsAfter_num, twoEnded_context, conjTranspose_conjTranspose]
  rw [paidAt_eq eps T hT, paidAt_eq eps T hT, ctx, ctx, ctx, ctx, e2, e2]

/-- **The control at two rings.** With no swap to be had, two readings that differ are paid alike by every allowed question after any allowed runs, though the swap would
tell them. So the results on two rings do need it. -/
theorem at_two_rings_allowed_questions_do_not_tell (T : Outs 2 → List (Hold 2)) (hT : ∀ o, Tests (T o) o) :
    ∃ P P' : List (Outs 2), (∀ (B : List (List (RMove 2))) (L : ℕ) (S : List (List (RMove 2))), OkFam (evens 2) B → OkFam (evens 2) S →
        paidAt eps T L (endsAfter B P) S = paidAt eps T L (endsAfter B P') S) ∧
      (0 < eps → paidAt eps T 1 P [[.exch (Equiv.swap 0 1)]] ≠ paidAt eps T 1 P' [[.exch (Equiv.swap 0 1)]]) := by
  have triv : ∀ σ ∈ evens 2, σ = 1 := fun σ h => by
    by_contra ne
    have h0 : σ 0 = 1 := by
      by_contra h0
      have a : σ 0 = 0 := by omega
      have b : σ 1 = 1 := by
        have : σ 1 ≠ 0 := fun e => absurd (σ.injective (a.trans e.symm)) (by decide)
        omega
      exact ne (by ext x; fin_cases x <;> simp [a, b])
    have h1 : σ 1 = 0 := by
      have : σ 1 ≠ 1 := fun e => absurd (σ.injective (h0.trans e.symm)) (by decide)
      omega
    exact evens_have_no_lone_swap 0 1 (by decide) ((show σ = Equiv.swap 0 1 by ext x; fin_cases x <;> simp [h0, h1]) ▸ h)
  have dia : ∀ S : List (List (RMove 2)), OkFam (evens 2) S → ∃ d, runNum S = diagonal d := fun S => by
    induction S with
    | nil => exact fun _ => ⟨0, by simp [runNum]⟩
    | cons w S ih =>
      intro h
      obtain ⟨d, hd⟩ := ih fun w' h' => h w' (by simp [h'])
      obtain ⟨σ, hσ, m, e⟩ := run_form_ok w (h w (by simp))
      refine ⟨(fun a => Complex.I ^ m a) + d, ?_⟩
      have p1 : P (1 : Equiv.Perm (Fin 2)) = 1 := by ext a b; simp [P, Matrix.one_apply, eq_comm]
      rw [show runNum (w :: S) = ract w + runNum S by simp [runNum], hd, e, triv σ hσ, p1, Matrix.mul_one, diagonal_add]; rfl
  let o : Outs 2 := fun _ => true
  let o' : Outs 2 := fun p => if p.1 = 0 then true else p.2
  have f1 : ∀ q : Outs 2, famNum [q] = phases q := fun q => by simp [famNum]
  have size : ∀ (q : Outs 2) (r : Fin 2), star (phases q r) * phases q r = 1 := fun q r => by
    unfold phases; cases q (r, false) <;> cases q (r, true) <;> simp [ph]
  have dtell : ∀ (q : Outs 2) (d : Fin 2 → ℂ), twoEnded (phases q) (phases q) (diagonal d) = (d 0 + d 1).re := fun q d => by
    show (star (phases q) ⬝ᵥ (diagonal d *ᵥ phases q)).re = _
    congr 1
    have e : ∀ r, star (phases q) r * (diagonal d *ᵥ phases q) r = d r := fun r => by
      rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm, size, mul_one]
    rw [dotProduct, Fin.sum_univ_two, e, e]
  refine ⟨[o], [o'], fun B L S hB hS => ?_, fun pos => ?_⟩
  · obtain ⟨b, hb⟩ := dia B hB
    obtain ⟨d, hd⟩ := dia S hS
    have key : ∀ (q : Outs 2) (x : Fin 2 → ℂ), twoEnded (famNum (endsAfter B [q])) (famNum (endsAfter B [q])) (diagonal x) =
        ((star b 0 * x 0 * b 0) + (star b 1 * x 1 * b 1)).re := fun q x => by
      have := twoEnded_context (famNum [q]) (famNum [q]) (runNum B)ᴴ (diagonal x) (runNum B)
      rw [conjTranspose_conjTranspose] at this
      rw [endsAfter_num, ← this, hb, f1, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, dtell]
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, hd, ← diagonal_one, key, key, key, key]
  · have sw : runNum [[RMove.exch (Equiv.swap (0 : Fin 2) 1)]] = P (Equiv.swap 0 1) := by simp [runNum, ract, rmat]
    have val : ∀ q : Outs 2, twoEnded (phases q) (phases q) (P (Equiv.swap 0 1)) = 2 * (star (phases q 0) * phases q 1).re := fun q => by
      show (star (phases q) ⬝ᵥ (P (Equiv.swap 0 1) *ᵥ phases q)).re = _
      simp [Matrix.mulVec, dotProduct, P, Fin.sum_univ_two]
      ring
    have v0 : twoEnded (phases o) (phases o) (P (Equiv.swap 0 1)) = 2 := by
      rw [val]; simp [phases, o, ph]
    have v1 : twoEnded (phases o') (phases o') (P (Equiv.swap 0 1)) = 0 := by
      rw [val]; simp [phases, o', ph]
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, f1, f1, ← diagonal_one, dtell, dtell, sw, v0, v1]
    intro h
    have := mul_left_cancel₀ pos.ne' h
    norm_num at this

/-- whatever is closed under adding, and holds `c` times each entry in each of its four turns, holds `c` times every matrix of whole numbers -/
theorem whole_number_matrices {N : ℕ} (M : AddSubmonoid (Matrix (Fin N) (Fin N) ℂ)) (c : ℂ)
    (h : ∀ a b (t : ℕ), c • Matrix.single a b (Complex.I ^ t) ∈ M) (Z : Matrix (Fin N) (Fin N) GaussianInt) : c • Z.map GaussianInt.toComplex ∈ M := by
  have turn : ∀ (a b : Fin N) (t : ℕ) (k : ℤ), c • Matrix.single a b ((k : ℂ) * Complex.I ^ t) ∈ M := fun a b t k => by
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · have : c • Matrix.single a b (((m : ℤ) : ℂ) * Complex.I ^ t) = m • (c • Matrix.single a b (Complex.I ^ t)) := by
        ext x y; simp [Matrix.single_apply]; ring_nf
      exact this ▸ M.nsmul_mem (h a b t) m
    · have : c • Matrix.single a b (((-(m : ℤ) : ℤ) : ℂ) * Complex.I ^ t) = m • (c • Matrix.single a b (Complex.I ^ (t + 2))) := by
        ext x y; simp [Matrix.single_apply, pow_add]; ring_nf
      exact this ▸ M.nsmul_mem (h a b (t + 2)) m
  have : c • Z.map GaussianInt.toComplex = ∑ a, ∑ b, (c • Matrix.single a b (((Z a b).re : ℂ) * Complex.I ^ 0) + c • Matrix.single a b (((Z a b).im : ℂ) * Complex.I ^ 1)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Z.map GaussianInt.toComplex)]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_add, ← Matrix.single_add]
    simp [GaussianInt.toComplex_def]
  rw [this]
  exact M.sum_mem fun a _ => M.sum_mem fun b _ => M.add_mem (turn a b 0 _) (turn a b 1 _)

/-- **Twice any matrix of whole numbers is a merge of allowed runs.** -/
theorem twice_any_whole_number_matrix (ns : NoneStuck G) (Z : Matrix (Fin n) (Fin n) GaussianInt) :
    ∃ S, OkFam G S ∧ runNum S = (2 : ℂ) • Z.map GaussianInt.toComplex := by
  let M : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {A | ∃ S, OkFam G S ∧ runNum S = A}
      add_mem' := by
        rintro _ _ ⟨S, h, rfl⟩ ⟨S', h', rfl⟩
        exact ⟨S ++ S', fun w hw => (List.mem_append.1 hw).elim (h w) (h' w), runNum_app S S'⟩
      zero_mem' := ⟨[], fun w hw => by simp at hw, by simp [runNum]⟩ }
  exact whole_number_matrices M 2 (fun a b t => by
    obtain ⟨σ, hσ, rfl⟩ := ns a b
    exact ⟨pick a σ t, pick_ok G a hσ t, pick_num a σ t⟩) Z

/-- the same, said of the runs' own whole-number matrices -/
theorem twice_any_whole_number_matrix_in_numbers (ns : NoneStuck G) (Z : Matrix (Fin n) (Fin n) GaussianInt) :
    (2 : ℤ) • Z ∈ Submodule.span ℤ (APFSib.K2OnTallies.ractZ '' {w : List (RMove n) | OkRun G w}) := by
  obtain ⟨S, ok, e⟩ := twice_any_whole_number_matrix ns Z
  have sum : ∀ S : List (List (RMove n)), (S.map APFSib.K2OnTallies.ractZ).sum.map GaussianInt.toComplex = runNum S := fun S => by
    induction S with
    | nil => ext a b; simp [runNum]
    | cons w S ih =>
      rw [List.map_cons, List.sum_cons, Matrix.map_add _ (map_add _), ih, APFSib.K2OnTallies.ractZ_map]; simp [runNum]
  have : (2 : ℤ) • Z = (S.map APFSib.K2OnTallies.ractZ).sum := by
    refine Matrix.ext fun a b => GaussianInt.toComplex_injective ?_
    have := congrFun (congrFun ((sum S).trans e) a) b
    simp only [Matrix.map_apply, Matrix.smul_apply] at this ⊢
    rw [this]; simp [show GaussianInt.toComplex 2 = 2 from map_ofNat _ 2]
  rw [this]
  exact list_sum_mem fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Submodule.subset_span ⟨w, ok w hw, rfl⟩

/-- a whole number of the turning kind and of size one is one of four -/
theorem the_four_units {c : GaussianInt} (h : star c * c = 1) : ∃ k : ℕ, c = ⟨0, 1⟩ ^ k := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    have := congrArg Zsqrtd.re h
    simpa [Zsqrtd.re_mul] using this
  have r : c.re ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg c.im]
  have i : c.im ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg c.re]
  have r1 : c.re ≤ 1 := by nlinarith
  have r2 : -1 ≤ c.re := by nlinarith
  have i1 : c.im ≤ 1 := by nlinarith
  have i2 : -1 ≤ c.im := by nlinarith
  obtain ⟨x, y⟩ := c
  simp only at h1 r1 r2 i1 i2
  interval_cases x <;> interval_cases y <;> simp at h1
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- every ring knocked once, before a run, in whole numbers -/
theorem round_in_numbers (k : ℕ) (w : List (RMove n)) : APFSib.K2OnTallies.ractZ (round n k ++ w) = (⟨0, 1⟩ : GaussianInt) ^ k • APFSib.K2OnTallies.ractZ w := by
  refine Matrix.ext fun a b => GaussianInt.toComplex_injective ?_
  have l := congrFun (congrFun (APFSib.K2OnTallies.ractZ_map (round n k ++ w)) a) b
  have r := congrFun (congrFun (APFSib.K2OnTallies.ractZ_map w) a) b
  rw [ract_app, round_num] at l
  simp only [Matrix.map_apply] at l r
  rw [l, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_pow, r]
  congr 2
  simp [GaussianInt.toComplex_def]

/-- **K2's last clause on numbers, for any allowed moves at all:** the differences of allowed runs that read alike span one minus a quarter turn times what the
allowed runs span. (Two runs read alike exactly when one is a unit times the other; that is the result's own clause and speaks of each pair of runs.) -/
theorem the_differences_of_allowed_runs_that_read_alike (X : Matrix (Fin n) (Fin n) GaussianInt) :
    X ∈ Submodule.span ℤ {D | ∃ w w' : List (RMove n), OkRun G w ∧ OkRun G w' ∧ (∃ c : GaussianInt, star c * c = 1 ∧ APFSib.K2OnTallies.ractZ w = c • APFSib.K2OnTallies.ractZ w') ∧
        D = APFSib.K2OnTallies.ractZ w - APFSib.K2OnTallies.ractZ w'} ↔
      ∃ Y ∈ Submodule.span ℤ (APFSib.K2OnTallies.ractZ '' {w : List (RMove n) | OkRun G w}), X = (⟨1, -1⟩ : GaussianInt) • Y := by
  let u : Matrix (Fin n) (Fin n) GaussianInt →ₗ[ℤ] Matrix (Fin n) (Fin n) GaussianInt :=
    { toFun := fun Y => (⟨1, -1⟩ : GaussianInt) • Y, map_add' := fun a b => smul_add _ a b, map_smul' := fun a b => smul_comm _ a b }
  set R := Submodule.span ℤ (APFSib.K2OnTallies.ractZ '' {w : List (RMove n) | OkRun G w}) with hR
  have run : ∀ (k : ℕ) (w : List (RMove n)), OkRun G w → (⟨0, 1⟩ : GaussianInt) ^ k • APFSib.K2OnTallies.ractZ w ∈ R := fun k w hw =>
    Submodule.subset_span ⟨round n k ++ w, ok_app G (round_ok G k) hw, round_in_numbers k w⟩
  constructor
  · intro h
    have le : Submodule.span ℤ {D | ∃ w w' : List (RMove n), OkRun G w ∧ OkRun G w' ∧ (∃ c : GaussianInt, star c * c = 1 ∧ APFSib.K2OnTallies.ractZ w = c • APFSib.K2OnTallies.ractZ w') ∧
        D = APFSib.K2OnTallies.ractZ w - APFSib.K2OnTallies.ractZ w'} ≤ R.map u := Submodule.span_le.2 (by
      rintro _ ⟨w, w', _, h', ⟨c, hc, e⟩, rfl⟩
      obtain ⟨k, rfl⟩ := the_four_units hc
      -- one minus a power of the turn is one minus the turn, times a sum of powers
      refine ⟨-∑ j ∈ Finset.range k, (⟨0, 1⟩ : GaussianInt) ^ j • APFSib.K2OnTallies.ractZ w', R.neg_mem (R.sum_mem fun j _ => run j w' h'), ?_⟩
      show (⟨1, -1⟩ : GaussianInt) • -∑ j ∈ Finset.range k, (⟨0, 1⟩ : GaussianInt) ^ j • APFSib.K2OnTallies.ractZ w' = _
      rw [e, ← Finset.sum_smul, smul_neg, smul_smul]
      have g : (⟨1, -1⟩ : GaussianInt) * ∑ j ∈ Finset.range k, (⟨0, 1⟩ : GaussianInt) ^ j = 1 - ⟨0, 1⟩ ^ k := by
        rw [show (⟨1, -1⟩ : GaussianInt) = 1 - ⟨0, 1⟩ by decide]; exact mul_neg_geom_sum _ k
      rw [g, sub_smul, one_smul, neg_sub])
    obtain ⟨Y, hY, e⟩ := le h
    exact ⟨Y, hY, e.symm⟩
  · rintro ⟨Y, hY, rfl⟩
    have le : R ≤ (Submodule.span ℤ {D | ∃ w w' : List (RMove n), OkRun G w ∧ OkRun G w' ∧ (∃ c : GaussianInt, star c * c = 1 ∧ APFSib.K2OnTallies.ractZ w = c • APFSib.K2OnTallies.ractZ w') ∧
        D = APFSib.K2OnTallies.ractZ w - APFSib.K2OnTallies.ractZ w'}).comap u := Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.subset_span ⟨w, round n 1 ++ w, hw, ok_app G (round_ok G 1) hw, ⟨⟨0, -1⟩, by decide, ?_⟩, ?_⟩
      · rw [round_in_numbers, smul_smul, show (⟨0, -1⟩ : GaussianInt) * ⟨0, 1⟩ ^ 1 = 1 by decide, one_smul]
      · show (⟨1, -1⟩ : GaussianInt) • APFSib.K2OnTallies.ractZ w = _
        rw [round_in_numbers, show (⟨1, -1⟩ : GaussianInt) = 1 - ⟨0, 1⟩ ^ 1 by decide, sub_smul, one_smul])
    exact le hY

/-- **K1 on tallies, with allowed preparations only:** what allowed runs prepare from one ring spans every reading. -/
theorem what_allowed_runs_prepare_spans (ns : NoneStuck G) (r : Fin n) :
    Submodule.span ℝ (APFSib.K1OnTallies.classT r '' {w : List (RMove n) | OkRun G w}) = ⊤ := by
  let at_ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ) := { toFun := fun M i => M i r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have cls : ∀ w : List (RMove n), APFSib.K1OnTallies.classT r w = at_ (ract w) := fun w => by
    funext i
    show GaussianInt.toComplex ((APFSib.K2OnTallies.ractZ w *ᵥ Pi.single r 1) i) = ract w i r
    rw [← APFSib.K2OnTallies.ractZ_map]; simp
  have im : APFSib.K1OnTallies.classT r '' {w : List (RMove n) | OkRun G w} = at_ '' (ract '' {w : List (RMove n) | OkRun G w}) := by
    rw [Set.image_image]; exact Set.image_congr fun w _ => cls w
  rw [im, Submodule.span_image, (all_the_matrices_exactly_when_none_is_stuck).2 ns, Submodule.map_top, LinearMap.range_eq_top]
  exact fun x => ⟨Matrix.of fun i _ => x i, rfl⟩

/-- each ring knocked its own number of times, with no exchange -/
theorem own_knocks (e : Fin n → ℕ) : ∃ w : List (RMove n), OkRun G w ∧ ract w = diagonal fun r => Complex.I ^ e r := by
  refine ⟨(List.finRange n).flatMap fun r => List.replicate (e r) (RMove.knock r), fun σ h => ?_, ?_⟩
  · obtain ⟨r, _, h⟩ := List.mem_flatMap.1 h; exact absurd (List.eq_of_mem_replicate h) (by simp)
  · have : ((List.finRange n).flatMap fun r => List.replicate (e r) (RMove.knock r)) = ((List.finRange n).flatMap fun r => List.replicate (e r) r).map RMove.knock := by
      rw [List.map_flatMap]; simp
    rw [this, knocks_num]; congr 1; funext r; congr 1
    rw [List.count_flatMap, ← Fin.sum_univ_def]
    simp [List.count_replicate]

/-- whatever a list of allowed holds does, an allowed run does -/
theorem allowed_holds_are_an_allowed_run (l : List (Hold n)) (hl : ∀ h ∈ l, h.σ ∈ G) : ∃ w, OkRun G w ∧ ∀ o, doneTo (holdsOf w) o = doneTo l o := by
  induction l with
  | nil => exact ⟨[], fun σ h => by simp at h, fun _ => rfl⟩
  | cons h l ih =>
    obtain ⟨W, oW, hW⟩ := ih fun h' m => hl h' (List.mem_cons_of_mem _ m)
    choose e he using fun r : Fin n => unit_is_a_power (h.b r) (h.c r)
    obtain ⟨w, ow, hw⟩ := own_knocks (G := G) e
    refine ⟨W ++ (w ++ [.exch h.σ]), ok_app G oW (ok_app G ow fun σ m => by simp at m; exact m ▸ hl h (by simp)), fun o => ?_⟩
    show _ = doneTo l (h.act o)
    rw [← hW]
    apply phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, ← mulVec_mulVec]
    congr 1
    funext r
    rw [ract_app, hw, unit_of_a_hold, he, show ract [RMove.exch h.σ] = P h.σ by simp [ract, rmat], ← mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 1
    simp [P, Matrix.mulVec, dotProduct]

open APFSib.K2OneRun (left right rings beside)

theorem left_is_even {a b : ℕ} {h : Hold a} (e : h.σ ∈ evens a) : (left b h).σ ∈ evens (a + b) := by
  show Equiv.Perm.sign _ = 1
  have : Equiv.Perm.sign h.σ = 1 := e
  rw [left, ← Equiv.trans_assoc, Equiv.Perm.sign_symm_trans_trans, ← Equiv.Perm.sumCongr, Equiv.Perm.sign_sumCongr, this]
  simp

theorem right_is_even {a b : ℕ} {h : Hold b} (e : h.σ ∈ evens b) : (right a h).σ ∈ evens (a + b) := by
  show Equiv.Perm.sign _ = 1
  have : Equiv.Perm.sign h.σ = 1 := e
  rw [right, ← Equiv.trans_assoc, Equiv.Perm.sign_symm_trans_trans, ← Equiv.Perm.sumCongr, Equiv.Perm.sign_sumCongr, this]
  simp

theorem a_runs_holds_are_its_moves (w : List (RMove n)) (ok : OkRun (evens n) w) : ∀ h ∈ holdsOf w, h.σ ∈ evens n := by
  induction w with
  | nil => intro h hh; simp [holdsOf] at hh
  | cons k w ih =>
    intro h hh
    rw [holdsOf, List.mem_append] at hh
    rcases hh with hh | hh
    · exact ih (fun σ hs => ok σ (List.mem_cons_of_mem _ hs)) h hh
    · rw [List.mem_singleton] at hh; subst hh
      cases k with
      | knock k => exact (evens n).one_mem
      | exch σ => exact ok σ (by simp)

/-- **K3's one closed run:** the members of an allowed family, held side by side, are done by one allowed run of the context that holds them all. -/
theorem one_allowed_run_does_all_the_members (S : List (List (RMove n))) (ok : OkFam (evens n) S) :
    ∃ W, OkRun (evens (rings n S.length)) W ∧ ∀ o, doneTo (holdsOf W) o = doneTo (APFSib.K3OnTheOccupant.sideRuns holdsOf S) o := by
  apply allowed_holds_are_an_allowed_run
  induction S with
  | nil => intro h hh; simp [APFSib.K3OnTheOccupant.sideRuns] at hh
  | cons w S ih =>
    intro h hh
    rcases (List.mem_append (α := Hold (n + rings n S.length))).1 hh with hh | hh <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    · exact left_is_even (a_runs_holds_are_its_moves w (ok w (by simp)) k hk)
    · exact right_is_even (ih (fun w' h' => ok w' (List.mem_cons_of_mem _ h')) k hk)

theorem first_is_even {m : ℕ} {σ : Equiv.Perm (Fin m)} (h : σ ∈ evens m) :
    (ringAt.symm.trans (Equiv.prodCongr σ (Equiv.refl (Fin n)))).trans ringAt ∈ evens (m * n) := by
  show Equiv.Perm.sign _ = 1
  have e : Equiv.Perm.sign σ = 1 := h
  rw [Equiv.Perm.sign_symm_trans_trans, show Equiv.prodCongr σ (Equiv.refl (Fin n)) = Equiv.prodCongrLeft fun _ => σ by ext ⟨a, b⟩ <;> rfl, Equiv.Perm.sign_prodCongrLeft]
  simp [e]

theorem second_is_even {m : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ ∈ evens n) :
    (ringAt.symm.trans (Equiv.prodCongr (Equiv.refl (Fin m)) σ)).trans ringAt ∈ evens (m * n) := by
  show Equiv.Perm.sign _ = 1
  have e : Equiv.Perm.sign σ = 1 := h
  rw [Equiv.Perm.sign_symm_trans_trans, show Equiv.prodCongr (Equiv.refl (Fin m)) σ = Equiv.prodCongrRight fun _ => σ by ext ⟨a, b⟩ <;> rfl, Equiv.Perm.sign_prodCongrRight]
  simp [e]

theorem first_run_is_even {m : ℕ} {w : List (RMove m)} (ok : OkRun (evens m) w) : OkRun (evens (m * n)) (firstRun n w) := fun τ h => by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  cases k with
  | knock k => simp [firstMove] at h
  | exch σ => simp only [firstMove, List.mem_singleton, RMove.exch.injEq] at h; exact h ▸ first_is_even (ok σ hk)

theorem second_run_is_even {m : ℕ} {w : List (RMove n)} (ok : OkRun (evens n) w) : OkRun (evens (m * n)) (secondRun m w) := fun τ h => by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
  cases k with
  | knock k => simp [secondMove] at h
  | exch σ => simp only [secondMove, List.mem_singleton, RMove.exch.injEq] at h; exact h ▸ second_is_even (ok σ hk)

/-- **K4's generating clause, with allowed runs of each member:** four times any matrix of whole numbers on the two members' context is a merge of runs, each an
allowed run of the one and an allowed run of the other. -/
theorem the_two_members_allowed_runs_generate {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))} {G' : Subgroup (Equiv.Perm (Fin n))} (ns : NoneStuck G) (ns' : NoneStuck G')
    (Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt) :
    ∃ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w w', OkRun G w ∧ OkRun G' w' ∧ s = firstRun n w ++ secondRun m w') ∧ runNum S = (4 : ℂ) • Z.map GaussianInt.toComplex := by
  let M : AddSubmonoid (Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :=
    { carrier := {A | ∃ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w w', OkRun G w ∧ OkRun G' w' ∧ s = firstRun n w ++ secondRun m w') ∧ runNum S = A}
      add_mem' := by
        rintro _ _ ⟨S, h, rfl⟩ ⟨S', h', rfl⟩
        exact ⟨S ++ S', fun w hw => (List.mem_append.1 hw).elim (h w) (h' w), runNum_app S S'⟩
      zero_mem' := ⟨[], fun w hw => by simp at hw, by simp [runNum]⟩ }
  refine whole_number_matrices M 4 (fun a b t => ?_) Z
  obtain ⟨σ, hσ, e⟩ := ns (ringAt.symm a).1 (ringAt.symm b).1
  obtain ⟨σ', hσ', e'⟩ := ns' (ringAt.symm a).2 (ringAt.symm b).2
  refine ⟨(pick (ringAt.symm a).1 σ t).flatMap fun w => (pick (ringAt.symm a).2 σ' 0).map fun w' => firstRun n w ++ secondRun m w', fun s hs => ?_, ?_⟩
  · obtain ⟨w, hw, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hs
    exact ⟨w, w', pick_ok G _ hσ t w hw, pick_ok G' _ hσ' 0 w' hw', rfl⟩
  · have prod : ∀ (S : List (List (RMove m))) (S' : List (List (RMove n))), runNum (S.flatMap fun w => S'.map fun w' => firstRun n w ++ secondRun m w') =
        inFirst n (runNum S) * inSecond m (runNum S') := fun S S' => by
      have one : ∀ (w : List (RMove m)) (S' : List (List (RMove n))), runNum (S'.map fun w' => firstRun n w ++ secondRun m w') = inFirst n (ract w) * inSecond m (runNum S') := fun w S' => by
        induction S' with
        | nil => simp [runNum]
        | cons w' S' ih =>
          have c : ∀ {N : ℕ} (v : List (RMove N)) V, runNum (v :: V) = ract v + runNum V := fun v V => by simp [runNum]
          rw [List.map_cons, c, c, ih, map_add, Matrix.mul_add, ract_app, (a_members_run_in_the_context w w').1, (a_members_run_in_the_context w w').2]
      rw [runNum_flat]
      simp only [one]
      induction S with
      | nil => simp [runNum]
      | cons w S ih =>
        rw [List.map_cons, List.sum_cons, ih, ← Matrix.add_mul, ← map_add]; simp [runNum]
    rw [prod, pick_num, pick_num, e, e', both_together]
    ext x y
    obtain ⟨x, rfl⟩ := ringAt.surjective x
    obtain ⟨y, rfl⟩ := ringAt.surjective y
    obtain ⟨a, rfl⟩ := ringAt.surjective a
    obtain ⟨b, rfl⟩ := ringAt.surjective b
    simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Prod.ext_iff]
    split_ifs <;> (simp_all; try ring)

/-- a question of each member, both of allowed runs, is one question of allowed runs of the context they share -/
theorem a_question_of_both_is_allowed {m : ℕ} {E : Event m} {E' : Event n} (h : OkEv (evens m) E) (h' : OkEv (evens n) E') : OkEv (evens (m * n)) (eventOfBoth E E') := by
  intro B hB w hw
  obtain ⟨S, hS, hB⟩ := List.mem_flatMap.1 hB
  obtain ⟨S', hS', rfl⟩ := List.mem_map.1 hB
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨b, hb, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
  obtain ⟨a, ka, rfl⟩ := List.mem_map.1 ha
  obtain ⟨b, kb, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_singleton] at hc; subst hc
  exact ok_app _ (ok_app _ (first_run_is_even (h S hS a ka)) (second_run_is_even (h' S' hS' b kb))) fun σ m => by simp at m

/-- **K2's first clause:** an allowed step of the whole context, the reference ring among them, that leaves the reference in its place is an allowed run of the rings
that are read. -/
theorem an_allowed_step_that_respects_merging_is_an_allowed_run (hn : 2 ≤ n) (H : Hold (n + 1)) (ok : H.σ ∈ evens (n + 1)) (hH : RespectsMerging H) :
    ∃ w, OkRun (evens n) w ∧ ∀ o, readAgainst (H.act o) = doneTo (holdsOf w) (readAgainst o) := by
  have h0 := (merging_is_respected_exactly_when_the_reference_stays hn H).1.1 hH
  obtain ⟨⟨p, σ⟩, hσ⟩ := Equiv.Perm.decomposeFin.symm.surjective H.σ
  have hp : p = 0 := by rw [← hσ, Equiv.Perm.decomposeFin_symm_apply_zero] at h0; exact h0
  have hs : ∀ r : Fin n, H.σ r.succ = (σ r).succ := fun r => by
    rw [← hσ, Equiv.Perm.decomposeFin_symm_apply_succ, hp]; simp
  have even : σ ∈ evens n := by
    have : Equiv.Perm.sign H.σ = 1 := ok
    rw [← hσ, hp, Equiv.Perm.decomposeFin.symm_sign] at this
    show Equiv.Perm.sign σ = 1
    simpa using this
  choose e he using fun r : Fin n => unit_is_a_power (H.b r.succ) (H.c r.succ)
  obtain ⟨e0, he0⟩ := star_unit_is_a_power (H.b 0) (H.c 0)
  obtain ⟨w, ok', hw⟩ := own_knocks (G := evens n) fun r => e r + e0
  refine ⟨w ++ [.exch σ], ok_app _ ok' fun τ h => by simp at h; exact h ▸ even, fun o => phases_tell_all (funext fun r => ?_)⟩
  rw [a_run_does_what_its_matrix_does, ract_app, hw, show ract [RMove.exch σ] = P σ by simp [ract, rmat], ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, read_against,
    unit_of_a_hold, unit_of_a_hold, h0, hs, star_mul', he, he0]
  have : (P σ *ᵥ phases (readAgainst o)) r = phases (readAgainst o) (σ r) := by simp [P, Matrix.mulVec, dotProduct]
  rw [this, read_against, pow_add]; ring

/-- **With two rings to spare, a pair of swaps does the work of one.** Whatever any hold does to the rings that are read, an even hold of the context with two more rings
does to them. The two more rings are not read. So a context with two rings to spare lacks nothing. -/
theorem with_two_rings_to_spare (h : Hold n) : ∃ H : Hold (n + 2), H.σ ∈ evens (n + 2) ∧ ∀ (p : Outs n) (q : Outs 2), ∃ q', H.act (beside p q) = beside (h.act p) q' := by
  let k : Hold 2 := ⟨if Equiv.Perm.sign h.σ = 1 then 1 else Equiv.swap 0 1, fun _ => false, fun _ => false⟩
  refine ⟨⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr h.σ k.σ).trans finSumFinEquiv), Fin.addCases (motive := fun _ => Bool) h.b k.b, Fin.addCases (motive := fun _ => Bool) h.c k.c⟩, ?_, fun p q => ⟨k.act q, ?_⟩⟩
  · show Equiv.Perm.sign _ = 1
    rw [← Equiv.trans_assoc, Equiv.Perm.sign_symm_trans_trans, ← Equiv.Perm.sumCongr, Equiv.Perm.sign_sumCongr]
    rcases Int.units_eq_one_or (Equiv.Perm.sign h.σ) with e | e
    · simp [k, e]
    · simp [k, e]
  · funext x; obtain ⟨r, y⟩ := x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> simp [Hold.act, mono, beside, -Fin.natAdd_eq_addNat]

/-- **One step on, of every ring together, is enough by itself,** with any number of rings: every ring moves one place on, and the last to the first. With that one
move, and no other, no ring is stuck. So all that is proved above of a `G` that leaves none stuck holds of it. -/
theorem one_step_on_leaves_none_stuck : NoneStuck (Subgroup.zpowers (finRotate n)) := fun i j => by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have pow : ∀ (k : ℕ) (i : Fin (n + 1)), (((finRotate (n + 1)) ^ k) i).val = (i.val + k) % (n + 1) := fun k i => by
      induction k with
      | zero => simp [Nat.mod_eq_of_lt i.isLt]
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod, Nat.add_assoc]
    refine ⟨finRotate (n + 1) ^ (n + 1 - i.val + j.val), Subgroup.npow_mem_zpowers _ _, Fin.ext ?_⟩
    have := i.isLt
    rw [pow, show i.val + (n + 1 - i.val + j.val) = j.val + (n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- and with two rings or more it leaves no ring where it is -/
theorem one_step_on_moves_every_ring (i : Fin (n + 2)) : finRotate (n + 2) i ≠ i := fun e => by
  rw [finRotate_apply] at e
  exact absurd (add_eq_left.1 e) (by simp)

end APFSib.FewerMoves
