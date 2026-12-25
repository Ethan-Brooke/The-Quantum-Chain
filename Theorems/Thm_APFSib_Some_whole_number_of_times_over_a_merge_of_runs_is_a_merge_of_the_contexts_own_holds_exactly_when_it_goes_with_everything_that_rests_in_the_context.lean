/-
name: APFSib_Some_whole_number_of_times_over_a_merge_of_runs_is_a_merge_of_the_contexts_own_holds_exactly_when_it_goes_with_everything_that_rests_in_the_context
title: Some whole number of times over a merge of runs is a merge of the contexts own holds exactly when it goes with everything that rests in the context
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Then every event, question, change, measurement and loop turn that leaves alone what rests has a match made of the context's own holds, and no change of its own alters what rests. One piece is the case where nothing rests but the numbers.
 Proved here: Adds.times, Adds.sum, no_more_than_there_is_room_for, whole_axes, some_times, merges_add, had_exactly_when_it_goes_with_all_that_rests, one_number_for_all, times_over, every_such_event_is_had, every_such_question_is_had, every_such_change_is_had, every_such_measurement_is_had, what_rests_is_kept, every_such_turn_is_had, one_piece_is_when_nothing_rests.
note: Sib 698, passed by Auditor 331 as a conditional characterization, to be kept beside the ruled ends and not put in their place. The closing tests and the preparations are supplied. The common knock is asked, and something weaker would do: that some whole number of times it is a merge of the context's own holds. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ThingsInWholeNumbersThatCanBeAddedAndTurnedAQuarterAndWhatItIsToBeAtRightAngles
import Theorems.Thm_APFSib_In_any_context_whose_own_steps_can_do_the_common_knock_the_score_is_a_bill_of_a_closed_run_and_families_are_told_alike_exactly_when_they_come_to_one_vector
import Definitions.Def_APFSib_WhatIsAskedOfTheHoldsOfAContextAndWhatItIsForAThingToRestInIt

set_option autoImplicit false

namespace APFSib.AnyContext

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

open APFSib.EveryContext

open APFSib.FewerMoves (runNum_app)

open scoped ComplexOrder

variable {n : ℕ}

variable {A : Set (List (RMove n))}

section whole

variable {ι : Type} [Fintype ι] {L : Set (ι → ℂ)}

omit [Fintype ι] in
theorem Adds.times (h : Adds L) {x : ι → ℂ} (hx : x ∈ L) {z : ℂ} (hz : Whole z) : z • x ∈ L := by
  have nat : ∀ (m : ℕ) {y : ι → ℂ}, y ∈ L → (m : ℂ) • y ∈ L := fun m y hy => by
    induction m with
    | zero => simpa using h.zero
    | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact h.add _ ih _ hy
  have neg : ∀ {y : ι → ℂ}, y ∈ L → -y ∈ L := fun {y} hy => by
    have := h.turn _ (h.turn _ hy); rwa [smul_smul, Complex.I_mul_I, neg_one_smul] at this
  have int : ∀ (m : ℤ) {y : ι → ℂ}, y ∈ L → (m : ℂ) • y ∈ L := fun m y hy => by
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using nat k hy
    · simpa using neg (nat k hy)
  obtain ⟨a, b, rfl⟩ := hz
  rw [add_smul, mul_smul]; exact h.add _ (int a hx) _ (int b (h.turn _ hx))

omit [Fintype ι] in
theorem Adds.sum (h : Adds L) {m : ℕ} (f : Fin m → ι → ℂ) (hf : ∀ j, f j ∈ L) : ∑ j, f j ∈ L := Finset.sum_induction f (· ∈ L) (fun _ _ a b => h.add _ a _ b) h.zero fun j _ => hf j

theorem no_more_than_there_is_room_for {m : ℕ} {E : Fin m → ι → ℂ} (h : Apart L E) : m ≤ Fintype.card ι := by
  have li : LinearIndependent ℂ E := by
    rw [Fintype.linearIndependent_iff]
    intro a e k
    have := product_with h.right a k
    rw [e, dotProduct_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (self_ne (h.some k))
  simpa using li.fintype_card_le_finrank

/-- whole axes: some of them, at right angles, fill all that they fill together -/
theorem whole_axes (h : Adds L) : ∃ (m : ℕ) (E : Fin m → ι → ℂ), Apart L E ∧ L ⊆ Submodule.span ℂ (Set.range E) := by
  classical
  let P : ℕ → Prop := fun m => ∃ E : Fin m → ι → ℂ, Apart L E
  have p0 : P 0 := ⟨Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  obtain ⟨E, hE⟩ : P (Nat.findGreatest P (Fintype.card ι)) := Nat.findGreatest_spec (Nat.zero_le _) p0
  have no : ¬ P (Nat.findGreatest P (Fintype.card ι) + 1) := fun q => by
    obtain ⟨E', hE'⟩ := q
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (no_more_than_there_is_room_for hE') ⟨E', hE'⟩
  refine ⟨_, E, hE, fun t ht => ?_⟩
  by_contra out
  let N : Fin (Nat.findGreatest P (Fintype.card ι)) → ℂ := fun k => star (E k) ⬝ᵥ E k
  let y : ι → ℂ := (∏ k, N k) • t - ∑ j, ((∏ k ∈ Finset.univ.erase j, N k) * (star (E j) ⬝ᵥ t)) • E j
  have N0 : ∏ k, N k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => self_ne (hE.some k)
  have my : y ∈ L := by
    have wN : ∀ k, Whole (N k) := fun k => product_whole (h.whole _ (hE.made k)) (h.whole _ (hE.made k))
    have neg : ∀ {x : ι → ℂ}, x ∈ L → -x ∈ L := fun {x} hx => by have := h.times hx (z := -1) ⟨-1, 0, by simp⟩; rwa [neg_one_smul] at this
    rw [show y = (∏ k, N k) • t + -∑ j, ((∏ k ∈ Finset.univ.erase j, N k) * (star (E j) ⬝ᵥ t)) • E j from sub_eq_add_neg _ _]
    exact h.add _ (h.times ht (whole_prod _ _ fun k _ => wN k)) _ (neg (h.sum _ fun j => h.times (hE.made j) ((whole_prod _ _ fun k _ => wN k).mul (product_whole (h.whole _ (hE.made j)) (h.whole _ ht)))))
  have ry : ∀ k, star (E k) ⬝ᵥ y = 0 := fun k => by
    rw [dotProduct_sub, product_with hE.right, dotProduct_smul, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ k)]; ring
  have y0 : y ≠ 0 := fun e => out <| by
    have : t = (∏ k, N k)⁻¹ • ∑ j, ((∏ k ∈ Finset.univ.erase j, N k) * (star (E j) ⬝ᵥ t)) • E j := by rw [← sub_eq_zero.1 e, smul_smul, inv_mul_cancel₀ N0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have flip : ∀ a b : ι → ℂ, star a ⬝ᵥ b = 0 → star b ⬝ᵥ a = 0 := fun a b e => by rw [star_dotProduct, e, star_zero]
  refine no ⟨Fin.snoc E y, fun k => ?_, fun k => ?_, fun j k => ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]; exact my
    · rw [Fin.snoc_castSucc]; exact hE.made k
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last]; exact y0
    · rw [Fin.snoc_castSucc]; exact hE.some k
  · refine Fin.lastCases ?_ (fun j => ?_) j <;> refine Fin.lastCases ?_ (fun k => ?_) k
    · intro c; exact absurd rfl c
    · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact flip _ _ (ry k)
    · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact ry j
    · intro c; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hE.right j k fun e => c (by rw [e])

/-- **some whole number of times anything whole that they fill is one of them** -/
theorem some_times (h : Adds L) {v : ι → ℂ} (w : ∀ r, Whole (v r)) (hv : v ∈ Submodule.span ℂ L) : ∃ k : ℕ, 1 ≤ k ∧ (k : ℂ) • v ∈ L := by
  classical
  obtain ⟨m, E, hE, all⟩ := whole_axes h
  choose N hN eN using fun j => size_counts (h.whole _ (hE.made j)) (hE.some j)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 all hv)
  refine ⟨∏ j, N j, Finset.one_le_prod' fun j _ => hN j, ?_⟩
  rw [Finset.smul_sum]
  refine h.sum _ fun j => ?_
  have : ((∏ j, N j : ℕ) : ℂ) • a j • E j = ((∏ k ∈ Finset.univ.erase j, (N k : ℂ)) * (star (E j) ⬝ᵥ ∑ i, a i • E i)) • E j := by
    rw [product_with hE.right, eN, smul_smul]; push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (N k : ℂ)) (Finset.mem_univ j)]; congr 1; ring
  rw [this]
  exact h.times (hE.made j) ((whole_prod _ _ fun k _ => ⟨N k, 0, by simp⟩).mul (product_whole (h.whole _ (hE.made j)) w))

end whole

theorem merges_add (h : SomeHolds A) : Adds {x | ∃ S, There A S ∧ inARow (runNum S) = x} where
  zero := ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [runNum]⟩
  add := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨S ++ S', fun w hw => (List.mem_append.1 hw).elim (hS w) (hS' w), by rw [runNum_app, map_add]⟩
  turn := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨k, hk, hm⟩ := h.knock
    refine ⟨S.map (k ++ ·), fun w hw => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw; exact h.app _ hk _ (hS v hv), ?_⟩
    rw [← map_smul]; congr 1; clear hS
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
      rw [List.map_cons, show runNum ((k ++ w) :: S.map (k ++ ·)) = ract (k ++ w) + runNum (S.map (k ++ ·)) by simp [runNum], ih, show runNum (w :: S) = ract w + runNum S by simp [runNum], smul_add,
        ract_app, hm, smul_mul_assoc, Matrix.one_mul]
  whole := by rintro _ ⟨S, _, rfl⟩ ⟨a, b⟩; exact whole_merge S a b

/-- **2. What a context's own holds come to, exactly.** Take any merge of runs at all. Some whole number of times over it is a merge of the context's own holds, exactly when it goes with
everything that rests in the context -/
theorem had_exactly_when_it_goes_with_all_that_rests (h : SomeHolds A) (S : List (List (RMove n))) :
    (∃ k : ℕ, 1 ≤ k ∧ ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum S) ↔ GoesWithAll A (runNum S) := by
  constructor
  · rintro ⟨k, hk, S', hS', e⟩ K hK
    have := own_merges_go S' hS' K hK
    rw [e, smul_mul_assoc, mul_smul_comm] at this
    exact smul_right_injective _ (by exact_mod_cast (show k ≠ 0 by omega) : (k : ℂ) ≠ 0) this
  · intro g
    have sp : inARow (runNum S) ∈ Submodule.span ℂ {x | ∃ S, There A S ∧ inARow (runNum S) = x} := by
      have := Submodule.mem_map_of_mem (f := inARow (n := n)) (what_goes_with_all_that_rests h g)
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨[w], fun v hv => by rw [List.mem_singleton.1 hv]; exact hw, by simp [runNum]⟩
    obtain ⟨k, hk, S', hS', e⟩ := some_times (merges_add h) (fun p => whole_merge S p.1 p.2) sp
    refine ⟨k, hk, S', hS', ?_⟩
    ext a b; exact congrFun e (a, b)

/-- one number of times for all the branches of all the events -/
theorem one_number_for_all (h : SomeHolds A) (E : Event n) (g : LeavesAlone A E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ S ∈ E, ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum S := by
  have again : ∀ (m : ℕ) (S : List (List (RMove n))), There A S → ∃ S', There A S' ∧ runNum S' = (m : ℂ) • runNum S := fun m S hS => by
    induction m with
    | zero => exact ⟨[], fun _ h => absurd h List.not_mem_nil, by simp [runNum]⟩
    | succ m ih =>
      obtain ⟨S', a, b⟩ := ih
      exact ⟨S' ++ S, fun w hw => (List.mem_append.1 hw).elim (a w) (hS w), by rw [runNum_app, b, Nat.cast_succ, add_smul, one_smul]⟩
  induction E with
  | nil => exact ⟨1, le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons S E ih =>
    obtain ⟨k, hk, a⟩ := ih fun S' h' => g S' (by simp [h'])
    obtain ⟨j, hj, S', hS', e⟩ := (had_exactly_when_it_goes_with_all_that_rests h S).2 (g S (by simp))
    refine ⟨k * j, Nat.mul_pos hk hj, fun Z hZ => ?_⟩
    rcases List.mem_cons.1 hZ with rfl | hZ
    · obtain ⟨Y, b, c⟩ := again k S' hS'
      exact ⟨Y, b, by rw [c, e, smul_smul]; push_cast; rfl⟩
    · obtain ⟨Y, b, c⟩ := a Z hZ
      obtain ⟨Y', b', c'⟩ := again j Y b
      exact ⟨Y', b', by rw [c', c, smul_smul]; push_cast; rw [mul_comm]⟩

/-- an event whose branches are each `k` times another's: the same map and the same effect, against `k` times as many runs that do nothing -/
theorem times_over {k : ℕ} (hk : 1 ≤ k) (E : Event n) (f : List (List (RMove n)) → List (List (RMove n))) (hn : ∀ S ∈ E, runNum (f S) = (k : ℂ) • runNum S) (N L : ℕ) :
    actOf N (k * L) (E.map f) = actOf N L E ∧ backOf N (k * L) (E.map f) = backOf N L E := by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  constructor
  · have c : ∀ S ∈ E, conjBy (runNum (f S)) = ((k : ℂ) * k) • conjBy (runNum S) := fun S hS => by
      rw [hn S hS]; ext Z : 1
      simp [conjBy, Matrix.conjTranspose_smul, smul_smul]
    rw [actOf, actOf, List.map_map]
    have : (E.map ((fun S => conjBy (runNum S)) ∘ f)).sum = ((k : ℂ) * k) • (E.map fun S => conjBy (runNum S)).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S hS => c S hS
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp
  · have c : ∀ S ∈ E, (runNum (f S))ᴴ * runNum (f S) = ((k : ℂ) * k) • ((runNum S)ᴴ * runNum S) := fun S hS => by
      rw [hn S hS]; simp [Matrix.conjTranspose_smul, smul_smul]
    rw [backOf, backOf, List.map_map]
    have : (E.map ((fun S => (runNum S)ᴴ * runNum S) ∘ f)).sum = ((k : ℂ) * k) • (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S hS => c S hS
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp

/-- **3. Every event that leaves alone what rests is had from the context's own holds** -/
theorem every_such_event_is_had (h : SomeHolds A) (E : Event n) (g : LeavesAlone A E) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ E', ThereEv A E' ∧ ∀ N L : ℕ, actOf N (k * L) E' = actOf N L E ∧ backOf N (k * L) E' = backOf N L E := by
  classical
  obtain ⟨k, hk, a⟩ := one_number_for_all h E g
  let f : List (List (RMove n)) → List (List (RMove n)) := fun S => if hS : S ∈ E then (a S hS).choose else []
  have hf : ∀ S (hS : S ∈ E), There A (f S) ∧ runNum (f S) = (k : ℂ) • runNum S := fun S hS => by simp only [f, dif_pos hS]; exact (a S hS).choose_spec
  exact ⟨k, hk, E.map f, fun S hS => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hS; exact (hf Z hZ).1, times_over hk E f fun S hS => (hf S hS).2⟩

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
/-- **3. Every question that leaves alone what rests is a question of the context's own,** with the same share of whole bills on every state -/
theorem every_such_question_is_had (h : SomeHolds A) (q : Question eps T) (g : LeavesAlone A q.E) :
    ∃ q' : Question eps T, ThereEv A q'.E ∧ (∀ F : Kept n, share eps T q'.N q'.L q'.E F.1 = share eps T q.N q.L q.E F.1) ∧ backOf q'.N q'.L q'.E = backOf q.N q.L q.E := by
  obtain ⟨k, hk, E', ok, e⟩ := every_such_event_is_had h q.E g
  have s := the_twin_returns_the_same eps heps T hT hk e q.N q.L q.hN q.hL
  exact ⟨⟨q.N, k * q.L, E', q.hN, Nat.mul_pos hk q.hL, fun F => (s F).trans_le (q.most F)⟩, ok, s, (e _ _).2⟩

include heps hT in
/-- **3. So is every change** -/
theorem every_such_change_is_had (h : SomeHolds A) (p : Change eps T) (g : LeavesAlone A p.E) :
    ∃ p' : Change eps T, ThereEv A p'.E ∧ ∀ F : Kept n, rho (endsKept p'.E F.1) = rho (endsKept p.E F.1) := by
  obtain ⟨k, hk, E', ok, e⟩ := every_such_event_is_had h p.E g
  have s := the_twin_returns_the_same eps heps T hT hk e p.N p.L p.hN p.hL
  let p' : Change eps T := ⟨p.N, k * p.L, E', p.hN, Nat.mul_pos hk p.hL, fun F => (s F).trans (p.all F)⟩
  refine ⟨p', ok, fun F => ?_⟩
  have a := (a_change_carries_states_on p'.N p'.L p'.hN p'.hL p'.E ((the_bills_say eps heps T hT p'.N p'.L p'.hN p'.hL p'.E).2.1 p'.all) F).2
  have b := (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all) F).2
  rw [a, b]; exact congrFun (congrArg _ (e _ _).1) _

include heps hT in
/-- **3. And every measurement,** answer by answer -/
theorem every_such_measurement_is_had (h : SomeHolds A) (M : Asked eps T) (g : ∀ o, LeavesAlone A (M.E o)) :
    ∃ (M' : Asked eps T) (c : M'.k = M.k), (∀ o, ThereEv A (M'.E o)) ∧ ∀ o, backOf M'.N M'.L (M'.E o) = backOf M.N M.L (M.E (Fin.cast c o)) := by
  classical
  obtain ⟨k, hk, a⟩ := one_number_for_all h ((List.finRange M.k).flatMap M.E) fun S hS => by obtain ⟨o, _, h⟩ := List.mem_flatMap.1 hS; exact g o S h
  have a' : ∀ o, ∀ S ∈ M.E o, ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum S := fun o S hS => a S (List.mem_flatMap.2 ⟨o, List.mem_finRange o, hS⟩)
  let f : ∀ _ : Fin M.k, List (List (RMove n)) → List (List (RMove n)) := fun o S => if hS : S ∈ M.E o then (a' o S hS).choose else []
  have hf : ∀ o S (hS : S ∈ M.E o), There A (f o S) ∧ runNum (f o S) = (k : ℂ) • runNum S := fun o S hS => by simp only [f, dif_pos hS]; exact (a' o S hS).choose_spec
  have e := fun o => times_over hk (M.E o) (f o) fun S hS => (hf o S hS).2
  exact ⟨⟨M.k, M.N, k * M.L, fun o => (M.E o).map (f o), M.hN, Nat.mul_pos hk M.hL, fun F =>
    (Finset.sum_congr rfl fun o _ => the_twin_returns_the_same eps heps T hT hk (e o) M.N M.L M.hN M.hL F).trans (M.all F)⟩, rfl,
    fun o S hS => by obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hS; exact (hf o Z hZ).1, fun o => (e o _ _).2⟩

include heps hT in
/-- **3. What rests is kept.** Every change of the context's own leaves every state with as much of it as before -/
theorem what_rests_is_kept (p : Change eps T) (own : ThereEv A p.E) {K : Matrix (Fin n) (Fin n) ℂ} (hK : Rests A K) (F : Kept n) :
    (K * rho (endsKept p.E F.1)).trace = amount K F := by
  have one := (the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all
  rw [(a_change_carries_states_on p.N p.L p.hN p.hL p.E one F).2, amount]
  have go : ∀ (E : Event n), LeavesAlone A E → ∀ R : Matrix (Fin n) (Fin n) ℂ, (K * (E.map fun S => conjBy (runNum S)).sum R).trace = (K * (R * (E.map fun S => (runNum S)ᴴ * runNum S).sum)).trace := fun E hE R => by
    induction E with
    | nil => simp
    | cons S E ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, Matrix.mul_add, trace_add, ih fun Z hZ => hE Z (by simp [hZ]), List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_add, trace_add]
      congr 1
      show (K * (runNum S * R * (runNum S)ᴴ)).trace = _
      have c := hE S (by simp) K hK
      calc (K * (runNum S * R * (runNum S)ᴴ)).trace = (K * runNum S * (R * (runNum S)ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (runNum S * (K * (R * (runNum S)ᴴ))).trace := by rw [← c, Matrix.mul_assoc]
        _ = (K * (R * (runNum S)ᴴ) * runNum S).trace := trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
  have l := own_events_leave_alone p.E own
  rw [actOf, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, go _ l, ← trace_smul, ← Matrix.mul_smul, ← Matrix.mul_smul]
  rw [show ((1 / (p.N * p.L ^ 2) : ℝ) : ℂ) • (p.E.map fun S => (runNum S)ᴴ * runNum S).sum = backOf p.N p.L p.E from rfl, one, Matrix.mul_one]

/-- **3. And every turn that a loop makes,** if the loop leaves alone what rests: a loop of the context's own makes it too -/
theorem every_such_turn_is_had (h : SomeHolds A) (L : ℕ) (S : List (List (RMove n))) (l : LoopNum L S) (g : GoesWithAll A (runNum S)) :
    ∃ L' S', There A S' ∧ LoopNum L' S' ∧ turnOf L' S' = turnOf L S := by
  obtain ⟨k, hk, S', ok, e⟩ := (had_exactly_when_it_goes_with_all_that_rests h S).2 g
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨k * L, S', ok, ⟨Nat.mul_pos hk l.1, ?_⟩, ?_⟩
  · rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, l.2, smul_smul]
    ext a b; simp; field_simp
  · rw [turnOf, turnOf, e]
    ext a b; simp; field_simp

/-- **4. Nothing rests but the numbers exactly when every merge is had.** This morning's one piece is just that -/
theorem one_piece_is_when_nothing_rests (h : SomeHolds A) : OnePiece A ↔ ∀ S : List (List (RMove n)), ∃ k : ℕ, 1 ≤ k ∧ ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum S := by
  constructor
  · intro op S
    refine (had_exactly_when_it_goes_with_all_that_rests h S).2 fun K hK => ?_
    obtain ⟨c, rfl⟩ := op K hK
    rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  · intro all K hK
    have full := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
    refine spanning_makes_one_piece full K fun w _ => ?_
    have := (had_exactly_when_it_goes_with_all_that_rests h [w]).1 (all [w]) K hK
    simpa [runNum] using this

end APFSib.AnyContext
