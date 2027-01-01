/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import NoTraces
import InTheLongRun
import OneDevice

/-!
**Three steps that the article took by hand.**
1. Where the shares go by one number, as in `one_number_and_one_experiment`, that number lies between nought and one (`number_between`). All that is used is that no share is below nought. It isn't above one, or the strip on the other side of the mirror would have less than nothing. It isn't below nought, or a strip with one moment beside many pairs that cancel would have less than nothing.
2. For that it's needed that nothing done to one of two systems is noticed at the other. If only the other strips of one system are spoken of, there can be two numbers (`one_system_alone`): one for the runs whose total is two squares added, and one for all others.
3. In a series of answers, let each row of answers have come so often in the long run, counted from every place. Then these numbers have the four properties that `OneDevice` needs (`a_series`). So the two tests can be said of the series itself (`one_device_again_and_again`).
-/
set_option autoImplicit false
open Matrix Complex Filter Topology

namespace Minimal.Stages.Own.Two.Traces
open Simple (turn val)
open Minimal.Stages.Own.Two.Drift
open Minimal.Stages.Own.Two.Nearly (SameRun)
open Minimal.Stages.Own.Two.Back (partly)
open Minimal.Stages.Own.Two.Order (among among_at among_not)
variable {n : ℕ}

/-! ## 1. The number lies between nought and one -/

/-- `k` pairs that cancel -/
def cancelling (k : ℕ) : List (Bool × Bool) := (List.replicate k Drift.pair).flatten
theorem cancelling_none (k : ℕ) : comesTo (cancelling k) = 0 := by
  have cp : comesTo Drift.pair = 0 := amt_zero.1 amt_pair
  induction k with
  | zero => simp [cancelling, comesTo]
  | succ k ih => unfold cancelling at *; rw [List.replicate_succ, List.flatten_cons, comesTo_two, cp, ih, add_zero]
theorem cancelling_long (k : ℕ) : (cancelling k).length = 2 * k := by
  unfold cancelling; simp [Drift.pair, mul_comm]

/-- one moment at the first strip, and `k` pairs that cancel at the second -/
def oneBeside (k : ℕ) : Runs 2 := ![[(true, true)], cancelling k]
theorem oneBeside_left (k : ℕ) : NotAll (oneBeside k) := ⟨0, by simp [oneBeside, comesTo, val, Complex.ext_iff]⟩
theorem oneBeside_share (u : ℝ) (k : ℕ) : partly u (oneBeside k) 0 = (1 - u) / (1 + 2 * k) + u := by
  have one : normSq (comesTo [(true, true)]) ≠ 0 := by simp [comesTo, val, normSq_apply]
  have b : balls (oneBeside k) 0 = 1 / (1 + 2 * k) := by
    unfold balls; rw [Fin.sum_univ_two]; simp only [oneBeside, cons_val_zero, cons_val_one, cancelling_long]; simp
  have q : shares (oneBeside k) 0 = 1 := by
    unfold shares; rw [Fin.sum_univ_two]; simp only [oneBeside, cons_val_zero, cons_val_one, cancelling_none, map_zero, add_zero]; exact div_self one
  unfold partly; rw [b, q]; ring

/-- **The number lies between nought and one.** Shares that are never below nought, counted among the times that it's found, the same under other names, and with no trace at the other of what's done to one of two, go by one number, and it isn't below nought or above one -/
theorem number_between {s : ∀ n, Runs n → Fin n → ℝ} (pos : ∀ n (x : Runs n), NotAll x → ∀ c, 0 ≤ s n x c) (one : One s) (same : SameRun s) (apart : Apart s) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (∀ n (x : Runs n), NotAll x → s n x = partly u x) ∧ ∀ m (d e : Fin m), d ≠ e → s m (Nearly.thereAndBack d e) d = (1 + u) / 2 := by
  obtain ⟨u, all, mirror, -⟩ := one_number_and_one_experiment one same apart
  refine ⟨u, ?_, ?_, all, mirror⟩
  · by_contra neg
    push Not at neg
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-2 * u))
    have p := pos 2 _ (oneBeside_left k) 0
    rw [all 2 _ (oneBeside_left k), oneBeside_share] at p
    have k0 : (0 : ℝ) < 1 + 2 * k := by positivity
    rw [div_lt_iff₀ (by linarith)] at hk
    have := mul_nonneg p k0.le
    rw [add_mul, div_mul_cancel₀ _ k0.ne'] at this
    nlinarith
  · have t := one 2 _ (Nearly.back_left (0 : Fin 2) 1)
    rw [Fin.sum_univ_two, mirror 2 0 1 (by decide)] at t
    have := pos 2 _ (Nearly.back_left (0 : Fin 2) 1) 1
    linarith

/-! ## 2. Why it has to be said of two systems -/

open Minimal.Stages.Own.Plain (TwoAt two_at_iff)

/-- half the squares, all strips together -/
def total (x : Runs n) : ℕ := ∑ s, Plain.size (x s)
theorem total_among {N : ℕ} (e : Fin n ↪ Fin N) (x : Runs n) : total (among e x) = total x := by
  have : ∑ i ∈ Finset.univ.map e, Plain.size (among e x i) = ∑ i, Plain.size (among e x i) := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    rw [among_not e x fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩), Plain.size_none]
  unfold total; rw [← this, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ => by rw [among_at]
/-- what is done without loss, and leaves a strip, doesn't change whether the total is two squares added -/
theorem total_kind {F : List (Doing n)} {c : Fin n} (lost : NothingLost F) (hc : LeftAlone F c) (x : Runs n) : TwoAt (total (allOf F x)) ↔ TwoAt (total x) := by
  obtain ⟨N, N0, hN⟩ := lost
  have own : ∀ y : Runs n, Plain.size (allOf F y c) = N * Plain.size (y c) := fun y => by
    have := its_own hc hN y; rw [Plain.size_is, Plain.size_is] at this; exact_mod_cast (show (Plain.size (allOf F y c) : ℝ) = N * Plain.size (y c) by linarith)
  have all : total (allOf F x) = N * total x := by
    have := whole hN x; simp only [Plain.size_is, ← Finset.mul_sum] at this
    unfold total; exact_mod_cast (show ∑ s, (Plain.size (allOf F x s) : ℝ) = N * ∑ s, (Plain.size (x s) : ℝ) by linarith)
  have tN : Plain.Two N := by
    have := Plain.size_two (allOf F (fun _ => [(true, true)]) c)
    rwa [own, show Plain.size [(true, true)] = 1 by simp [Plain.size], mul_one] at this
  rw [all]; exact two_at_iff N0.ne' tN

open Classical in
/-- **two numbers:** one for the runs whose total is two squares added, and one for the others -/
noncomputable def byKind (u v : ℝ) (x : Runs n) : Fin n → ℝ := partly (if TwoAt (total x) then u else v) x

/-- three strips with one moment each, and a pair that cancels at a fourth -/
def threeBeside : Runs 4 := ![[(true, true)], [(true, true)], [(true, true)], Drift.pair]
theorem threeBeside_left : NotAll threeBeside := ⟨0, by simp [threeBeside, comesTo, val, Complex.ext_iff]⟩
theorem threeBeside_share (u : ℝ) : partly u threeBeside 0 = (1 - u) / 5 + u / 3 := by
  have cp : comesTo Drift.pair = 0 := amt_zero.1 amt_pair
  have b : balls threeBeside 0 = 1 / 5 := by
    unfold balls; rw [Fin.sum_univ_four]; simp [threeBeside, Drift.pair]
  have q : shares threeBeside 0 = 1 / 3 := by
    unfold shares; rw [Fin.sum_univ_four]
    simp only [threeBeside, show (![[(true, true)], [(true, true)], [(true, true)], Drift.pair] : Runs 4) 3 = Drift.pair from rfl, cp, cons_val_zero, cons_val_one, cons_val]
    simp [comesTo, val, normSq_apply]; norm_num
  unfold partly; rw [b, q]; ring
theorem threeBeside_kind : ¬ TwoAt (total threeBeside) := fun h => by
  have t : total threeBeside = 3 := by unfold total; rw [Fin.sum_univ_four]; decide
  rw [t] at h; have := Plain.two_at_odd h (by norm_num); omega
theorem oneBeside_kind : TwoAt (total (oneBeside 1)) := by
  have t : total (oneBeside 1) = 1 := by unfold total; rw [Fin.sum_univ_two]; decide
  rw [t]; exact ⟨1, one_ne_zero, ⟨1, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩⟩

/-- **For one system alone there are two numbers.** The first, the second and the fourth of the conditions let the runs whose total is two squares added go by one number, and all others by another. So one experiment would not speak for all runs. The sentence about two systems shuts that out -/
theorem one_system_alone {u v : ℝ} (uv : u ≠ v) : One (fun n => byKind (n := n) u v) ∧ SameRun (fun n => byKind (n := n) u v) ∧ Elsewhere (fun n => byKind (n := n) u v) ∧
    (¬ ∃ w : ℝ, ∀ n (x : Runs n), NotAll x → byKind u v x = partly w x) ∧ ¬ Apart (fun n => byKind (n := n) u v) := by
  classical
  have one : One (fun n => byKind (n := n) u v) := fun n x x0 => (each_number _).1 n x x0
  have same : SameRun (fun n => byKind (n := n) u v) := fun {n N} e x x0 c => by
    simp only [byKind, total_among]; exact (each_number _).2.1 e x x0 c
  have two : ¬ ∃ w : ℝ, ∀ n (x : Runs n), NotAll x → byKind u v x = partly w x := fun ⟨w, h⟩ => by
    have a := congrFun (h 2 _ (oneBeside_left 1)) 0
    have b := congrFun (h 4 _ threeBeside_left) 0
    rw [byKind, if_pos oneBeside_kind, oneBeside_share, oneBeside_share] at a
    rw [byKind, if_neg threeBeside_kind, threeBeside_share, threeBeside_share] at b
    norm_num at a
    exact uv (by linarith)
  refine ⟨one, same, fun n F c lost hc x x0 => ?_, two, fun apart => ?_⟩
  · simp only [byKind, total_kind lost hc x]; exact (each_number _).2.2.1 n F c lost hc x x0
  · obtain ⟨w, all, -⟩ := one_number_and_one_experiment one same apart
    exact two ⟨w, all⟩

/-! ## 3. The rows of answers in a series -/

open Minimal.Stages.Own.Two.Often (far far_mem far_sum)
variable {α : Type} [Fintype α] [DecidableEq α]

/-- the answers `w` come one after another, from the place `j` on -/
def comesAt (r : ℕ → α) : List α → ℕ → Prop
  | [], _ => True
  | a :: w, j => r j = a ∧ comesAt r w (j + 1)

omit [Fintype α] [DecidableEq α] in
theorem comesAt_last (r : ℕ → α) (w : List α) (b : α) : ∀ j, comesAt r (w ++ [b]) j ↔ comesAt r w j ∧ r (j + w.length) = b := by
  induction w with
  | nil => intro j; simp [comesAt]
  | cons a w ih => intro j; simp only [List.cons_append, comesAt, ih, List.length_cons, and_assoc, show j + 1 + w.length = j + (w.length + 1) by ring]

/-- to begin one place later changes the count by one at most -/
theorem one_later (P : ℕ → Prop) (M : ℕ) : |far (fun j => P (j + 1)) M - far P M| ≤ 1 / M := by
  classical
  have e : (((Finset.range M).filter fun j => P (j + 1)).card : ℝ) - ((Finset.range M).filter P).card = (if P M then 1 else 0) - (if P 0 then 1 else 0) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have a := Finset.sum_range_succ (fun j => if P j then (1 : ℝ) else 0) M
    have b := Finset.sum_range_succ' (fun j => if P j then (1 : ℝ) else 0) M
    linarith
  unfold far
  rw [← sub_div, e, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  split_ifs <;> norm_num

omit [DecidableEq α] in
/-- **how often the rows of answers come in a series,** where that settles for each of them, has the four properties -/
theorem a_series {r : ℕ → α} {p : List α → ℝ} (settles : ∀ w, Tendsto (far (comesAt r w)) atTop (𝓝 (p w))) : OneDevice.Series p where
  nonneg w := ge_of_tendsto' (settles w) fun M => (far_mem _ M).1
  all := by
    refine tendsto_nhds_unique (settles []) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with M hM
    classical
    unfold far; rw [Finset.filter_true_of_mem (p := comesAt r []) fun _ _ => trivial, Finset.card_range]; exact (div_self (by exact_mod_cast hM.ne')).symm
  first w := by
    have a : ∀ M, far (fun j => comesAt r w (j + 1)) M = ∑ b, far (comesAt r (b :: w)) M := fun M =>
      far_sum (Q := fun b => comesAt r (b :: w)) (fun j => by simp [comesAt]) (fun j k k' h h' => h.1.symm.trans h'.1) M
    have b := tendsto_finsetSum (Finset.univ : Finset α) fun b _ => settles (b :: w)
    have d : Tendsto (fun M => far (fun j => comesAt r w (j + 1)) M - far (comesAt r w) M) atTop (𝓝 0) :=
      squeeze_zero_norm (fun M => by simpa using one_later (comesAt r w) M) tendsto_one_div_atTop_nhds_zero_nat
    have c := (b.congr fun M => (a M).symm).sub (settles w)
    exact sub_eq_zero.1 (tendsto_nhds_unique c d)
  last w := by
    have a : ∀ M, far (comesAt r w) M = ∑ b, far (comesAt r (w ++ [b])) M := fun M =>
      far_sum (Q := fun b => comesAt r (w ++ [b])) (fun j => by simp [comesAt_last]) (fun j k k' h h' => ((comesAt_last r w k j).1 h).2.symm.trans ((comesAt_last r w k' j).1 h').2) M
    exact tendsto_nhds_unique ((tendsto_finsetSum (Finset.univ : Finset α) fun b _ => settles (w ++ [b])).congr fun M => (a M).symm) (settles w)

/-- **One device, used again and again.** Let each row of answers have come so often in the long run. Then every row comes as often as the shares, multiplied, if two answers that come one after the other may be exchanged, whatever comes later, and no answer is followed by itself more often than its share says, and only then -/
theorem one_device_again_and_again {r : ℕ → α} {p : List α → ℝ} (settles : ∀ w, Tendsto (far (comesAt r w)) atTop (𝓝 (p w))) :
    ((∀ a b w, p (a :: b :: w) = p (b :: a :: w)) ∧ ∀ a, p [a, a] ≤ p [a] ^ 2) ↔ ∀ w, p w = (w.map fun a => p [a]).prod :=
  OneDevice.each_by_itself (a_series settles)

end Minimal.Stages.Own.Two.Traces
#print axioms Minimal.Stages.Own.Two.Traces.number_between
#print axioms Minimal.Stages.Own.Two.Traces.one_system_alone
#print axioms Minimal.Stages.Own.Two.Traces.a_series
#print axioms Minimal.Stages.Own.Two.Traces.one_device_again_and_again
