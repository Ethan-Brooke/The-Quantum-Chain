/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneCase

/-!
**What follows when jointness stops at pairs for how often an answer comes, too.**
That jointness stops at pairs is here said of how often an answer comes, and not only of what things cost.
The pairs are put in here (`pairs`). They are not derived.
1. Then a run in which nothing happened gives no answer, and if nothing tells whether a strip has gone round once more, two that cancel can be left out anywhere (`once_round_more`).
2. How much one round more would change an answer is a fixed number and so much for each moment there has been. So an answer that breaks the rule counts (`it_would_count`).
3. The weights need no fair apparatus (`the_weights`). Let a question find in which group the occupant is. Say that it is right about a strip that has one moment and no other. Then every group comes as often as its share of the squares, for every run.
4. None of what is put in can be left out (`a_thumb_on_the_scale`, `if_moments_are_counted`, `if_one_strip_counts_for_more`).
5. For runs up to any length one likes there is a device with finitely many conditions that answers just so often (`a_device_for_it`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- a strip goes once round by itself -/
def round (a : Fin n) : List (Place n) := two (a, (true, true)) ++ two (a, turn (true, true))

/-- the pairs rule -/
def InPairs (ν : List (Place n) → ℝ) : Prop := ∀ A B C : List (Place n), ν (A ++ B ++ C) + ν A + ν B + ν C = ν (A ++ B) + ν (A ++ C) + ν (B ++ C)
/-- **nothing keeps time with the run:** neither is the order of its signals told, nor whether a strip has gone round once more -/
structure NoTime (ν : List (Place n) → ℝ) : Prop where
  order : ∀ F G : List (Place n), (signals F).Perm (signals G) → ν F = ν G
  more : ∀ (a : Fin n) (F : List (Place n)), ν (F ++ round a) = ν F

theorem signals_perm {F G : List (Place n)} (h : F.Perm G) : (signals F).Perm (signals G) := h.flatMap_right _

/-! ## 1. Two that cancel can be left out -/

/-- where nothing has happened no answer comes: the pairs say so -/
theorem nothing_nothing {ν : List (Place n) → ℝ} (p : InPairs ν) : ν [] = 0 := by have := p [] [] []; simp only [List.append_nil] at this; linarith

/-- **Nothing tells whether a strip has gone round once more. So nothing tells of any two that cancel.** It takes the pairs, and that the outputs act one at a time -/
theorem once_round_more {ν : List (Place n) → ℝ} (p : InPairs ν) (h : NoTime ν) (F : List (Place n)) (m : Place n) : ν (F ++ two m) = ν F := by
  have twice : ∀ F : List (Place n), ν (F ++ two m ++ two m) = ν F := fun F => by
    rw [← h.more m.1 F]
    refine h.order _ _ ?_
    rw [round, List.append_assoc, signals_two, signals_two, signals_two, signals_two]
    exact ((same_four m.1 m.2 _).append (same_four m.1 m.2 _)).append_left _
  have z := nothing_nothing p
  have a := p F (two m) (two m)
  have b := p (two m) (two m) (two m)
  have c : ν (two m ++ two m) = 0 := (twice []).trans z
  rw [twice F, c] at a; rw [twice (two m), c] at b
  linarith

/-! ## 2. An answer that breaks the rule counts -/

/-- **How much one round more changes an answer** is a fixed number and so much for each moment that each strip has had. It takes the pairs, that the order of the signals isn't told, and that turning all alike changes nothing -/
theorem it_would_count {ν : List (Place n) → ℝ} (p : InPairs ν) (order : ∀ F G : List (Place n), (signals F).Perm (signals G) → ν F = ν G) (relational : ∀ F : List (Place n), ν (allOn F) = ν F) (a : Fin n) :
    ∃ (r : ℝ) (k : Fin n → ℝ), ∀ F : List (Place n), ν (F ++ round a) = ν F + r + ∑ s, k s * often s F := by
  let b : List (Place n) → ℝ := fun F => ν (F ++ round a) - ν F - ν (round a)
  have z := nothing_nothing p
  have add : ∀ F G, b (F ++ G) = b F + b G := fun F G => by have := p F G (round a); simp only [b]; linarith
  have on : ∀ s x, b [(s, turn x)] = b [(s, x)] := fun s x => by
    have e : ν ([(s, turn x)] ++ round a) = ν ([(s, x)] ++ round a) := by
      rw [← relational ([(s, x)] ++ round a)]
      refine order _ _ (signals_perm ?_)
      have four : ∀ x : Bool × Bool, turn (turn (turn (turn x))) = x := by decide
      simp only [round, two, allOn, List.map_append, List.map_cons, List.map_nil, four, List.cons_append, List.nil_append]
      refine List.Perm.cons _ ?_
      refine (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _, _])).trans ?_
      simp only [List.cons_append, List.nil_append]
      exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _) |>.trans (by
        refine List.perm_iff_count.2 fun y => ?_
        simp only [List.count_cons, List.count_nil])
    have e' : ν [(s, turn x)] = ν [(s, x)] := (relational [(s, x)])
    simp only [b, e, e']
  have all : ∀ s x, b [(s, x)] = b [(s, (true, true))] := fun s x => by
    rcases x with ⟨p, q⟩
    have h1 := on s (true, true); have h2 := on s (false, true); have h3 := on s (false, false)
    simp only [turn, Bool.not_true, Bool.not_false] at h1 h2 h3
    cases p <;> cases q <;> simp_all
  refine ⟨ν (round a), fun s => b [(s, (true, true))], fun F => ?_⟩
  have sum : b F = ∑ s, b [(s, (true, true))] * often s F := by
    induction F with
    | nil => simp [b, often, z]
    | cons m F ih =>
      rw [← List.singleton_append, add, ih, all m.1 m.2]
      have : ∀ s, (often s ([m] ++ F) : ℝ) = (if m.1 = s then 1 else 0) + often s F := fun s => by
        by_cases e : m.1 = s <;> simp [often, List.countP_cons, e, add_comm]
      simp only [this, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← sum]; simp only [b]; ring

/-! ## 3. The weights, with no fair apparatus -/

/-- what of a run is in one group of strips -/
def inGroup {O : Type} [DecidableEq O] (g : Fin n → O) (o : O) (F : List (Place n)) : List (Place n) := F.filter fun m => g m.1 = o

theorem comes_inGroup {O : Type} [DecidableEq O] (g : Fin n → O) (o : O) (F : List (Place n)) (s : Fin n) : comes (inGroup g o F) s = if g s = o then comes F s else 0 := by
  induction F with
  | nil => simp [inGroup, comes_nil]
  | cons m F ih =>
    unfold inGroup at ih ⊢
    by_cases h : g m.1 = o
    · rw [List.filter_cons_of_pos (by simpa using h), comes_cons, comes_cons, Pi.add_apply, Pi.add_apply, ih]
      by_cases e : s = m.1
      · subst e; simp [h]
      · by_cases k : g s = o <;> simp [k, Pi.single_eq_of_ne e]
    · rw [List.filter_cons_of_neg (by simpa using h), comes_cons, Pi.add_apply, ih]
      by_cases e : s = m.1
      · subst e; simp [h]
      · simp [Pi.single_eq_of_ne e]

/-- what an answer never finds alone it doesn't notice among others -/
theorem not_noticed {ν : List (Place n) → ℝ} (p : InPairs ν) (perm : ∀ F G : List (Place n), F.Perm G → ν F = ν G) (cancel : ∀ (F : List (Place n)) (m : Place n), ν (F ++ two m) = ν F) (least : ∀ F, 0 ≤ ν F)
    (s : Fin n) (never : ∀ x, ν [(s, x)] = 0) (F : List (Place n)) (x : Bool × Bool) : ν (F ++ [(s, x)]) = ν F := by
  have z := nothing_nothing p
  have t : ∀ m, ν (two m) = 0 := fun m => by simpa [z] using cancel [] m
  have dbl : ∀ x, ν [(s, x), (s, x)] = 0 := fun x => by
    have a := p [(s, x)] [(s, x)] [(s, turn (turn x))]
    have c : ν ([(s, x)] ++ [(s, x)] ++ [(s, turn (turn x))]) = ν [(s, x)] := cancel [(s, x)] (s, x)
    have c' : ν ([(s, x)] ++ [(s, turn (turn x))]) = 0 := t (s, x)
    rw [c, c', never, never] at a; simp only [List.singleton_append] at a; linarith
  have rep : ∀ x (k : ℕ), ν (List.replicate k (s, x)) = 0 ∧ ν (List.replicate (k + 1) (s, x)) = 0 := fun x k => by
    induction k with
    | zero => exact ⟨z, by simpa using never x⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have a := p (List.replicate k (s, x)) [(s, x)] [(s, x)]
      have e1 : List.replicate k (s, x) ++ [(s, x)] = List.replicate (k + 1) (s, x) := (List.replicate_succ' ..).symm
      have e2 : List.replicate (k + 1) (s, x) ++ [(s, x)] = List.replicate (k + 1 + 1) (s, x) := (List.replicate_succ' ..).symm
      rw [e1, e2, ih.1, ih.2, never] at a; have := dbl x; simp only [List.singleton_append] at a; linarith
  have grow : ∀ x (k : ℕ), ν (F ++ List.replicate k (s, x)) = ν F + k * (ν (F ++ [(s, x)]) - ν F) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := p F (List.replicate k (s, x)) [(s, x)]
      have e1 : List.replicate k (s, x) ++ [(s, x)] = List.replicate (k + 1) (s, x) := (List.replicate_succ' ..).symm
      rw [List.append_assoc, e1, ih, (rep x k).1, (rep x k).2, never] at a; push_cast; linarith
  have up : ∀ x, ν F ≤ ν (F ++ [(s, x)]) := fun x => by
    by_contra l; rw [not_le] at l
    obtain ⟨k, hk⟩ := exists_nat_gt (ν F / (ν F - ν (F ++ [(s, x)])))
    rw [div_lt_iff₀ (by linarith)] at hk
    have := least (F ++ List.replicate k (s, x)); rw [grow] at this; nlinarith
  have a := p F [(s, x)] [(s, turn (turn x))]
  have c : ν (F ++ [(s, x)] ++ [(s, turn (turn x))]) = ν F := by rw [List.append_assoc]; exact cancel F (s, x)
  have c' : ν ([(s, x)] ++ [(s, turn (turn x))]) = 0 := t (s, x)
  rw [c, c', never, never] at a
  have := up x; have := up (turn (turn x)); linarith

/-- some strips a step on -/
theorem step_some {ν : List (Place n) → ℝ} (stepped : ∀ s F, ν (oneOn s F) = ν F) (L : List (Fin n)) (h : L.Nodup) (F : List (Place n)) : ν (F.map fun m => if m.1 ∈ L then (m.1, turn m.2) else m) = ν F := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [← ih (List.nodup_cons.1 h).2, ← stepped s (F.map fun m => if m.1 ∈ L then (m.1, turn m.2) else m)]
    congr 1
    rw [oneOn, List.map_map]
    refine List.map_congr_left fun m _ => ?_
    have ns := (List.nodup_cons.1 h).1
    by_cases e : m.1 = s
    · have : m.1 ∉ L := e ▸ ns
      simp [e, ns]
    · by_cases q : m.1 ∈ L <;> simp [e, q]

/-- **How much there is in all is the squares added up,** once it goes in pairs, nothing keeps time with the run, and neither a step of one strip nor an exchange of two makes a difference to it -/
theorem in_all {T : List (Place n) → ℝ} (p : InPairs T) (h : NoTime T) (least : ∀ F, 0 ≤ T F) (stepped : ∀ s F, T (oneOn s F) = T F) (exchanged : ∀ s t F, T (swapped s t F) = T F) :
    ∃ c : ℝ, ∀ F, T F = c * ∑ s, normSq (comes F s) := by
  have rel : ∀ F, T (allOn F) = T F := fun F => by
    rw [← step_some stepped (List.finRange n) (List.nodup_finRange n) F]; congr 1; simp [allOn]
  let Q : Question n Unit := ⟨fun _ => ⟨⟨T, fun F G q => h.order _ _ (signals_perm q), fun A B C => by rw [p, nothing_nothing p, add_zero], fun F s x => once_round_more p h F (s, x), rel, nothing_nothing p⟩, least⟩,
    fun s F => by simpa using stepped s F, fun s t F => by simpa using exchanged s t F⟩
  obtain ⟨B, ⟨c, hc⟩, hB⟩ := Q.quantum_theorys_form
  refine ⟨c, fun F => (hB () F).trans ?_⟩
  have : (B ())ᴴ * B () = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by simpa using hc
  rw [this, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun s _ => ?_
  simp [normSq_apply, Complex.mul_re]

/-- **The weights, with no fair apparatus.** A question finds in which group of strips the occupant is. Put in: how often an answer comes goes in pairs; nothing keeps time with the run; how often any answer comes at all isn't changed by a step of one strip or an exchange of two;
and for a strip that has one moment, and no other strip any, no wrong group is ever named. Then each group comes as often as the squares in it say, for every run -/
theorem the_weights {O : Type} [Fintype O] [DecidableEq O] (g : Fin n → O) (ν : O → List (Place n) → ℝ) (pairs : ∀ o, InPairs (ν o)) (time : ∀ o, NoTime (ν o)) (least : ∀ o F, 0 ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F)
    (right : ∀ o s x, g s ≠ o → ν o [(s, x)] = 0) :
    (∃ c : ℝ, ∀ o F, ν o F = c * ∑ s with g s = o, normSq (comes F s)) ∧
    ∀ F, ∑ o, ν o F ≠ 0 → ∀ o, ν o F / ∑ o, ν o F = (∑ s with g s = o, normSq (comes F s)) / ∑ s, normSq (comes F s) := by
  have perm : ∀ o (F G : List (Place n)), F.Perm G → ν o F = ν o G := fun o F G q => (time o).order _ _ (signals_perm q)
  have only : ∀ o (F H : List (Place n)), ν o (F ++ H) = ν o (inGroup g o F ++ H) := fun o F => by
    induction F with
    | nil => intro H; rfl
    | cons m F ih =>
      intro H
      by_cases e : g m.1 = o
      · rw [show inGroup g o (m :: F) = m :: inGroup g o F by simp [inGroup, e], perm o (m :: F ++ H) (F ++ (m :: H)) List.perm_middle.symm, ih, perm o (m :: inGroup g o F ++ H) (inGroup g o F ++ (m :: H)) List.perm_middle.symm]
      · rw [show inGroup g o (m :: F) = inGroup g o F by simp [inGroup, e], ← ih, perm o (m :: F ++ H) (F ++ H ++ [m]) (List.perm_append_comm (l₁ := [m]) (l₂ := F ++ H))]
        exact not_noticed (pairs o) (perm o) (fun F m => once_round_more (pairs o) (time o) F m) (least o) m.1 (fun x => right o m.1 x e) (F ++ H) m.2
  have only' : ∀ o F, ν o F = ν o (inGroup g o F) := fun o F => by simpa using only o F []
  obtain ⟨c, hc⟩ := in_all (T := fun F => ∑ o, ν o F)
    (fun A B C => by simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => pairs o A B C)
    ⟨fun F G q => Finset.sum_congr rfl fun o _ => (time o).order F G q, fun a F => Finset.sum_congr rfl fun o _ => (time o).more a F⟩
    (fun F => Finset.sum_nonneg fun o _ => least o F) stepped exchanged
  have key : ∀ o F, ν o F = c * ∑ s with g s = o, normSq (comes F s) := fun o F => by
    have t := hc (inGroup g o F); beta_reduce at t
    have others : ∀ o', o' ≠ o → ν o' (inGroup g o F) = 0 := fun o' ne => by
      rw [only' o', show inGroup g o' (inGroup g o F) = [] by
        simp only [inGroup, List.filter_filter, List.filter_eq_nil_iff]; intro m _; simp; intro q q'; exact ne (q.symm.trans q'), nothing_nothing (pairs o')]
    rw [Finset.sum_eq_single o (fun o' _ ne => others o' ne) (by simp)] at t
    rw [only' o F, t, Finset.sum_filter]
    congr 1; exact Finset.sum_congr rfl fun s _ => by rw [comes_inGroup]; by_cases e : g s = o <;> simp [e]
  refine ⟨⟨c, key⟩, fun F ne o => ?_⟩
  have t := hc F; beta_reduce at t
  rw [t] at ne ⊢; rw [key o F, mul_div_mul_left _ _ (left_ne_zero_of_mul ne)]

/-! ## 4. None of it can be left out -/

theorem order_perm {ν : List (Place n) → ℝ} (h : ∀ F G : List (Place n), comes F = comes G → (∀ a, often a F = often a G) → ν F = ν G) (F G : List (Place n)) (p : (signals F).Perm (signals G)) : ν F = ν G :=
  h F G ((what_the_signals_tell F G).1 p).1 ((what_the_signals_tell F G).1 p).2
theorem comes_round (F : List (Place n)) (a : Fin n) : comes (F ++ round a) = comes F := by rw [round, comes_two, comes_two, two_cancel, two_cancel]; simp
theorem often_two (b : Fin n) (F G : List (Place n)) : often b (F ++ G) = often b F + often b G := List.countP_append
theorem squares_stepped (s : Fin n) (F : List (Place n)) (r : Fin n) : normSq (comes (oneOn s F) r) = normSq (comes F r) := by rw [comes_oneOn]; split_ifs <;> simp
theorem squares_pairs (s : Fin n) : InPairs fun F : List (Place n) => normSq (comes F s) := fun A B C => by
  simp only [comes_two, Pi.add_apply, normSq_apply, add_re, add_im]; ring

/-- one moment at each of two strips -/
def oneEach : List (Place 2) := [(0, (true, true)), (1, (true, true))]
theorem oneEach_comes (s : Fin 2) : normSq (comes oneEach s) = 2 := by
  fin_cases s <;> simp [oneEach, comes_cons, comes_nil, val, normSq_apply] <;> norm_num

open Classical in
/-- **The pairs can't be left out.** A device with a thumb on the scale: it names the first strip whenever there is anything there. It keeps all the rest, and is right about each strip alone. Even how often any answer comes at all goes in pairs. For one moment at each it names the first every time, and the weights say half -/
theorem a_thumb_on_the_scale : ∃ ν : Fin 2 → List (Place 2) → ℝ, InPairs (fun F => ∑ o, ν o F) ∧ (∀ o, NoTime (ν o)) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
    (∀ o s x, s ≠ o → ν o [(s, x)] = 0) ∧ ν 0 oneEach / ∑ o, ν o oneEach = 1 := by
  let T : List (Place 2) → ℝ := fun F => ∑ s, normSq (comes F s)
  have nn : ∀ F, 0 ≤ T F := fun F => Finset.sum_nonneg fun s _ => normSq_nonneg _
  let ν : Fin 2 → List (Place 2) → ℝ := fun o F => if o = 0 then (if comes F 0 = 0 then 0 else T F) else (if comes F 0 = 0 then T F else 0)
  have tot : ∀ F, ∑ o, ν o F = T F := fun F => by simp only [ν, Fin.sum_univ_two]; by_cases h : comes F 0 = 0 <;> simp [h]
  have dep : ∀ o F G, comes F = comes G → ν o F = ν o G := fun o F G h => by simp only [ν, T, h]
  refine ⟨ν, fun A B C => ?_, fun o => ⟨order_perm fun F G h _ => dep o F G h, fun a F => dep o _ _ (comes_round F a)⟩, fun o F => ?_, fun s F => ?_, fun s t F => ?_, fun o s x h => ?_, ?_⟩
  · simp only [tot, T, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => squares_pairs s A B C
  · simp only [ν]; split_ifs <;> first | exact le_refl _ | exact nn F
  · rw [tot, tot]; exact Finset.sum_congr rfl fun r _ => squares_stepped s F r
  · rw [tot, tot]; simp only [T, comes_swapped]; exact Equiv.sum_comp (Equiv.swap s t) fun r => normSq (comes F r)
  · have v : val x ≠ 0 := by rcases x with ⟨p, q⟩; cases p <;> cases q <;> simp [val, Complex.ext_iff]
    fin_cases o <;> fin_cases s <;> simp_all [ν, comes_cons, comes_nil]
  · rw [tot]
    have : comes oneEach 0 ≠ 0 := fun h => by have := oneEach_comes 0; rw [h] at this; norm_num at this
    have p : T oneEach = 4 := by simp only [T, oneEach_comes]; norm_num
    simp only [ν, if_true, if_neg this, p]; norm_num

/-- **Nor that nothing keeps time with the run.** Count the moments of each strip, and take the squares of those numbers. That keeps the pairs and all the rest, and is right about each strip alone. Let the first strip have gone once round more: it is named in 25 cases of 26, and the weights still say half -/
theorem if_moments_are_counted : ∃ ν : Fin 2 → List (Place 2) → ℝ, (∀ o, InPairs (ν o)) ∧ (∀ o F G, (signals F).Perm (signals G) → ν o F = ν o G) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
    (∀ o s x, s ≠ o → ν o [(s, x)] = 0) ∧ ν 0 (oneEach ++ round 0) / ∑ o, ν o (oneEach ++ round 0) = 25 / 26 ∧ comes (oneEach ++ round 0) = comes oneEach := by
  refine ⟨fun o F => (often o F : ℝ) ^ 2, fun o A B C => ?_, fun o => order_perm fun F G _ h => by simp only [h o], fun o F => sq_nonneg _, fun s F => ?_, fun s t F => ?_, fun o s x h => ?_, ?_, comes_round _ _⟩
  · simp only [often_two]; push_cast; ring
  · refine Finset.sum_congr rfl fun o _ => ?_
    have : often o (oneOn s F) = often o F := by
      rw [often, oneOn, List.countP_map]; refine List.countP_congr fun m _ => ?_
      by_cases e : m.1 = s <;> simp [e]
    beta_reduce; rw [this]
  · have : ∀ o, often o (swapped s t F) = often (Equiv.swap s t o) F := fun o => by
      rw [often, swapped, List.countP_map]; refine List.countP_congr fun m _ => ?_
      simp [Equiv.swap_apply_eq_iff]
    simp only [this]; exact Equiv.sum_comp (Equiv.swap s t) fun r => (often r F : ℝ) ^ 2
  · simp [often, h]
  · have a : often (0 : Fin 2) (oneEach ++ round 0) = 5 := by decide
    have b : often (1 : Fin 2) (oneEach ++ round 0) = 1 := by decide
    beta_reduce; rw [Fin.sum_univ_two, a, b]; norm_num

/-- **Nor that a step or an exchange makes no difference to how often any answer comes.** Let the second strip count twice. All the rest is kept, and for one moment at each the first is named in one case of three -/
theorem if_one_strip_counts_for_more : ∃ ν : Fin 2 → List (Place 2) → ℝ, (∀ o, InPairs (ν o)) ∧ (∀ o, NoTime (ν o)) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧
    (∀ o s x, s ≠ o → ν o [(s, x)] = 0) ∧ ν 0 oneEach / ∑ o, ν o oneEach = 1 / 3 := by
  refine ⟨fun o F => (o.val + 1 : ℝ) * normSq (comes F o), fun o A B C => ?_, fun o => ⟨order_perm fun F G h _ => by simp only [h], fun a F => by simp only [comes_round]⟩, fun o F => mul_nonneg (by positivity) (normSq_nonneg _), fun s F => ?_, fun o s x h => ?_, ?_⟩
  · have := squares_pairs o A B C; beta_reduce at this ⊢; linear_combination (o.val + 1 : ℝ) * this
  · exact Finset.sum_congr rfl fun o _ => by beta_reduce; rw [squares_stepped]
  · simp [comes_cons, comes_nil, Pi.single_eq_of_ne (Ne.symm h)]
  · simp only [Fin.sum_univ_two, oneEach_comes]; norm_num

/-! ## 5. A device for it -/

/-- it goes on by one for a marked output and back by one for one that isn't, each output on a dial of its own -/
def dial (h : ℕ) (c : Fin n × Bool → ZMod h) (s : Signal n) : Fin n × Bool → ZMod h := Function.update c s.1 (c s.1 + if s.2 then 1 else -1)
theorem dial_back (h : ℕ) (s : Signal n) : Function.Injective fun c => dial h c s := fun c d e => by
  funext o
  have this := congrFun e o; simp only [dial] at this
  by_cases q : o = s.1
  · subst q; rw [Function.update_self, Function.update_self] at this; exact add_right_cancel this
  · rwa [Function.update_of_ne q, Function.update_of_ne q] at this
/-- all the dials -/
def dials (n h : ℕ) : Device n := ⟨Fin n × Bool → ZMod h, fun _ => 0, dial h⟩

theorem dials_left (h : ℕ) (F : List (Place n)) (o : Fin n × Bool) : (dials n h).left F o = (((signals F).count (o, true) : ℤ) - ((signals F).count (o, false) : ℤ) : ℤ) := by
  have go : ∀ (L : List (Signal n)) (c : Fin n × Bool → ZMod h), L.foldl (dial h) c o = c o + ((L.count (o, true) : ℤ) - (L.count (o, false) : ℤ) : ℤ) := fun L => by
    induction L with
    | nil => intro c; simp
    | cons s L ih =>
      intro c; rw [List.foldl_cons, ih, List.count_cons, List.count_cons]
      obtain ⟨p, v⟩ := s
      by_cases e : p = o
      · subst e; cases v <;> simp [dial] <;> ring
      · simp [dial, Function.update_of_ne (Ne.symm e), e]
  have := go (signals F) (fun _ => 0); rw [zero_add] at this; exact this

/-- the two parts of a strip's number, in whole numbers -/
def partOf (F : List (Place n)) (o : Fin n × Bool) : ℤ := ((signals F).count (o, true) : ℤ) - ((signals F).count (o, false) : ℤ)
theorem comes_parts (F : List (Place n)) (a : Fin n) : comes F a = (partOf F (a, true) : ℂ) + (partOf F (a, false) : ℂ) * I := by
  have m := fun i => marked_or_not F a i
  rw [comes_counts, partOf, partOf, signals_count, signals_count, signals_count, signals_count]
  have t := m true; have f := m false
  have t' : (often a F : ℂ) = ((F.countP fun m => m.1 = a ∧ shown true m.2 = true : ℕ) : ℂ) + ((F.countP fun m => m.1 = a ∧ shown true m.2 = false : ℕ) : ℂ) := by exact_mod_cast t.symm
  have f' : (often a F : ℂ) = ((F.countP fun m => m.1 = a ∧ shown false m.2 = true : ℕ) : ℂ) + ((F.countP fun m => m.1 = a ∧ shown false m.2 = false : ℕ) : ℂ) := by exact_mod_cast f.symm
  push_cast
  linear_combination (-1 : ℂ) * t' + (-I) * f'
theorem part_small (F : List (Place n)) (o : Fin n × Bool) : (partOf F o).natAbs ≤ F.length := by
  obtain ⟨a, i⟩ := o
  have m := marked_or_not F a i
  have l : often a F ≤ F.length := List.countP_le_length
  rw [partOf, signals_count, signals_count]; omega

/-- **For runs up to any length one likes there is a device for it,** with finitely many conditions. The order leaves no trace on it, nor whether a strip has gone round once more, and what each signal does to it can be taken back. Let it be read in the cases `Fin n × Bool × Fin L × Fin L`, each of which settles one strip or nothing.
Then each strip is settled by just as many cases as the square of its number says. (For runs of every length there is none: `no_finite_device`) -/
theorem a_device_for_it (n L : ℕ) : ∃ D : Device n, Finite D.Cond ∧ D.Forgets ∧ (∀ a F, D.left (F ++ round a) = D.left F) ∧ (∀ s, Function.Injective fun c => D.gets c s) ∧
    ∃ settles : D.Cond → Fin n × Bool × Fin L × Fin L → Option (Fin n), ∀ F : List (Place n), F.length ≤ L → ∀ a, ((Finset.univ.filter fun l => settles (D.left F) l = some a).card : ℝ) = normSq (comes F a) := by
  have same : ∀ F G : List (Place n), comes F = comes G → (dials n (2 * L + 1)).left F = (dials n (2 * L + 1)).left G := fun F G h => funext fun o => by
    have e := congrFun h o.1
    rw [comes_parts, comes_parts] at e
    have r := congrArg Complex.re e; have j := congrArg Complex.im e
    simp at r j
    have : partOf F o = partOf G o := by obtain ⟨a, i⟩ := o; cases i <;> [exact_mod_cast j; exact_mod_cast r]
    rw [dials_left, dials_left]; exact congrArg _ this
  refine ⟨dials n (2 * L + 1), inferInstanceAs (Finite (Fin n × Bool → ZMod (2 * L + 1))), fun F G p => same F G ((what_the_signals_tell F G).1 p).1, fun a F => same _ _ (comes_round F a), fun s => dial_back _ s, ?_⟩
  let sz : (Fin n × Bool → ZMod (2 * L + 1)) → Fin n × Bool → ℕ := fun c o => (c o).valMinAbs.natAbs
  refine ⟨fun c l => if l.2.2.1.val < sz c (l.1, l.2.1) ∧ l.2.2.2.val < sz c (l.1, l.2.1) then some l.1 else none, fun F hF a => ?_⟩
  have size : ∀ o, sz ((dials n (2 * L + 1)).left F) o = (partOf F o).natAbs := fun o => by
    have b := (part_small F o).trans hF
    have : ((dials n (2 * L + 1)).left F o).valMinAbs = partOf F o := by
      rw [dials_left]; exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by generalize partOf F o = z at b ⊢; push_cast; constructor <;> omega⟩
    simp only [sz, this]
  have lt : ∀ k ≤ L, (Finset.univ.filter fun i : Fin L => i.val < k).card = k := fun k hk => by
    rw [Fin.card_filter_val_lt]; exact min_eq_right hk
  have sq : ∀ k ≤ L, ∑ p : Fin L, ∑ q : Fin L, (if p.val < k ∧ q.val < k then 1 else 0) = k * k := fun k hk => by
    have : ∀ p q : Fin L, (if p.val < k ∧ q.val < k then 1 else 0) = (if p.val < k then 1 else 0) * (if q.val < k then 1 else 0) := fun p q => by split_ifs <;> simp_all
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.card_filter, lt k hk]
  have card : (Finset.univ.filter fun l : Fin n × Bool × Fin L × Fin L => (if l.2.2.1.val < sz ((dials n (2 * L + 1)).left F) (l.1, l.2.1) ∧ l.2.2.2.val < sz ((dials n (2 * L + 1)).left F) (l.1, l.2.1) then some l.1 else none) = some a).card
      = (partOf F (a, true)).natAbs * (partOf F (a, true)).natAbs + (partOf F (a, false)).natAbs * (partOf F (a, false)).natAbs := by
    have one : ∀ (b : Fin n) (i : Bool) (p q : Fin L), (if (if p.val < (partOf F (b, i)).natAbs ∧ q.val < (partOf F (b, i)).natAbs then some b else none) = some a then 1 else 0) = if b = a then (if p.val < (partOf F (b, i)).natAbs ∧ q.val < (partOf F (b, i)).natAbs then 1 else 0) else 0 := fun b i p q => by
      by_cases e : b = a <;> by_cases k : p.val < (partOf F (b, i)).natAbs ∧ q.val < (partOf F (b, i)).natAbs <;> simp [e, k]
    rw [Finset.card_filter]
    simp only [size, Fintype.sum_prod_type]
    simp only [one]
    rw [Finset.sum_eq_single a (fun b _ ne => by simp [ne]) (by simp)]
    simp only [if_true, Fintype.sum_bool]
    rw [sq _ ((part_small F _).trans hF), sq _ ((part_small F _).trans hF)]
  rw [card, comes_parts, normSq_apply]
  have ab : ∀ z : ℤ, ((z.natAbs : ℝ)) * z.natAbs = (z : ℝ) * z := fun z => by rw [Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self]
  push_cast; rw [ab, ab]; simp

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.once_round_more
#print axioms Minimal.Stages.Own.it_would_count
#print axioms Minimal.Stages.Own.in_all
#print axioms Minimal.Stages.Own.the_weights
#print axioms Minimal.Stages.Own.a_thumb_on_the_scale
#print axioms Minimal.Stages.Own.if_moments_are_counted
#print axioms Minimal.Stages.Own.if_one_strip_counts_for_more
#print axioms Minimal.Stages.Own.a_device_for_it
