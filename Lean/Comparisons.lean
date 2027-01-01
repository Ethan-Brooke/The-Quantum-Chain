/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import RecordStays

/-!
**Comparisons in place of conditions.** Three findings, in the types of the article.
1. One exchange, beside four steps and three exchanges.
2. A few comparisons of single moments and of twos stand in for the step and the exchange of (Q4).
3. The pairs for every answer, or the pairs for the total and no gain from elsewhere.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
open Pairs (InTwos)
open Simple (Step)
variable {n : ℕ}

/-! ## 1. Two runs side by side -/

/-- one exchange of two strips that begin at `11` and `00` -/
def oneExchange (a b : Fin n) : List (Place n) := [(a, (false, false)), (b, (true, true))]
/-- four steps of the first, and then three exchanges -/
def fourAndThree (a b : Fin n) : List (Place n) :=
  [(a, (false, true)), (a, (false, false)), (a, (true, false)), (a, (true, true)), (a, (false, false)), (b, (true, true)), (a, (true, true)), (b, (false, false)), (a, (false, false)), (b, (true, true))]

theorem signals_app (F G : List (Place n)) : signals (F ++ G) = signals F ++ signals G := by simp [signals]
/-- a pair looks the same after a step of its strip -/
theorem pair_stepped (s : Fin n) (m : Place n) : (signals (oneOn s (two m))).Perm (signals (two m)) := by
  obtain ⟨t, x⟩ := m
  by_cases h : t = s
  · subst h; simpa [oneOn, two] using same_four t (turn x) x
  · simp [oneOn, two, h]

/-- **Two runs side by side.** The strips end where they began in both. As often as any answer comes, the longer run never falls short of the shorter. And if it doesn't exceed it, nothing tells of any answer whether a strip has gone round once more -/
theorem two_runs_side_by_side {O : Type} [Fintype O] (ν : O → List (Place n) → ℝ) (pairs : ∀ o, InPairs (ν o)) (order : ∀ o (F G : List (Place n)), (signals F).Perm (signals G) → ν o F = ν o G) (least : ∀ o F, 0 ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) (a b : Fin n) (ab : a ≠ b) :
    ∑ o, ν o (oneExchange a b) ≤ ∑ o, ν o (fourAndThree a b) ∧ (∑ o, ν o (fourAndThree a b) ≤ ∑ o, ν o (oneExchange a b) ↔ ∀ o, NoTime (ν o)) := by
  classical
  let T : List (Place n) → ℝ := fun F => ∑ o, ν o F
  let A : Fin n → List (Place n) := fun c => two (c, (true, true))
  have pT : InPairs T := fun X Y Z => by simp only [T, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => pairs o X Y Z
  have oT : ∀ F G : List (Place n), (signals F).Perm (signals G) → T F = T G := fun F G q => Finset.sum_congr rfl fun o _ => order o F G q
  have lT : ∀ F, 0 ≤ T F := fun F => Finset.sum_nonneg fun o _ => least o F
  have h : InTwos T := ⟨fun F G q => oT F G (signals_perm q), fun X Y Z => by rw [pT, nothing_nothing pT, add_zero], nothing_nothing pT⟩
  have B : ∀ F G, T (F ++ G) = T F + T G + Pairs.both T F G := fun F G => by unfold Pairs.both; ring
  have com : ∀ F G, Pairs.both T F G = Pairs.both T G F := fun F G => by unfold Pairs.both; rw [h.order _ _ (List.perm_append_comm (l₁ := F) (l₂ := G))]; ring
  have any : ∀ m : Place n, (signals (two m)).Perm (signals (A m.1)) := fun m => same_four m.1 m.2 _
  -- a moment and a pair: half of what the two pairs have together
  have half : ∀ m : Place n, ∀ c, Pairs.both T [m] (A c) = Pairs.both T (A m.1) (A c) / 2 := fun m c => by
    have st : ∀ x, Pairs.both T [(m.1, turn x)] (A c) = Pairs.both T [(m.1, x)] (A c) := fun x => by
      have e1 := stepped m.1 ([(m.1, x)] ++ A c); have e2 := stepped m.1 [(m.1, x)]
      have l1 : oneOn m.1 ([(m.1, x)] ++ A c) = [(m.1, turn x)] ++ oneOn m.1 (A c) := by simp [oneOn]
      have l2 : oneOn m.1 [(m.1, x)] = [(m.1, turn x)] := by simp [oneOn]
      have e3 : T ([(m.1, turn x)] ++ oneOn m.1 (A c)) = T ([(m.1, turn x)] ++ A c) := oT _ _ (by rw [signals_app, signals_app]; exact (List.Perm.refl _).append (pair_stepped m.1 _))
      rw [l1] at e1; rw [l2] at e2
      unfold Pairs.both; rw [← e3]; show T _ - T _ - _ = _; rw [show T ([(m.1, turn x)] ++ oneOn m.1 (A c)) = T ([(m.1, x)] ++ A c) from e1, show T [(m.1, turn x)] = T [(m.1, x)] from e2]
    have tw : Pairs.both T (two m) (A c) = Pairs.both T [m] (A c) + Pairs.both T [m] (A c) := by
      rw [show two m = [m] ++ [(m.1, turn (turn m.2))] from rfl, h.add_both, st, st]
    have eq : Pairs.both T (two m) (A c) = Pairs.both T (A m.1) (A c) := by
      unfold Pairs.both; rw [oT _ _ (any m), oT (two m ++ A c) (A m.1 ++ A c) (by rw [signals_app, signals_app]; exact (any m).append_right _)]
    linarith
  have sw : ∀ s t c d, T (A (Equiv.swap s t c) ++ A (Equiv.swap s t d)) = T (A c ++ A d) := fun s t c d => exchanged s t (A c ++ A d)
  have sw1 : ∀ s t c, T (A (Equiv.swap s t c)) = T (A c) := fun s t c => exchanged s t (A c)
  have e1 : T (A b) = T (A a) := by have := sw1 a b a; rwa [Equiv.swap_apply_left] at this
  have e2 : T (A b ++ A b) = T (A a ++ A a) := by have := sw a b a a; rwa [Equiv.swap_apply_left] at this
  set u := T (A a) with hu
  set p := Pairs.both T (A a) (A a) with hp
  set q := Pairs.both T (A a) (A b) with hq
  have bb : Pairs.both T (A b) (A b) = p := by rw [B, B, e1] at e2; linarith
  have ba : Pairs.both T (A b) (A a) = q := com _ _
  -- the longer is the shorter with three pairs of the one and one of the other
  have run : T (fourAndThree a b) = T (oneExchange a b ++ (A a ++ A a ++ A a ++ A b)) := by
    have q : (fourAndThree a b).Perm (oneExchange a b ++ (two (a, (false, true)) ++ two (a, (false, false)) ++ two (a, (false, false)) ++ two (b, (true, true)))) := by
      refine List.perm_iff_count.2 fun y => ?_
      simp only [fourAndThree, oneExchange, two, turn, List.count_append, List.count_cons, List.count_nil, Bool.not_true, Bool.not_false]; ring
    refine oT _ _ ((signals_perm q).trans ?_)
    rw [signals_app, signals_app]
    refine (List.Perm.refl _).append ?_
    simp only [signals_app]
    exact (((any (a, _)).append (any (a, _))).append (any (a, _))).append (any (b, _))
  have cross : ∀ X, Pairs.both T (oneExchange a b) X = Pairs.both T [(a, (false, false))] X + Pairs.both T [(b, (true, true))] X := fun X => by
    rw [show oneExchange a b = [(a, (false, false))] ++ [(b, (true, true))] from rfl, h.add_both]
  have gap : T (fourAndThree a b) = T (oneExchange a b) + (4 * u + 5 * p + 5 * q) := by
    rw [run, B]; simp only [B, h.add_both, h.both_add, cross, half, e1, bb, ba, ← hu, ← hp, ← hq]; ring
  have u0 : 0 ≤ u := lT _
  have four : 0 ≤ T (A a ++ A a ++ A a ++ A a) := lT _
  have eight : 0 ≤ T (A a ++ A a ++ A a ++ A a ++ (A b ++ A b ++ A b ++ A b)) := lT _
  simp only [B, h.add_both, h.both_add, e1, bb, ← hu, ← hp, ← hq] at four eight
  refine ⟨show T _ ≤ T _ by rw [gap]; linarith, fun le => ?_, fun time => ?_⟩
  · have le' : T (fourAndThree a b) ≤ T (oneExchange a b) := le
    rw [gap] at le'
    have uz : u = 0 := by linarith
    have pz : p = 0 := by linarith
    have qz : q = 0 := by linarith
    refine one_run_is_enough ν pairs order least stepped exchanged a b ab ?_
    have six : T (sixSteps a b) = T (A a ++ A a ++ A a ++ A b) := by
      have q : (sixSteps a b).Perm (two (a, (false, true)) ++ two (a, (false, false)) ++ two (a, (false, false)) ++ two (b, (true, true))) := by
        refine List.perm_iff_count.2 fun y => ?_
        simp only [sixSteps, two, turn, List.count_append, List.count_cons, List.count_nil, Bool.not_true, Bool.not_false]; ring
      refine oT _ _ ((signals_perm q).trans ?_)
      simp only [signals_app]
      exact (((any (a, _)).append (any (a, _))).append (any (a, _))).append (any (b, _))
    show T (sixSteps a b) = 0
    rw [six]; simp only [B, h.add_both, h.both_add, e1, ← hu, ← hp, ← hq]; rw [uz, pz, qz]; ring
  · have gone : ∀ F m, T (F ++ two m) = T F := fun F m => Finset.sum_congr rfl fun o _ => once_round_more (pairs o) (time o) F m
    show T (fourAndThree a b) ≤ T (oneExchange a b)
    rw [run, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, gone, gone, gone, gone]

/-- and they are runs -/
theorem both_are_runs [Movers] {c : Fin (Movers.many 2)} (hc : Movers.mv 2 c = Equiv.swap 0 1) :
    seen [.inr c] ![(true, true), (false, false)] = oneExchange 0 1 ∧ seen [.inl 0, .inl 0, .inl 0, .inl 0, .inr c, .inr c, .inr c] ![(true, true), (false, false)] = fourAndThree 0 1 := by
  have f : List.finRange 2 = [0, 1] := rfl
  have m0 : Met (0 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have m1 : ¬ Met (1 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have s0 : Met (0 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have s1 : Met (1 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have sA : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inl 0) y = ![turn (y 0), y 1] := fun y => by funext a; fin_cases a <;> simp [Simple.step]
  have sS : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inr c) y = ![y 1, y 0] := fun y => by funext a; fin_cases a <;> simp [Simple.step, hc]
  constructor <;> · simp only [seen, f, List.filter_cons, List.filter_nil, m0, m1, s0, s1, sA, sS]; simp [turn, oneExchange, fourAndThree]

/-! ## 2. A few comparisons in place of the step and the exchange -/

/-- the opposite moment -/
def opp (m : Place n) : Place n := (m.1, turn (turn m.2))
theorem opp_opp (m : Place n) : opp (opp m) = m := by obtain ⟨s, p, q⟩ := m; cases p <;> cases q <;> rfl

theorem moved {T : List (Place n) → ℝ} (h : InTwos T) (cancel : ∀ F m, T (F ++ two m) = T F) (single : ∀ m k, T [m] = T [k])
    (apart : ∀ m k : Place n, k ≠ m → k ≠ opp m → Pairs.both T [m] [k] = 0) (f : Place n → Place n) (inj : Function.Injective f) (opf : ∀ m, f (opp m) = opp (f m)) (F : List (Place n)) : T (F.map f) = T F := by
  have flip : ∀ m k, Pairs.both T [m] [opp k] = -Pairs.both T [m] [k] := fun m k => by
    have z : Pairs.both T [m] (two k) = 0 := by unfold Pairs.both; rw [cancel]; have := cancel [] k; rw [List.nil_append, h.nothing] at this; rw [this]; ring
    rw [show two k = [k] ++ [opp k] from rfl, h.both_add] at z; linarith
  have diag : ∀ m, Pairs.both T [m] [m] = 2 * T [m] := fun m => by
    have e := flip m m
    have z : T ([m] ++ [opp m]) = 0 := by have := cancel [] m; rwa [List.nil_append, h.nothing] at this
    have : Pairs.both T [m] [opp m] = -(2 * T [m]) := by unfold Pairs.both; rw [z, single (opp m) m]; ring
    linarith
  have two' : ∀ m k, Pairs.both T [f m] [f k] = Pairs.both T [m] [k] := fun m k => by
    by_cases a : k = m
    · subst a; rw [diag, diag, single (f k) k]
    by_cases b : k = opp m
    · subst b; rw [opf, flip, flip, diag, diag, single (f m) m]
    rw [apart m k a b, apart (f m) (f k) (fun e => a (inj e)) (fun e => b (inj (by rw [opf]; exact e)))]
  have many : ∀ m G, Pairs.both T [f m] (G.map f) = Pairs.both T [m] G := fun m G => by
    induction G with
    | nil => simp [Pairs.both, h.nothing]
    | cons k G ih =>
      show Pairs.both T [f m] ([f k] ++ G.map f) = Pairs.both T [m] ([k] ++ G)
      rw [h.both_add, h.both_add, two', ih]
  induction F with
  | nil => rfl
  | cons m F ih =>
    have e := many m F; unfold Pairs.both at e; rw [single (f m) m, ih] at e
    show T ([f m] ++ F.map f) = T ([m] ++ F); linarith

/-- **A few comparisons are enough.** In the theorem on the weights the step and the exchange can be left out. It is enough that every moment by itself comes equally often, and that of two moments in one group, neither alike nor opposite, it makes no difference if one is changed for its opposite -/
theorem a_few_comparisons {O : Type} [Fintype O] [DecidableEq O] (g : Fin n → O) (ν : O → List (Place n) → ℝ) (pairs : ∀ o, InPairs (ν o)) (time : ∀ o, NoTime (ν o)) (least : ∀ o F, 0 ≤ ν o F)
    (right : ∀ o s x, g s ≠ o → ν o [(s, x)] = 0) (single : ∀ m k : Place n, ∑ o, ν o [m] = ∑ o, ν o [k])
    (twos : ∀ m k : Place n, g m.1 = g k.1 → k ≠ m → k ≠ opp m → ∑ o, ν o [m, k] = ∑ o, ν o [m, opp k]) :
    (∃ c : ℝ, ∀ o F, ν o F = c * ∑ s with g s = o, normSq (comes F s)) ∧
    ∀ F, ∑ o, ν o F ≠ 0 → ∀ o, ν o F / ∑ o, ν o F = (∑ s with g s = o, normSq (comes F s)) / ∑ s, normSq (comes F s) := by
  let T : List (Place n) → ℝ := fun F => ∑ o, ν o F
  have pT : InPairs T := fun X Y Z => by simp only [T, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => pairs o X Y Z
  have h : InTwos T := ⟨fun F G q => Finset.sum_congr rfl fun o _ => (time o).order _ _ (signals_perm q), fun X Y Z => by rw [pT, nothing_nothing pT, add_zero], nothing_nothing pT⟩
  have cancel : ∀ F m, T (F ++ two m) = T F := fun F m => Finset.sum_congr rfl fun o _ => once_round_more (pairs o) (time o) F m
  have apart : ∀ m k : Place n, k ≠ m → k ≠ opp m → Pairs.both T [m] [k] = 0 := fun m k a b => by
    by_cases s : g m.1 = g k.1
    · have t : T ([m] ++ [k]) = T ([m] ++ [opp k]) := twos m k s a b
      have z : Pairs.both T [m] (two k) = 0 := by unfold Pairs.both; rw [cancel]; have := cancel [] k; rw [List.nil_append, h.nothing] at this; rw [this]; ring
      rw [show two k = [k] ++ [opp k] from rfl, h.both_add] at z
      have e : Pairs.both T [m] [opp k] = Pairs.both T [m] [k] := by unfold Pairs.both; rw [t, show T [opp k] = T [k] from single _ _]
      linarith
    · have del : ∀ o (m : Place n), g m.1 ≠ o → ∀ F, ν o (F ++ [m]) = ν o F := fun o m ne F =>
        not_noticed (pairs o) (fun _ _ q => (time o).order _ _ (signals_perm q)) (once_round_more (pairs o) (time o)) (least o) m.1 (fun z => right o m.1 z ne) F m.2
      have add : T ([m] ++ [k]) = T [m] + T [k] := by
        change ∑ o, ν o ([m] ++ [k]) = (∑ o, ν o [m]) + ∑ o, ν o [k]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases w : g k.1 = o
        · have r : g m.1 ≠ o := fun e => s (e.trans w.symm)
          rw [(time o).order _ _ (signals_perm (List.perm_append_comm (l₁ := [m]) (l₂ := [k]))), del o m r, show ν o [m] = 0 from right o m.1 m.2 r, zero_add]
        · rw [del o k w, show ν o [k] = 0 from right o k.1 k.2 w, add_zero]
      unfold Pairs.both; rw [add]; ring
  refine the_weights g ν pairs time least (fun s F => ?_) (fun s t F => ?_) right
  · refine moved h cancel single apart (fun m => if m.1 = s then (m.1, turn m.2) else m) ?_ ?_ F
    · rintro ⟨t, x⟩ ⟨t', x'⟩ e
      have ti : ∀ x y : Bool × Bool, turn x = turn y → x = y := by decide
      by_cases c : t = s
      · by_cases c' : t' = s
        · subst c; subst c'; simp at e; rw [ti _ _ e]
        · simp only [c, c', if_true, if_false, Prod.mk.injEq] at e; exact absurd e.1.symm c'
      · by_cases c' : t' = s
        · simp only [c, c', if_true, if_false, Prod.mk.injEq] at e; exact e.1.elim
        · simpa [c, c'] using e
    · rintro ⟨t, x⟩; by_cases c : t = s <;> simp [opp, c]
  · refine moved h cancel single apart (fun m => (Equiv.swap s t m.1, m.2)) ?_ (fun _ => rfl) F
    intro x y e
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    exact Prod.ext ((Equiv.swap s t).injective e1) e2

/-! ## 3. The pairs for the total, and no gain from elsewhere -/

/-- **The pairs for the total, and no gain from elsewhere, are the pairs for every answer** -/
theorem no_gain_from_elsewhere {O : Type} [Fintype O] [DecidableEq O] (g : Fin n → O) (ν : O → List (Place n) → ℝ) (time : ∀ o, NoTime (ν o)) (least : ∀ o F, 0 ≤ ν o F)
    (total : InPairs fun F => ∑ o, ν o F) (right : ∀ o s x, g s ≠ o → ν o [(s, x)] = 0) :
    (∀ o, InPairs (ν o)) ↔ ∀ o F s x, g s ≠ o → ν o (F ++ [(s, x)]) ≤ ν o F := by
  have perm : ∀ o (F G : List (Place n)), F.Perm G → ν o F = ν o G := fun o F G q => (time o).order _ _ (signals_perm q)
  refine ⟨fun pairs o F s x ne => (not_noticed (pairs o) (perm o) (once_round_more (pairs o) (time o)) (least o) s (fun z => right o s z ne) F x).le, fun gain => ?_⟩
  have nil : ∀ o, ν o [] = 0 := fun o => le_antisymm ((Finset.single_le_sum (f := fun o => ν o []) (fun o _ => least o []) (Finset.mem_univ o)).trans (nothing_nothing total).le) (least o [])
  have same : ∀ o F s x, g s ≠ o → ν o (F ++ [(s, x)]) = ν o F := fun o F s x ne => by
    refine le_antisymm (gain o F s x ne) ?_
    -- three more moments close the round
    have r : ν o F = ν o (F ++ [(s, x)] ++ [(s, turn (turn x))] ++ [(s, x)] ++ [(s, turn (turn x))]) := by
      rw [← (time o).more s F]
      refine (time o).order _ _ ?_
      rw [show F ++ [(s, x)] ++ [(s, turn (turn x))] ++ [(s, x)] ++ [(s, turn (turn x))] = F ++ (two (s, x) ++ two (s, x)) by simp [two], signals_app, signals_app, round, signals_app, signals_app]
      exact (List.Perm.refl _).append ((same_four s _ _).append (same_four s _ _))
    rw [r]
    exact ((gain o _ s _ ne).trans (gain o _ s _ ne)).trans (gain o _ s _ ne)
  have only : ∀ o (F H : List (Place n)), ν o (F ++ H) = ν o (inGroup g o F ++ H) := fun o F => by
    induction F with
    | nil => intro H; rfl
    | cons m F ih =>
      intro H
      by_cases e : g m.1 = o
      · rw [show inGroup g o (m :: F) = m :: inGroup g o F by simp [inGroup, e], perm o (m :: F ++ H) (F ++ (m :: H)) List.perm_middle.symm, ih, perm o (m :: inGroup g o F ++ H) (inGroup g o F ++ (m :: H)) List.perm_middle.symm]
      · rw [show inGroup g o (m :: F) = inGroup g o F by simp [inGroup, e], ← ih, perm o (m :: F ++ H) (F ++ H ++ [m]) (List.perm_append_comm (l₁ := [m]) (l₂ := F ++ H))]
        exact same o (F ++ H) m.1 m.2 e
  have only' : ∀ o F, ν o F = ν o (inGroup g o F) := fun o F => by simpa using only o F []
  have key : ∀ o F, ν o F = ∑ o', ν o' (inGroup g o F) := fun o F => by
    rw [Finset.sum_eq_single o (fun o' _ ne => by
      rw [only' o', show inGroup g o' (inGroup g o F) = [] by
        simp only [inGroup, List.filter_filter, List.filter_eq_nil_iff]; intro m _; simp; intro q q'; exact ne (q.symm.trans q'), nil]) (by simp)]
    exact only' o F
  intro o A B C
  have t := total (inGroup g o A) (inGroup g o B) (inGroup g o C)
  simp only [key o, show ∀ X Y : List (Place n), inGroup g o (X ++ Y) = inGroup g o X ++ inGroup g o Y from fun X Y => by simp [inGroup]]
  exact t

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.two_runs_side_by_side
#print axioms Minimal.Stages.Own.both_are_runs
#print axioms Minimal.Stages.Own.a_few_comparisons
#print axioms Minimal.Stages.Own.no_gain_from_elsewhere
