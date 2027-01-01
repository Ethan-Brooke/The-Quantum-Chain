/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import InPairsToo
import WithoutPairs

/-!
**One record is one answer. What it takes for several records at once.**
The question: when three signs are read at once and all three show, is that one answer, or three answers, one for each sign?
Physics has one click of one detector go in pairs. For the clicks of several detectors at once it doesn't: for `M` of them, up to `2 M` ways count together (Pleinert, von Zanthier and Lutz 2020; measured for two, Pleinert, Rueda, Lutz and von Zanthier 2021).
1. The same here. Say that a number for lists of things goes in no more than `k` together (`UpTo k`). The pairs rule gives two (`two_of_pairs`). If one goes in `j` and another in `k`, their product goes in `j + k` (`UpTo.times`). So `k` answers at once, each in pairs, go in `2 k` (`answers_at_once`).
2. Three signs: each goes in pairs, and the three at once go in three and not in two (`three_signs`).
3. The form of a question from the article's conditions (`form_of_a_question`), and what is possible without the pairs (`told_apart_for_certain`).
4. For two strips or more one run is enough in place of "nothing tells whether a strip has gone round once more" (`one_run_is_enough`).
5. That nothing tells of a round more can't be left out (`told_by_how_many`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)

/-! ## 1. How many go together -/

section Orders
variable {α : Type}

/-- what some things change, put before the rest -/
def change (A : List α) (f : List α → ℝ) : List α → ℝ := fun F => f (A ++ F) - f F
/-- **no more than so many together:** nothing changes when none may; and with one more, what any things change goes in no more than the rest -/
def UpTo : ℕ → (List α → ℝ) → Prop
  | 0, f => ∀ A F, f (A ++ F) = f F
  | k + 1, f => ∀ A, UpTo k (change A f)

theorem UpTo.zero {f : List α → ℝ} (h : ∀ F, f F = 0) : ∀ k, UpTo k f
  | 0 => fun A F => by rw [h, h]
  | k + 1 => fun A => UpTo.zero (fun F => by simp [change, h]) k
theorem UpTo.more {f : List α → ℝ} {k : ℕ} (h : UpTo k f) : UpTo (k + 1) f := by
  induction k generalizing f with
  | zero => exact fun A => UpTo.zero (fun F => by simp [change, h A F]) 0
  | succ k ih => exact fun A => ih (h A)
theorem UpTo.mono {f : List α → ℝ} {k l : ℕ} (h : UpTo k f) (le : k ≤ l) : UpTo l f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact h
  | succ d ih => exact (ih (Nat.le_add_right _ _)).more
theorem UpTo.add {f g : List α → ℝ} {k : ℕ} (hf : UpTo k f) (hg : UpTo k g) : UpTo k (fun F => f F + g F) := by
  induction k generalizing f g with
  | zero => exact fun A F => by simp only [hf A F, hg A F]
  | succ k ih =>
    intro A
    have := ih (hf A) (hg A)
    have e : change A (fun F => f F + g F) = fun F => change A f F + change A g F := funext fun F => by simp only [change]; ring
    rwa [e]
/-- **If one goes in no more than `j` together and the other in no more than `k`, both at once go in no more than `j + k`** -/
theorem UpTo.times {f g : List α → ℝ} {j k : ℕ} (hf : UpTo j f) (hg : UpTo k g) : UpTo (j + k) (fun F => f F * g F) := by
  generalize hN : j + k = N
  induction N generalizing f g j k with
  | zero =>
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    exact fun A F => by simp only [hf A F, hg A F]
  | succ N ih =>
    intro A
    have e : change A (fun F => f F * g F) = fun F => (change A f F * g F + f F * change A g F) + change A f F * change A g F := funext fun F => by simp only [change]; ring
    rw [e]
    rcases j with _ | j
    · have z : ∀ F, change A f F = 0 := fun F => by simp [change, hf A F]
      rcases k with _ | k
      · omega
      · have := ih (f := f) (g := change A g) (j := 0) (k := k) hf (hg A) (by omega)
        simpa only [z, zero_mul, zero_add, add_zero] using this
    · rcases k with _ | k
      · have z : ∀ F, change A g F = 0 := fun F => by simp [change, hg A F]
        have := ih (f := change A f) (g := g) (j := j) (k := 0) (hf A) hg (by omega)
        simpa only [z, mul_zero, add_zero] using this
      · have small : ∀ A, UpTo N (fun F => change A f F * change A g F) := fun A => ih (hf A) (hg A).more (by omega)
        exact ((ih (hf A) hg (by omega)).add (ih hf (hg A) (by omega))).add (small A)
/-- the pairs rule: no more than two together. It takes that the order isn't told -/
theorem two_of_pairs {f : List α → ℝ} (order : ∀ F G : List α, F.Perm G → f F = f G) (p : ∀ A B C : List α, f (A ++ B ++ C) + f A + f B + f C = f (A ++ B) + f (A ++ C) + f (B ++ C)) : UpTo 2 f := by
  intro A B C F
  have p1 := p A B (C ++ F); have p2 := p A B F
  have o1 : f (A ++ (B ++ (C ++ F))) = f (A ++ B ++ (C ++ F)) := by rw [List.append_assoc]
  have o2 : f (A ++ (B ++ F)) = f (A ++ B ++ F) := by rw [List.append_assoc]
  simp only [change]; rw [o1, o2]; linarith
/-- **So many answers at once, each of which goes in pairs, go in no more than twice as many together** -/
theorem answers_at_once {k : ℕ} (f : Fin k → List α → ℝ) (order : ∀ i (F G : List α), F.Perm G → f i F = f i G)
    (p : ∀ i (A B C : List α), f i (A ++ B ++ C) + f i A + f i B + f i C = f i (A ++ B) + f i (A ++ C) + f i (B ++ C)) : UpTo (2 * k) (fun F => ∏ i, f i F) := by
  induction k with
  | zero => exact fun A F => by simp
  | succ k ih =>
    have := (two_of_pairs (order 0) (p 0)).times (ih (fun i => f i.succ) (fun i => order i.succ) (fun i => p i.succ))
    simp only [Fin.prod_univ_succ]; exact this.mono (by omega)

end Orders

/-! ## 2. Three signs -/

/-- three strips at `00`. Some of them are stepped once, and come to `10`. Then the first output of each is asked: a sign shows where a strip has been stepped -/
def sign (a : Fin 3) (F : List (Place 3)) : ℕ := often a F
/-- **Three signs are three answers.** Each sign goes in pairs, and even singly. That all three show at once goes in three together, and not in two: it comes for the three strips stepped, and for no two of them -/
theorem three_signs : (∀ a, InPairs fun F => (sign a F : ℝ)) ∧ UpTo 3 (fun F : List (Place 3) => ∏ a, (sign a F : ℝ)) ∧
    (let m : Fin 3 → Place 3 := fun a => (a, (true, false))
     sign 0 [m 0, m 1, m 2] * sign 1 [m 0, m 1, m 2] * sign 2 [m 0, m 1, m 2] = 1 ∧ ∀ a b, sign 0 [m a, m b] * sign 1 [m a, m b] * sign 2 [m a, m b] = 0) ∧
    ¬ InPairs fun F : List (Place 3) => ∏ a, (sign a F : ℝ) := by
  have one : ∀ a, UpTo 1 fun F : List (Place 3) => (sign a F : ℝ) := fun a A B F => by simp only [change, sign, often_two]; push_cast; ring
  refine ⟨fun a A B C => by simp only [sign, often_two]; push_cast; ring, ?_, ⟨by decide, by decide⟩, fun h => ?_⟩
  · have := ((one 0).times (one 1)).times (one 2)
    simpa only [Fin.prod_univ_three] using this
  · have := h [(0, (true, false))] [(1, (true, false))] [(2, (true, false))]
    simp [Fin.prod_univ_three, sign, often] at this

variable {n : ℕ}

/-! ## 3. A question, as the article has it -/

/-- **The form of a question.** Put in: each answer goes in pairs; nothing keeps time with the run; to turn all alike changes nothing; and neither a step of one strip nor an exchange of two makes a difference to how often any answer comes -/
theorem form_of_a_question {O : Type} [Fintype O] (ν : O → List (Place n) → ℝ) (pairs : ∀ o, InPairs (ν o)) (time : ∀ o, NoTime (ν o)) (relational : ∀ o F, ν o (allOn F) = ν o F) (least : ∀ o F, 0 ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) :
    (∃ B : O → Matrix (Fin n) (Fin n) ℂ, (∃ c : ℝ, ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ o F, ν o F = (star (comes F) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ comes F).re) ∧
    ∀ {D : Type} [Fintype D] [DecidableEq D] (run : D → List (Place n)) (guess : O → D),
      ∑ d, (∑ o with guess o = d, ν o (run d)) / (∑ o, ν o (run d)) ≤ n := by
  let Q : Question n O := ⟨fun o => ⟨⟨ν o, fun F G q => (time o).order _ _ (signals_perm q), fun A B C => by rw [pairs o, nothing_nothing (pairs o), add_zero], fun F s x => once_round_more (pairs o) (time o) F (s, x), relational o, nothing_nothing (pairs o)⟩, least o⟩, stepped, exchanged⟩
  exact ⟨Q.quantum_theorys_form, fun run guess => Q.no_way_of_asking_does_better run guess⟩

/-- what goes by the numbers of the strips alone keeps no time -/
theorem noTime_of_comes {ν : List (Place n) → ℝ} (h : ∀ F G, comes F = comes G → ν F = ν G) : NoTime ν := ⟨order_perm fun F G e _ => h F G e, fun a F => h _ _ (comes_round F a)⟩

open Classical in
/-- **Without the pairs any runs can be told apart for certain,** if none of them comes to nothing and none is another turned as a whole. All the rest is kept -/
theorem told_apart_for_certain {D : Type} [Fintype D] (run : D → List (Place n)) (there : ∀ d, comes (run d) ≠ 0) (apart : ∀ d e, Alike (comes (run d)) (comes (run e)) → d = e) :
    ∃ ν : Option D → List (Place n) → ℝ, (∀ o, NoTime (ν o)) ∧ (∀ o F, ν o (allOn F) = ν o F) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
      ∀ d, ν (some d) (run d) = 1 ∧ ∀ o, o ≠ some d → ν o (run d) = 0 := by
  let f : Option D → List (Place n) → ℝ := fun o F => match o with
    | some d => if Alike (comes F) (comes (run d)) then 1 else 0
    | none => if comes F = 0 ∨ ∃ d, Alike (comes F) (comes (run d)) then 0 else 1
  have by_number : ∀ o F G, comes F = comes G → f o F = f o G := fun o F G h => by cases o <;> simp only [f, h]
  have only : ∀ F d e, Alike (comes F) (comes (run d)) → Alike (comes F) (comes (run e)) → d = e := fun F d e h k => apart d e (alike_two (alike_back h) k)
  have all : ∀ F, ∑ o, f o F = if comes F = 0 then 0 else 1 := fun F => by
    rw [Fintype.sum_option]
    by_cases z : comes F = 0
    · have no : ∀ d, ¬ Alike (comes F) (comes (run d)) := fun d h => there d (by obtain ⟨k, e⟩ := alike_back h; rw [e, z, smul_zero])
      simp [f, z]; intro d; rw [← z]; exact no d
    · by_cases w : ∃ d, Alike (comes F) (comes (run d))
      · obtain ⟨d, h⟩ := w
        have s : ∑ e, f (some e) F = 1 := by
          rw [Finset.sum_eq_single d (fun e _ ne => if_neg fun k => ne (only F e d k h)) (by simp)]; exact if_pos h
        have t : f none F = 0 := if_pos (.inr ⟨d, h⟩)
        rw [s, t, if_neg z, zero_add]
      · have s : ∑ e, f (some e) F = 0 := Finset.sum_eq_zero fun e _ => if_neg fun k => w ⟨e, k⟩
        have t : f none F = 1 := if_neg fun h => h.elim z w
        rw [s, t, if_neg z, add_zero]
  refine ⟨f, fun o => noTime_of_comes (by_number o), fun o F => ?_, fun o F => ?_, fun s F => ?_, fun s t F => ?_, fun d => ⟨if_pos ⟨0, by simp⟩, fun o h => ?_⟩⟩
  · cases o <;> simp only [f, Count.comes_turned, alike_turned, smul_eq_zero, I_ne_zero, false_or]
  · cases o <;> simp only [f] <;> split_ifs <;> norm_num
  · rw [all, all]; congr 1; refine propext ⟨fun h => funext fun t => ?_, fun h => funext fun t => ?_⟩
    · have := congrFun h t; rw [comes_oneOn] at this; split_ifs at this
      · simpa using this
      · exact this
    · rw [comes_oneOn, h]; simp
  · rw [all, all]; congr 1; refine propext ⟨fun h => funext fun r => ?_, fun h => funext fun r => ?_⟩
    · have := congrFun h (Equiv.swap s t r); rw [comes_swapped, Equiv.swap_apply_self] at this; exact this
    · rw [comes_swapped, h]; rfl
  · cases o with
    | none => exact if_pos (.inr ⟨d, 0, by simp⟩)
    | some e => exact if_neg fun k => h (congrArg some (apart d e k).symm)

/-- the sixteen ways three strips can stand to one another: named rightly every time -/
theorem sixteen_are_alike_only_to_themselves (g h : Fin 4 × Fin 4) (e : Alike (comes (ways g)) (comes (ways h))) : comes (ways g) ≠ 0 ∧ g = h := by
  have at0 : ∀ g, comes (ways g) 0 = val (true, true) := fun g => by simp [comes, ways]
  have at1 : ∀ g, comes (ways g) 1 = val (turn^[g.1.val] (true, true)) := fun g => by simp [comes, ways]
  have at2 : ∀ g, comes (ways g) 2 = val (turn^[g.2.val] (true, true)) := fun g => by simp [comes, ways]
  have v : val (true, true) ≠ 0 := by simp [val, Complex.ext_iff]
  have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
    rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
  have dec : ∀ i j : Fin 4, turn^[i.val] (true, true) = turn^[j.val] (true, true) → i = j := by decide
  refine ⟨fun z => v (by rw [← at0 g, z]; rfl), ?_⟩
  obtain ⟨k, e⟩ := e
  have u : (I ^ k : ℂ) = 1 := by
    have := congrFun e 0; rw [Pi.smul_apply, at0, at0, smul_eq_mul] at this
    exact mul_right_cancel₀ v (by rw [one_mul]; exact this.symm)
  rw [u, one_smul] at e
  exact Prod.ext (dec _ _ (one _ _ (by rw [← at1, ← at1, e]))) (dec _ _ (one _ _ (by rw [← at2, ← at2, e])))

/-! ## 4. One run is enough -/

/-- the moments of a run on two strips that begin at `11` and `00`: the first is stepped four times, and then the two are exchanged twice -/
def sixSteps (a b : Fin n) : List (Place n) :=
  [(a, (false, true)), (a, (false, false)), (a, (true, false)), (a, (true, true)), (a, (false, false)), (b, (true, true)), (a, (true, true)), (b, (false, false))]

/-- **One run is enough.** For two strips or more, and with all the rest, it is enough that nothing comes of the one run of six operations. Then nothing tells of any answer whether a strip has gone round once more -/
theorem one_run_is_enough {O : Type} [Fintype O] (ν : O → List (Place n) → ℝ) (pairs : ∀ o, InPairs (ν o)) (order : ∀ o (F G : List (Place n)), (signals F).Perm (signals G) → ν o F = ν o G) (least : ∀ o F, 0 ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) (a b : Fin n) (ab : a ≠ b) (none : ∑ o, ν o (sixSteps a b) = 0) : ∀ o, NoTime (ν o) := by
  classical
  let T : List (Place n) → ℝ := fun F => ∑ o, ν o F
  let A : Fin n → List (Place n) := fun c => two (c, (true, true))
  have pT : InPairs T := fun X Y Z => by simp only [T, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => pairs o X Y Z
  have oT : ∀ F G : List (Place n), (signals F).Perm (signals G) → T F = T G := fun F G q => Finset.sum_congr rfl fun o _ => order o F G q
  have lT : ∀ F, 0 ≤ T F := fun F => Finset.sum_nonneg fun o _ => least o F
  have h : Pairs.InTwos T := ⟨fun F G q => oT F G (signals_perm q), fun X Y Z => by rw [pT, nothing_nothing pT, add_zero], nothing_nothing pT⟩
  have any : ∀ m : Place n, (signals (two m)).Perm (signals (A m.1)) := fun m => same_four m.1 m.2 _
  have sw : ∀ s t c d, T (A (Equiv.swap s t c) ++ A (Equiv.swap s t d)) = T (A c ++ A d) := fun s t c d => exchanged s t (A c ++ A d)
  have sw1 : ∀ s t c, T (A (Equiv.swap s t c)) = T (A c) := fun s t c => exchanged s t (A c)
  have e1 : ∀ c, T (A c) = T (A a) := fun c => by have := sw1 a c a; rwa [Equiv.swap_apply_left] at this
  have e2 : ∀ c, T (A c ++ A c) = T (A a ++ A a) := fun c => by have := sw a c a a; rwa [Equiv.swap_apply_left] at this
  have e3 : ∀ c d, c ≠ d → T (A c ++ A d) = T (A a ++ A b) := fun c d ne => by
    have s1 := sw a c a b; rw [Equiv.swap_apply_left] at s1
    have ne' : c ≠ Equiv.swap a c b := fun q => ab ((Equiv.swap a c).injective (by rw [Equiv.swap_apply_left]; exact q))
    have s2 := sw (Equiv.swap a c b) d c (Equiv.swap a c b); rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ne' ne] at s2
    exact s2.trans s1
  -- the run is three of the one and one of the other
  have run : T (sixSteps a b) = T (A a ++ A a ++ A a ++ A b) := by
    have q : (sixSteps a b).Perm (two (a, (false, true)) ++ two (a, (false, false)) ++ two (a, (false, false)) ++ two (b, (true, true))) := by
      refine List.perm_iff_count.2 fun y => ?_
      simp only [sixSteps, two, turn, List.count_append, List.count_cons, List.count_nil, Bool.not_true, Bool.not_false]; ring
    refine oT _ _ ((signals_perm q).trans ?_)
    simp only [signals_two]
    exact (((any (a, _)).append (any (a, _))).append (any (a, _))).append (any (b, _))
  have run0 : T (A a ++ A a ++ A a ++ A b) = 0 := run.symm.trans none
  have B : ∀ F G, T (F ++ G) = T F + T G + Pairs.both T F G := fun F G => by unfold Pairs.both; ring
  set u := T (A a) with hu
  set p := Pairs.both T (A a) (A a) with hp
  set q := Pairs.both T (A a) (A b) with hq
  have bb : Pairs.both T (A b) (A b) = p := by have := e2 b; rw [B, B, e1 b] at this; linarith
  have four : 0 ≤ T (A a ++ A a ++ A a ++ A a) := lT _
  have five : 0 ≤ T (A a ++ A a ++ A a ++ A a ++ A a) := lT _
  have mixed : 0 ≤ T (A a ++ A a ++ (A b ++ A b)) := lT _
  simp only [B, h.add_both, h.both_add, e1 b, bb, ← hu, ← hp, ← hq] at run0 four five mixed
  have u0 : 0 ≤ u := lT _
  have uz : u = 0 := by linarith
  have pz : p = 0 := by linarith
  have qz : q = 0 := by linarith
  have oneT : ∀ m, T (two m) = 0 := fun m => by rw [oT _ _ (any m), e1, uz]
  have twoT : ∀ m k, T (two m ++ two k) = 0 := fun m k => by
    have : T (two m ++ two k) = T (A m.1 ++ A k.1) := oT _ _ (by rw [signals_two, signals_two]; exact (any m).append (any k))
    rw [this]
    by_cases c : m.1 = k.1
    · rw [c, e2, B, ← hu, ← hp, uz, pz]; ring
    · rw [e3 _ _ c, B, e1 b, ← hu, ← hq, uz, qz]; ring
  have each : ∀ o F, T F = 0 → ν o F = 0 := fun o F z => (Finset.sum_eq_zero_iff_of_nonneg fun o _ => least o F).1 z o (Finset.mem_univ o)
  intro o
  have ho : Pairs.InTwos (ν o) := ⟨fun F G q => order o F G (signals_perm q), fun X Y Z => by rw [pairs o, nothing_nothing (pairs o), add_zero], nothing_nothing (pairs o)⟩
  have gone : ∀ F m, ν o (F ++ two m) = ν o F := fun F m => Pairs.cancelled_is_gone ho (least o) (fun m => (m.1, turn (turn m.2))) (fun k => each o _ (oneT k)) (fun m k => each o _ (twoT m k)) F m
  exact ⟨order o, fun a F => by rw [round, ← List.append_assoc, gone, gone]⟩

/-- **and it is a run:** step the first strip four times, and then exchange the two twice -/
theorem sixSteps_is_a_run [Movers] {c : Fin (Movers.many 2)} (hc : Movers.mv 2 c = Equiv.swap 0 1) :
    seen [.inl 0, .inl 0, .inl 0, .inl 0, .inr c, .inr c] ![(true, true), (false, false)] = sixSteps 0 1 := by
  have f : List.finRange 2 = [0, 1] := rfl
  have m0 : Met (0 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have m1 : ¬ Met (1 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have s0 : Met (0 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have s1 : Met (1 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have sA : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inl 0) y = ![turn (y 0), y 1] := fun y => by funext a; fin_cases a <;> simp [Simple.step]
  have sS : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inr c) y = ![y 1, y 0] := fun y => by funext a; fin_cases a <;> simp [Simple.step, hc]
  simp only [seen, f, List.filter_cons, List.filter_nil, m0, m1, s0, s1, sA, sS]; simp [turn, sixSteps]

/-! ## 5. What the number of moments would tell -/

/-- one moment of a strip, and the same with two full rounds more -/
def once : List (Place 1) := [(0, (true, true))]
def onceAndTwoRounds : List (Place 1) := once ++ round 0 ++ round 0

/-- **That nothing tells of a round more can't be left out.** For one strip take the square of its number, four and a half times, and the square of how many moments it has had. All the rest is kept, the pairs too. A strip that has had one moment, and one that has gone twice round besides, come to the same number. Yet each is named rightly in nine cases of ten, where the bound for all questions would leave one for the two together -/
theorem told_by_how_many : ∃ ν : Fin 2 → List (Place 1) → ℝ, (∀ o, InPairs (ν o)) ∧ (∀ o F G, (signals F).Perm (signals G) → ν o F = ν o G) ∧ (∀ o F, ν o (allOn F) = ν o F) ∧ (∀ o F, 0 ≤ ν o F) ∧
    (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧ comes onceAndTwoRounds = comes once ∧
    ν 0 once / ∑ o, ν o once = 9 / 10 ∧ ν 1 onceAndTwoRounds / ∑ o, ν o onceAndTwoRounds = 9 / 10 := by
  let ν : Fin 2 → List (Place 1) → ℝ := fun o F => if o = 0 then 9 / 2 * normSq (comes F 0) else (often 0 F : ℝ) ^ 2
  have n0 : ∀ F, ν 0 F = 9 / 2 * normSq (comes F 0) := fun F => if_pos rfl
  have n1 : ∀ F, ν 1 F = (often 0 F : ℝ) ^ 2 := fun F => if_neg (by decide)
  have two' : ∀ o : Fin 2, o = 0 ∨ o = 1 := by decide
  have oneF : ∀ s : Fin 1, s = 0 := by decide
  have all : ∀ F : List (Place 1), often 0 (allOn F) = often 0 F := fun F => by rw [often, allOn, List.countP_map]; exact List.countP_congr fun m _ => by simp
  have same : ∀ s F, oneOn (n := 1) s F = allOn F := fun s F => List.map_congr_left fun m _ => by simp [oneF m.1, oneF s]
  have still : ∀ s t F, swapped (n := 1) s t F = F := fun s t F => by
    have : ∀ m : Place 1, (Equiv.swap s t m.1, m.2) = m := fun m => Prod.ext (by rw [oneF (Equiv.swap s t m.1), oneF m.1]) rfl
    simp only [swapped, this, List.map_id']
  have rel : ∀ o F, ν o (allOn F) = ν o F := fun o F => by
    rcases two' o with rfl | rfl
    · rw [n0, n0, Count.comes_turned]; simp
    · rw [n1, n1, all]
  have c : comes onceAndTwoRounds = comes once := by rw [onceAndTwoRounds, comes_round, comes_round]
  have v : normSq (comes once 0) = 2 := by simp [once, comes_cons, comes_nil, val, normSq_apply]; norm_num
  have a1 : often 0 once = 1 := by decide
  have a9 : often 0 onceAndTwoRounds = 9 := by decide
  refine ⟨ν, fun o A B C => ?_, fun o => order_perm fun F G h k => ?_, rel, fun o F => ?_, fun s F => ?_, fun s t F => ?_, c, ?_, ?_⟩
  · rcases two' o with rfl | rfl
    · have := squares_pairs 0 A B C; beta_reduce at this; simp only [n0]; linear_combination (9 / 2 : ℝ) * this
    · simp only [n1, often_two]; push_cast; ring
  · rcases two' o with rfl | rfl
    · rw [n0, n0, h]
    · rw [n1, n1, k]
  · rcases two' o with rfl | rfl
    · rw [n0]; exact mul_nonneg (by norm_num) (normSq_nonneg _)
    · rw [n1]; exact sq_nonneg _
  · rw [same]; exact Finset.sum_congr rfl fun o _ => rel o F
  · rw [still]
  · rw [Fin.sum_univ_two, n0, n1, v, a1]; norm_num
  · rw [Fin.sum_univ_two, n0, n1, c, v, a9]; norm_num

/-- **And to count at how many pairs of moments two strips stand so many steps apart** goes by which signals came together, and not by the signals alone: two lists with the same signals, and another number -/
theorem pairs_apart_not_by_signals : (signals [((0 : Fin 2), (true, true)), (0, (false, false)), (1, (true, true))]).Perm (signals [((0 : Fin 2), (false, true)), (0, (true, false)), (1, (true, true))]) ∧
    pairsAt 0 [(0, (true, true)), (0, (false, false)), (1, (true, true))] ≠ pairsAt 0 [(0, (false, true)), (0, (true, false)), (1, (true, true))] := by
  constructor
  · decide
  · decide

/-- **A comparison of strip with strip tells a round.** All the moments of the one are held against all the moments of the other, and it is counted in how many cases one output is alike. Once more round adds eight for each moment of the other. And the count of pairs that stand so many steps apart tells it too -/
theorem a_round_is_told : (∀ (i : Bool) (X Y : List (Bool × Bool)) (x : Bool × Bool), alikeIn i i (X ++ [x, turn (turn x)] ++ [turn x, turn (turn (turn x))]) Y = alikeIn i i X Y + 8 * Y.length) ∧
    pairsAt 0 ([(0, (true, true)), (1, (true, true))] ++ round 0) ≠ pairsAt 0 [(0, (true, true)), (1, (true, true))] := by
  refine ⟨fun i X Y x => ?_, by decide⟩
  rw [it_told_how_many i (X ++ [x, turn (turn x)]) Y (turn x), it_told_how_many]; ring

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.answers_at_once
#print axioms Minimal.Stages.Own.three_signs
#print axioms Minimal.Stages.Own.form_of_a_question
#print axioms Minimal.Stages.Own.told_apart_for_certain
#print axioms Minimal.Stages.Own.one_run_is_enough
#print axioms Minimal.Stages.Own.sixSteps_is_a_run
#print axioms Minimal.Stages.Own.sixteen_are_alike_only_to_themselves
#print axioms Minimal.Stages.Own.told_by_how_many
#print axioms Minimal.Stages.Own.pairs_apart_not_by_signals
#print axioms Minimal.Stages.Own.a_round_is_told
