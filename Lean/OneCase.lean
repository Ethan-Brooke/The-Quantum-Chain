/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperAsked

/-!
**Two ways that cancel leave nothing. That nothing tells how many there were then follows.**
Does it follow, for a device that forgets the order of the signals?
1. For one device it does (`one_case_is_enough`). It takes one case for each strip, and a device that can be taken back.
2. It doesn't reach how often an answer comes. No device with finitely many conditions that forgets the order can tell any two states apart for runs of every length (`no_finite_device`).
3. For how often an answer comes, something else does. Say only that where everything cancels no answer comes. With the pairs, and since no answer comes less often than never, two that cancel can then be left out anywhere (`nothing_tells_how_many`). So the form of quantum theory needs no more than that (`quantum_theorys_form_from_less`).
4. If the outputs act one at a time, it is enough to say it of strips that only go round (`rounds_are_enough`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- two moments of a strip that cancel -/
def two (m : Place n) : List (Place n) := [m, (m.1, turn (turn m.2))]
/-- moments that cancel two and two, and nothing else -/
def allCancel (G : List (Place n)) : List (Place n) := G.flatMap two

theorem two_cancel (m : Place n) : comes (two m) = 0 := by
  have := comes_cancels ([] : List (Place n)) m.1 m.2
  simpa [two, comes_nil] using this

/-! ## 1. One device -/

/-- how some moments leave a device -/
def Device.left (D : Device n) (F : List (Place n)) : D.Cond := (signals F).foldl D.gets D.first
/-- it forgets the order: lists of moments whose signals differ in their order alone leave it the same -/
def Device.Forgets (D : Device n) : Prop := ∀ F G : List (Place n), (signals F).Perm (signals G) → D.left F = D.left G

theorem signals_two (F G : List (Place n)) : signals (F ++ G) = signals F ++ signals G := by simp [signals]
theorem left_two (D : Device n) (F G : List (Place n)) : D.left (F ++ G) = (signals G).foldl D.gets (D.left F) := by rw [Device.left, signals_two, List.foldl_append]; rfl

/-- two that cancel give the same four signals wherever the strip stands -/
theorem same_four (a : Fin n) (x y : Bool × Bool) : (signals (two (a, x))).Perm (signals (two (a, y))) :=
  (what_the_signals_tell _ _).2 ⟨by rw [two_cancel, two_cancel], fun b => by simp [two, often, List.countP_cons]⟩

/-- **The step, for a moment of one strip.** Let a device forget the order, and let what each signal does be such that it can be taken back. If it misses two cancelling moments of a strip in one case, it misses any two of that strip in every case -/
theorem one_case_is_enough (D : Device n) (h : D.Forgets) (back : ∀ s, Function.Injective fun c => D.gets c s) (a : Fin n) (F : List (Place n)) (x : Bool × Bool)
    (one : D.left (F ++ two (a, x)) = D.left F) (G : List (Place n)) (y : Bool × Bool) : D.left (G ++ two (a, y)) = D.left G := by
  have inj : ∀ L : List (Signal n), Function.Injective fun c => L.foldl D.gets c := fun L => by
    induction L with
    | nil => exact fun _ _ e => e
    | cons s L ih => exact fun c d e => back s (ih e)
  have start : D.left (two (a, x)) = D.first := by
    have e : D.left (two (a, x) ++ F) = D.left F := (h _ _ (by rw [signals_two, signals_two]; exact List.perm_append_comm)).trans one
    rw [left_two] at e; exact inj (signals F) e
  calc D.left (G ++ two (a, y)) = D.left (two (a, y) ++ G) := h _ _ (by rw [signals_two, signals_two]; exact List.perm_append_comm)
    _ = (signals G).foldl D.gets (D.left (two (a, x))) := by rw [left_two, h _ _ (same_four a y x)]
    _ = D.left G := by rw [start]; rfl

/-- counts, by three, the moments of the second strip -/
def countsSecond : Device 2 := ⟨ZMod 3, 0, fun c s => if s.1 = (1, true) then c + 1 else c⟩
/-- tells whether there has been any moment -/
def anyYet : Device 1 := ⟨Bool, false, fun _ _ => true⟩

theorem countsSecond_left (F : List (Place 2)) : countsSecond.left F = (((signals F).countP fun s => s.1 = (1, true) : ℕ) : ZMod 3) := by
  have c3 : ∀ (L : List (Signal 2)) (c : ZMod 3), L.foldl (fun c s => if s.1 = (1, true) then c + 1 else c) c = c + ((L.countP fun s => s.1 = (1, true) : ℕ) : ZMod 3) := fun L => by
    induction L with
    | nil => intro c; simp
    | cons s L ih =>
      intro c; rw [List.foldl_cons, ih, List.countP_cons]
      by_cases e : s.1 = (1, true) <;> simp [e] <;> ring
  exact (c3 (signals F) 0).trans (zero_add _)
theorem anyYet_left (F : List (Place 1)) : anyYet.left F = !(signals F).isEmpty := by
  have a1 : ∀ (L : List (Signal 1)) (c : Bool), L.foldl (fun _ _ => true) c = (c || !L.isEmpty) := fun L => by
    induction L with
    | nil => intro c; simp
    | cons s L ih => intro c; rw [List.foldl_cons, ih]; simp
  exact (a1 (signals F) false).trans (Bool.false_or _)

/-- **It takes a case for each strip, and the taking back.** A device that forgets the order and can be taken back misses two that cancel at the first strip, and not at the second. One that forgets the order and can't be taken back misses them in one case and not in another -/
theorem one_case_is_not_enough :
    (countsSecond.Forgets ∧ (∀ s, Function.Injective fun c => countsSecond.gets c s) ∧ (∀ F x, countsSecond.left (F ++ two (0, x)) = countsSecond.left F) ∧ countsSecond.left (two (1, (true, true))) ≠ countsSecond.left []) ∧
    anyYet.Forgets ∧ (∀ x y, anyYet.left ([(0, x)] ++ two (0, y)) = anyYet.left [(0, x)]) ∧ ∀ x, anyYet.left (two (0, x)) ≠ anyYet.left [] := by
  refine ⟨⟨fun F G p => ?_, fun s => ?_, fun F x => ?_, ?_⟩, fun F G p => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [countsSecond_left, countsSecond_left, p.countP_eq]
  · show Function.Injective fun c : ZMod 3 => if s.1 = (1, true) then c + 1 else c
    by_cases k : s.1 = (1, true)
    · simp only [k, if_true]; exact add_left_injective 1
    · simp only [k, if_false]; exact fun _ _ e => e
  · rw [countsSecond_left, countsSecond_left, signals_two, List.countP_append]
    have : (signals (two ((0 : Fin 2), x))).countP (fun s => decide (s.1 = (1, true))) = 0 := by simp [two, signals]
    rw [this, add_zero]
  · rw [countsSecond_left, countsSecond_left]
    show ((2 : ℕ) : ZMod 3) ≠ ((0 : ℕ) : ZMod 3); decide
  · rw [anyYet_left, anyYet_left]; congr 1
    rcases hF : signals F with _ | ⟨s, L⟩
    · rw [hF] at p; rw [p.symm.eq_nil]
    · rcases hG : signals G with _ | ⟨t, M⟩
      · rw [hF, hG] at p; exact absurd p.eq_nil (by simp)
      · rfl
  · rw [anyYet_left, anyYet_left]; rfl
  · rw [anyYet_left, anyYet_left]; show (true : Bool) ≠ false; decide

/-! ## 2. No finite device tells states apart for runs of every length -/

/-- the same moments over and over -/
def over (k : ℕ) (F : List (Place n)) : List (Place n) := (List.replicate k F).flatten
theorem over_count (k : ℕ) (F : List (Place n)) (s : Signal n) : (signals (over k F)).count s = k * (signals F).count s := by
  induction k with
  | zero => simp [over, signals]
  | succ k ih => rw [over, List.replicate_succ, List.flatten_cons, ← over, signals_two, List.count_append, ih]; ring
theorem over_comes (k : ℕ) (F : List (Place n)) : comes (over k F) = (k : ℂ) • comes F := by
  induction k with
  | zero => simp [over, comes_nil]
  | succ k ih => rw [over, List.replicate_succ, List.flatten_cons, ← over, comes_two, ih]; push_cast; rw [add_smul, one_smul, add_comm]
/-- every moment half a round on -/
def opposite (F : List (Place n)) : List (Place n) := allOn (allOn F)
theorem opposite_comes (F : List (Place n)) : comes (opposite F) = - comes F := by rw [opposite, Count.comes_turned, Count.comes_turned, smul_smul, I_mul_I, neg_one_smul]

theorem comes_round_again {H : Type} [Finite H] (f : H → H) : ∃ M : ℕ, 0 < M ∧ ∀ q, 0 < q → f^[M * q + M * q] = f^[M * q] := by
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => f^[k]
  wlog l : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt l
  have one : ∀ m, i ≤ m → f^[m + (p + 1)] = f^[m] := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show i + k + (p + 1) = k + (i + p + 1) by ring, Function.iterate_add, ← e, ← Function.iterate_add, add_comm]
  have many : ∀ k m, i ≤ m → f^[m + k * (p + 1)] = f^[m] := fun k => by
    induction k with
    | zero => intro m _; simp
    | succ k ih => intro m hm; rw [show m + (k + 1) * (p + 1) = (m + k * (p + 1)) + (p + 1) by ring, one _ (by omega), ih m hm]
  refine ⟨(i + 1) * (p + 1), by positivity, fun q hq => ?_⟩
  have := many ((i + 1) * q) ((i + 1) * (p + 1) * q) (by nlinarith [Nat.mul_le_mul (Nat.le_mul_of_pos_right (i + 1) (Nat.succ_pos p)) hq])
  rwa [show (i + 1) * q * (p + 1) = (i + 1) * (p + 1) * q by ring] at this

/-- **No device with finitely many conditions that forgets the order can tell any two states apart, for runs of every length.** Of any two states there are lists of moments, as large as each other, that leave it the same. So the shares of quantum theory can't be read from one such device, for they don't go by the size -/
theorem no_finite_device (D : Device n) [Finite D.Cond] (h : D.Forgets) (F G : List (Place n)) :
    ∃ (N : ℕ) (F' G' : List (Place n)), 0 < N ∧ comes F' = (N : ℂ) • comes F ∧ comes G' = (N : ℂ) • comes G ∧ (∀ a, often a F' = often a G' + N * often a F - N * often a G) ∧ D.left F' = D.left G' := by
  obtain ⟨M, M0, hM⟩ := comes_round_again fun c => (signals F).foldl D.gets c
  obtain ⟨K, K0, hK⟩ := comes_round_again fun c => (signals G).foldl D.gets c
  have fold : ∀ (E : List (Place n)) (k : ℕ) (c : D.Cond), (signals (over k E)).foldl D.gets c = (fun c => (signals E).foldl D.gets c)^[k] c := fun E k => by
    induction k with
    | zero => intro c; simp [over, signals]
    | succ k ih => intro c; rw [over, List.replicate_succ, List.flatten_cons, ← over, signals_two, List.foldl_append, ih, Function.iterate_succ_apply]
  have drop : ∀ (E R : List (Place n)) (N : ℕ), ((fun c => (signals E).foldl D.gets c)^[N + N] = (fun c => (signals E).foldl D.gets c)^[N]) → D.left (R ++ over (N + N) E) = D.left (R ++ over N E) := fun E R N e => by
    rw [left_two, left_two, fold, fold, e]
  let N := M * K
  let R := over N (opposite F) ++ over N (G ++ opposite G)
  let S := over N (opposite G) ++ over N (F ++ opposite F)
  have oc : ∀ k a (E : List (Place n)), often a (over k E) = k * often a E := fun k a E => by
    induction k with
    | zero => simp [over, often]
    | succ k ih => rw [over, List.replicate_succ, List.flatten_cons, ← over, often, List.countP_append, ← often, ← often, ih]; ring
  have o2 : ∀ a (E E' : List (Place n)), often a (E ++ E') = often a E + often a E' := fun a E E' => List.countP_append
  have oo : ∀ a (E : List (Place n)), often a (opposite E) = often a E := fun a E => by simp [often, opposite, allOn, List.countP_map, Function.comp_def]
  refine ⟨N, R ++ over (N + N) F, S ++ over (N + N) G, Nat.mul_pos M0 K0, ?_, ?_, fun a => ?_, ?_⟩
  · simp only [R, comes_two, over_comes, opposite_comes]; push_cast; module
  · simp only [S, comes_two, over_comes, opposite_comes]; push_cast; module
  · simp only [R, S, o2, oc, oo]; have : N * often a G ≤ N * (often a F + often a F) + N * often a G := Nat.le_add_left _ _
    have e : N * often a F + N * (often a G + often a G) + (N + N) * often a F = (N * often a G + N * (often a F + often a F) + (N + N) * often a G) + N * often a F - N * often a G := by
      rw [show N * often a G + N * (often a F + often a F) + (N + N) * often a G + N * often a F = (N * often a F + N * (often a G + often a G) + (N + N) * often a F) + N * often a G by ring, Nat.add_sub_cancel]
    exact e
  · rw [drop F R N (hM K K0), drop G S N (by simpa [N, mul_comm] using hK M M0)]
    refine h _ _ (List.perm_iff_count.2 fun s => ?_)
    simp only [R, S, signals_two, List.count_append, over_count]; ring

/-! ## 3. How often an answer comes: where everything cancels, no answer comes. The rest follows -/

section HowOften
variable (often : List (Place n) → ℝ) (order : ∀ F G : List (Place n), F.Perm G → often F = often G)
  (pairs : ∀ A B C : List (Place n), often (A ++ B ++ C) + often A + often B + often C = often (A ++ B) + often (A ++ C) + often (B ++ C))
  (dark : ∀ G : List (Place n), often (allCancel G) = 0)
include order pairs dark

/-- what two that cancel have together with something else is the same as nothing, once it is so for each moment -/
theorem from_each (each : ∀ m k : Place n, often (two m ++ [k]) = often [k]) (F : List (Place n)) (m : Place n) : often (F ++ two m) = often F := by
  have z : often [] = 0 := dark []
  have t : often (two m) = 0 := by simpa [allCancel] using dark [m]
  rw [order _ _ List.perm_append_comm]
  induction F with
  | nil => simpa [z] using t
  | cons k F ih =>
    have p := pairs (two m) [k] F
    rw [List.append_assoc, List.singleton_append] at p
    rw [each m k, ih, t] at p; linarith

/-- **Where everything cancels no answer comes. So nothing tells how many there were.** With the pairs, and since nothing changes when all is turned alike: two moments that cancel can be left out anywhere -/
theorem nothing_tells_how_many (relational : ∀ F : List (Place n), often (allOn F) = often F) (F : List (Place n)) (m : Place n) : often (F ++ two m) = often F := by
  refine from_each often order pairs dark (fun m k => ?_) F m
  have t : ∀ m, often (two m) = 0 := fun m => by simpa [allCancel] using dark [m]
  have tt : often (two m ++ two k) = 0 := by simpa [allCancel] using dark [m, k]
  have half : often (two m ++ [(k.1, turn (turn k.2))]) = often (two m ++ [k]) := by
    rw [← relational (two m ++ [k]), ← relational (allOn _)]
    refine order _ _ ?_
    have four : ∀ x : Bool × Bool, turn (turn (turn (turn x))) = x := by decide
    simp only [two, allOn, List.map_append, List.map_cons, List.map_nil, four]
    exact (List.Perm.swap _ _ _)
  have one : often [(k.1, turn (turn k.2))] = often [k] := by rw [← relational [k], ← relational (allOn _)]; rfl
  have p := pairs (two m) [k] [(k.1, turn (turn k.2))]
  have e : two m ++ [k] ++ [(k.1, turn (turn k.2))] = two m ++ two k := by simp [two]
  have e' : [k] ++ [(k.1, turn (turn k.2))] = two k := rfl
  rw [e, tt, e', t m, t k, half, one] at p; linarith

/-- The same without turning all alike: it is enough that no answer comes less often than never -/
theorem or_since_none_comes_less_than_never (least : ∀ F : List (Place n), 0 ≤ often F) (F : List (Place n)) (m : Place n) : often (F ++ two m) = often F := by
  have z : often [] = 0 := dark []
  have t : ∀ m, often (two m) = 0 := fun m => by simpa [allCancel] using dark [m]
  have grow : ∀ (m : Place n) (k : ℕ) (H : List (Place n)), often (allCancel (List.replicate k m) ++ H) = often H + k * (often (two m ++ H) - often H) := fun m k H => by
    induction k with
    | zero => simp [allCancel]
    | succ k ih =>
      have e : allCancel (List.replicate (k + 1) m) = two m ++ allCancel (List.replicate k m) := by simp [allCancel, List.replicate_succ]
      have p := pairs (two m) (allCancel (List.replicate k m)) H
      rw [← e, dark, dark, t, ih] at p; push_cast; linarith
  have up : ∀ (m : Place n) H, often H ≤ often (two m ++ H) := fun m H => by
    by_contra l; rw [not_le] at l
    obtain ⟨k, hk⟩ := exists_nat_gt (often H / (often H - often (two m ++ H)))
    rw [div_lt_iff₀ (by linarith)] at hk
    have := least (allCancel (List.replicate k m) ++ H); rw [grow] at this; nlinarith
  refine from_each often order pairs dark (fun m' k => ?_) F m
  have p := pairs (two m') [k] [(k.1, turn (turn k.2))]
  have tt : often (two m' ++ two k) = 0 := by simpa [allCancel] using dark [m', k]
  have e : two m' ++ [k] ++ [(k.1, turn (turn k.2))] = two m' ++ two k := by simp [two]
  have e' : [k] ++ [(k.1, turn (turn k.2))] = two k := rfl
  rw [e, tt, e', t m', t k] at p
  have := up m' [k]; have := up m' [(k.1, turn (turn k.2))]; linarith

end HowOften

/-- **The form of quantum theory, from less.** In place of "two that cancel can be left out anywhere" it is enough that where everything cancels no answer comes -/
theorem quantum_theorys_form_from_less {O : Type} [Fintype O] (ν : O → List (Place n) → ℝ) (order : ∀ o F G, F.Perm G → ν o F = ν o G)
    (pairs : ∀ o A B C, ν o (A ++ B ++ C) + ν o A + ν o B + ν o C = ν o (A ++ B) + ν o (A ++ C) + ν o (B ++ C))
    (dark : ∀ o G, ν o (allCancel G) = 0) (relational : ∀ o F, ν o (allOn F) = ν o F) (least : ∀ o F, 0 ≤ ν o F)
    (stepped : ∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) (exchanged : ∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) :
    (∃ B : O → Matrix (Fin n) (Fin n) ℂ, (∃ c : ℝ, ∑ o, (B o)ᴴ * B o = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ o F, ν o F = (star (comes F) ⬝ᵥ ((B o)ᴴ * B o) *ᵥ comes F).re) ∧
    ∀ {D : Type} [Fintype D] [DecidableEq D] (run : D → List (Place n)) (guess : O → D),
      ∑ d, (∑ o with guess o = d, ν o (run d)) / (∑ o, ν o (run d)) ≤ n := by
  let Q : Question n O := ⟨fun o => ⟨⟨ν o, order o, fun A B C => by rw [pairs, show ν o [] = 0 from dark o [], add_zero], fun F s x => nothing_tells_how_many (ν o) (order o) (pairs o) (dark o) (relational o) F (s, x), relational o, dark o []⟩, least o⟩, stepped, exchanged⟩
  exact ⟨Q.quantum_theorys_form, fun run guess => Q.no_way_of_asking_does_better run guess⟩

/-- **It is less, and it can't be left out.** What can be left out anywhere gives no answer when it is all there is. And the count of the pairs of moments at which two strips stand so many steps apart keeps all the rest, and does answer where everything cancels -/
theorem it_cant_be_left_out :
    (∀ often : List (Place n) → ℝ, often [] = 0 → (∀ F m, often (F ++ two m) = often F) → ∀ G, often (allCancel G) = 0) ∧
    pairsAt 0 (allCancel [(0, (true, true)), (1, (true, true))]) ≠ 0 := by
  refine ⟨fun often z c G => ?_, by decide⟩
  have : ∀ G F : List (Place n), often (F ++ allCancel G) = often F := fun G => by
    induction G with
    | nil => intro F; simp [allCancel]
    | cons m G ih => intro F; rw [show allCancel (m :: G) = two m ++ allCancel G from rfl, ← List.append_assoc, ih, c]
  simpa [z] using this G []

/-! ## 4. It is enough to say it of strips that only go round -/

/-- each of some strips goes once round by itself -/
def goRound (L : List (Fin n)) : List (Place n) := L.flatMap fun a => two (a, (true, true)) ++ two (a, turn (true, true))

/-- **Strips that only go round give no answer. That is enough,** if the outputs act one at a time and their order isn't told -/
theorem rounds_are_enough (often' : List (Place n) → ℝ) (same : ∀ F G : List (Place n), (signals F).Perm (signals G) → often' F = often' G)
    (pairs : ∀ A B C : List (Place n), often' (A ++ B ++ C) + often' A + often' B + often' C = often' (A ++ B) + often' (A ++ C) + often' (B ++ C))
    (rounds : ∀ L : List (Fin n), often' (goRound L) = 0) (G : List (Place n)) : often' (allCancel G) = 0 := by
  have c0 : ∀ G : List (Place n), comes (allCancel G) = 0 := fun G => by
    induction G with
    | nil => rfl
    | cons m G ih => rw [show allCancel (m :: G) = two m ++ allCancel G from rfl, comes_two, two_cancel, ih, add_zero]
  have r0 : ∀ L : List (Fin n), comes (goRound L) = 0 := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [show goRound (a :: L) = two (a, (true, true)) ++ two (a, turn (true, true)) ++ goRound L from rfl, comes_two, comes_two, two_cancel, two_cancel, ih, add_zero, add_zero]
  have o1 : ∀ (b : Fin n) (F G : List (Place n)), often b (F ++ G) = often b F + often b G := fun b F G => List.countP_append
  have o2 : ∀ b (m : Place n), often b (two m) = if m.1 = b then 2 else 0 := fun b m => by by_cases e : m.1 = b <;> simp [two, often, List.countP_cons, e]
  have cr : ∀ (b : Fin n) (G : List (Place n)), often b (goRound (G.map Prod.fst)) = often b (allCancel G) + often b (allCancel G) := fun b G => by
    induction G with
    | nil => rfl
    | cons m G ih =>
      rw [show goRound ((m :: G).map Prod.fst) = two (m.1, (true, true)) ++ two (m.1, turn (true, true)) ++ goRound (G.map Prod.fst) from rfl, show allCancel (m :: G) = two m ++ allCancel G from rfl, o1, o1, o1, ih, o2, o2, o2]; dsimp only; ring
  have twice : ∀ G : List (Place n), often' (allCancel G ++ allCancel G) = 0 := fun G => by
    rw [← rounds (G.map Prod.fst)]
    exact same _ _ ((what_the_signals_tell _ _).2 ⟨by rw [comes_two, c0, r0, add_zero], fun b => by rw [o1, cr]⟩)
  have z : often' [] = 0 := rounds []
  have a := twice G
  have b := twice (G ++ G)
  rw [show allCancel (G ++ G) = allCancel G ++ allCancel G by simp [allCancel]] at b
  generalize allCancel G = C at a b
  have p1 := pairs C C C
  have p2 := pairs (C ++ C) C C
  rw [show C ++ C ++ C ++ C = C ++ C ++ (C ++ C) by simp, b] at p2
  linarith

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.one_case_is_enough
#print axioms Minimal.Stages.Own.one_case_is_not_enough
#print axioms Minimal.Stages.Own.no_finite_device
#print axioms Minimal.Stages.Own.nothing_tells_how_many
#print axioms Minimal.Stages.Own.or_since_none_comes_less_than_never
#print axioms Minimal.Stages.Own.quantum_theorys_form_from_less
#print axioms Minimal.Stages.Own.it_cant_be_left_out
#print axioms Minimal.Stages.Own.rounds_are_enough
