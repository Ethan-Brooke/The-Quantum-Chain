/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperPairs

/-!
**What the operations alone can do, what can be undone, and what a single query or record does not secure.**
1. What steps and exchanges can do by themselves. Each run of them turns the places' numbers by powers of `i` and changes their places, and that is all. There are few such, and none comes near a matrix with an entry between nought and one.
2. What is left when only the order of whole moments is lost. One number more for each strip than when the order of the signals is lost. With it one can ask what quantum theory doesn't let one ask.
3. What can be undone, and by whom. One way back serves for every page at once, wherever nothing new was recorded. And a run is told apart from every other start exactly when it asks nothing.
4. One query at the end can break the pairs.
5. That a step makes no difference to the total can't be left out either.
-/

set_option autoImplicit false

/-! ## 1. What steps and exchanges can do -/

namespace Simple
open Matrix Complex
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin n))

/-- **Each run is an exchange of places and a turn at each.** One entry in each row and each column, and it is a power of `i` -/
theorem a_run_is (u : List (Step n m)) : ∃ (ρ : Equiv.Perm (Fin n)) (k : Fin n → ℕ), M σ u = of fun a b => if b = ρ a then I ^ k a else 0 := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨1, fun _ => 0, ?_⟩
    ext a b; simp [M, Matrix.one_apply, eq_comm]
  | append_singleton u s ih =>
    obtain ⟨ρ, k, h⟩ := ih
    have e : M σ (u ++ [s]) = M1 σ s * M σ u := by simp [M]
    rcases s with r | j
    · refine ⟨ρ, fun a => if a = r then k a + 1 else k a, ?_⟩
      ext a b; rw [e, h, M1, diagonal_mul, of_apply, of_apply]
      by_cases q : a = r <;> by_cases p : b = ρ a <;> simp [q, p, pow_succ'] 
    · refine ⟨(σ j).trans ρ, fun a => k (σ j a), ?_⟩
      ext a b; rw [e, h, M1, mul_apply]
      rw [Finset.sum_eq_single (σ j a) (fun c _ ne => by simp [ne]) (fun q => absurd (Finset.mem_univ _) q)]
      simp only [of_apply, if_true, one_mul, Equiv.trans_apply]
      by_cases q : b = ρ (σ j a)
      · exact (if_pos q).trans (if_pos q).symm
      · exact (if_neg q).trans (if_neg q).symm

/-- **There are few of them:** at most `4 ^ n` times `n!`, however long the runs -/
theorem few_runs : (Set.range (M σ)).ncard ≤ n.factorial * 4 ^ n := by
  let f : Equiv.Perm (Fin n) × (Fin n → Fin 4) → Matrix (Fin n) (Fin n) ℂ := fun q => of fun a b => if b = q.1 a then I ^ (q.2 a).val else 0
  have sub : Set.range (M σ) ⊆ Set.range f := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨ρ, k, h⟩ := a_run_is σ u
    refine ⟨(ρ, fun a => ⟨k a % 4, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    rw [h]; ext a b; simp only [f, of_apply]
    split_ifs
    · conv_rhs => rw [← Nat.div_add_mod (k a) 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
    · rfl
  calc (Set.range (M σ)).ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard sub (Set.finite_range f)
    _ ≤ Nat.card (Equiv.Perm (Fin n) × (Fin n → Fin 4)) := by rw [← Set.image_univ, ← Set.ncard_univ]; exact Set.ncard_image_le Set.finite_univ
    _ = n.factorial * 4 ^ n := by simp [Nat.card_eq_fintype_card, Fintype.card_perm]

/-- **And none comes near a matrix with an entry between nought and one.** Whatever run it is, and by whatever phase the other is turned, they differ at that entry by as much as the entry differs from nought or from one -/
theorem never_near (u : List (Step n m)) (V : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : ‖c‖ = 1) (a b : Fin n) : min ‖V a b‖ (1 - ‖V a b‖) ≤ ‖M σ u a b - c * V a b‖ := by
  obtain ⟨ρ, k, h⟩ := a_run_is σ u
  have v : ‖c * V a b‖ = ‖V a b‖ := by rw [norm_mul, hc, one_mul]
  rw [h, of_apply]
  split_ifs
  · refine (min_le_right _ _).trans ?_
    have := norm_sub_norm_le (I ^ k a) (c * V a b)
    rwa [norm_pow, norm_I, one_pow, v] at this
  · refine (min_le_left _ _).trans ?_
    rw [zero_sub, norm_neg, v]

end Simple

/-! ## 3. What can be undone -/

namespace Minimal
open Simple (Bits step)
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

instance : Finite (Page n) := Finite.of_injective (fun P : Page n => (P.ring, P.book)) fun P Q h => Page.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem a_step_book (s : Simple.Step (n + 1) m) (P : Page n) : (cross σ (.hold s) P).book = P.book := by
  by_cases h : Stopped σ P.book (.hold s : Line n m)
  · rw [show cross σ (.hold s) P = held (.hold s : Line n m) P from if_pos h, held_book]
  · rw [show cross σ (.hold s) P = { P with ring := step σ s P.ring } from if_neg h]

/-- two pages never become one by a step, whatever is recorded on them -/
theorem a_step_keeps_apart (s : Simple.Step (n + 1) m) : Function.Injective (cross σ (.hold s : Line n m)) := fun P Q h => by
  have b : P.book = Q.book := by rw [← a_step_book σ s P, h, a_step_book]
  by_cases d : Stopped σ P.book (.hold s : Line n m)
  · rw [show cross σ (.hold s) P = held (.hold s : Line n m) P from if_pos d, show cross σ (.hold s) Q = held (.hold s : Line n m) Q from if_pos (b ▸ d)] at h
    rw [← held_twice (.hold s : Line n m) P, h, held_twice]
  · rw [show cross σ (.hold s) P = { P with ring := step σ s P.ring } from if_neg d, show cross σ (.hold s) Q = { Q with ring := step σ s Q.ring } from if_neg (b ▸ d)] at h
    obtain ⟨k, hk⟩ := a_step_comes_home σ s
    have r : step σ s P.ring = step σ s Q.ring := congrArg Page.ring h
    exact Page.ext (by rw [← hk P.ring, r, hk]) b

/-- a run asks nothing: there is no record line in it -/
def AsksNothing (w : List (Line n m)) : Prop := ∀ o, Line.record o ∉ w

theorem asks_nothing_apart (w : List (Line n m)) (q : AsksNothing w) : Function.Injective (run σ w) ∧ ∀ P, (run σ w P).book = P.book := by
  induction w with
  | nil => exact ⟨fun _ _ h => h, fun _ => rfl⟩
  | cons ℓ w ih =>
    have i := ih fun o h => q o (List.mem_cons_of_mem _ h)
    cases ℓ with
    | hold s => exact ⟨fun P Q h => a_step_keeps_apart σ s (i.1 h), fun P => (i.2 _).trans (a_step_book σ s P)⟩
    | record o => exact absurd List.mem_cons_self (q o)

/-- the steps and exchanges of a run, without its questions -/
def moves : List (Line n m) → List (Line n m)
  | [] => []
  | .hold s :: w => .hold s :: moves w
  | .record _ :: w => moves w

theorem moves_ask_nothing : ∀ w : List (Line n m), AsksNothing (moves w)
  | [] => fun _ h => by simp [moves] at h
  | .hold s :: w => fun o h => by rcases List.mem_cons.1 h with h | h <;> [exact nomatch h; exact moves_ask_nothing w o h]
  | .record _ :: w => moves_ask_nothing w

/-- where nothing new is recorded the questions may as well not have been asked -/
theorem moves_do (w : List (Line n m)) : ∀ P : Page n, (run σ w P).book = P.book → run σ (moves w) P = run σ w P := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons ℓ w ih =>
    intro P h; rw [run_cons] at h ⊢
    have b : (cross σ ℓ P).book = P.book := Finset.Subset.antisymm (h ▸ the_book_only_grows σ w _) (book_cross σ ℓ P)
    cases ℓ with
    | hold s => rw [moves, run_cons]; exact ih _ (h.trans b.symm)
    | record o =>
      have e : cross σ (.record o) P = P := by
        by_cases d : P.shows o
        · have : cross σ (.record o) P = { P with book := insert o P.book } := by rw [cross, if_neg (show ¬ Stopped σ P.book (.record o) from fun h => h)]; exact if_pos d
          rw [this] at b ⊢; exact Page.ext rfl b
        · rw [cross, if_neg (show ¬ Stopped σ P.book (.record o) from fun h => h)]; exact if_neg d
      rw [moves, e]; rw [e] at h; exact ih P h

theorem run_again (u : List (Line n m)) (k : ℕ) (P : Page n) : run σ (List.replicate k u).flatten P = (run σ u)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, run_append, ih, Function.iterate_succ_apply]

/-- **One way back for all.** To every run there is one other that takes back whatever that run has done, on every page on which it recorded nothing new. It need not be known which page it was, nor what stood in the book -/
theorem one_way_back (w : List (Line n m)) : ∃ w' : List (Line n m), ∀ P : Page n, (∃ v, run σ v (run σ w P) = P) ↔ run σ w' (run σ w P) = P := by
  obtain ⟨inj, -⟩ := asks_nothing_apart σ (moves w) (moves_ask_nothing w)
  let e : Equiv.Perm (Page n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  have E : ∀ k P, (e ^ k) P = (run σ (moves w))^[k] P := fun k P => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  refine ⟨(List.replicate (orderOf e - 1) (moves w)).flatten, fun P => ⟨fun h => ?_, fun h => ⟨_, h⟩⟩⟩
  have b := (undone_exactly_when_nothing_new_is_recorded σ w P).1 h
  rw [← moves_do σ w P b, run_again, ← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (orderOf_pos e), ← E, pow_orderOf_eq_one]; rfl

theorem the_first_question (w : List (Line n m)) : (¬ AsksNothing w) → ∃ u o v, w = u ++ .record o :: v ∧ AsksNothing u := by
  induction w with
  | nil => exact fun h => absurd (fun _ q => by simp at q) h
  | cons ℓ w ih =>
    intro h
    cases ℓ with
    | record o => exact ⟨[], o, w, rfl, fun _ q => by simp at q⟩
    | hold s =>
      obtain ⟨u, o, v, rfl, q⟩ := ih fun q => h fun o p => by rcases List.mem_cons.1 p with p | p <;> [exact nomatch p; exact q o p]
      exact ⟨.hold s :: u, o, v, rfl, fun o p => by rcases List.mem_cons.1 p with p | p <;> [exact nomatch p; exact q o p]⟩

/-- **A run that asks makes two pages into one.** On the first nothing is recorded, and on the second one output is, and truly. Afterwards nothing tells which it was -/
theorem asking_forgets (w : List (Line n m)) (q : ¬ AsksNothing w) : ∃ P Q : Page n, P.True ∧ Q.True ∧ P.book = ∅ ∧ Q.book.card = 1 ∧ run σ w P = run σ w Q := by
  obtain ⟨u, o, v, rfl, a⟩ := the_first_question w q
  obtain ⟨inj, bk⟩ := asks_nothing_apart σ u a
  let e : Equiv.Perm (Page n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  obtain ⟨r, x, lit⟩ : ∃ r x : Place, ∀ b, side b (told r x) = true := by decide
  let Y : Finset (Output n) → Page n := fun B => ⟨Fin.cases r fun _ => x, B⟩
  have sh : ∀ B o, (Y B).shows o = true := fun B o => lit o.2
  have back : ∀ Z : Page n, Z.True → (e.symm Z).True ∧ (e.symm Z).book = Z.book ∧ run σ u (e.symm Z) = Z := fun Z t => by
    have h : run σ u (e.symm Z) = Z := e.apply_symm_apply Z
    have b : (e.symm Z).book = Z.book := by rw [← bk (e.symm Z), h]
    refine ⟨fun o ho => ?_, b, h⟩
    rw [← what_is_recorded_stays σ u (e.symm Z) o ho, h]; exact t o (b ▸ ho)
  have t : ∀ B, (Y B).True := fun B o _ => sh B o
  refine ⟨e.symm (Y ∅), e.symm (Y {o}), (back _ (t _)).1, (back _ (t _)).1, (back _ (t _)).2.1, by rw [(back _ (t _)).2.1]; rfl, ?_⟩
  rw [run_append, run_append, (back _ (t _)).2.2, (back _ (t _)).2.2, run_cons, run_cons]
  congr 1
  have c : ∀ B, cross σ (.record o) (Y B) = Y (insert o B) := fun B => by
    rw [cross, if_neg (show ¬ Stopped σ (Y B).book (.record o) from fun h => h)]; exact if_pos (sh B o)
  rw [c, c]; congr 1; simp

/-- **So a run keeps all starts apart exactly when it asks nothing** -/
theorem apart_exactly_when_it_asks_nothing (w : List (Line n m)) : Function.Injective (run σ w) ↔ AsksNothing w := by
  refine ⟨fun inj => ?_, fun q => (asks_nothing_apart σ w q).1⟩
  by_contra q
  obtain ⟨P, Q, -, -, p, c, h⟩ := asking_forgets σ w q
  rw [← inj h, p] at c; simp at c

end Minimal

/-! ## 2. When only the order of whole moments is lost -/

namespace Minimal.Stages.Own
open Matrix Complex
open Simple (turn val)
variable {n : ℕ}

/-- how often the two outputs of a strip stood alike, less how often they didn't -/
def alikeLess (a : Fin n) (F : List (Place n)) : ℤ := (F.map fun m => if m.1 = a then (if m.2.1 = m.2.2 then 1 else -1) else 0).sum
theorem alikeLess_two (a : Fin n) (F G : List (Place n)) : alikeLess a (F ++ G) = alikeLess a F + alikeLess a G := by simp [alikeLess]

def sg (b : Bool) : ℤ := if b then 1 else -1
/-- plus and minus one for each output, added up over the moments of a strip -/
def side1 (a : Fin n) (F : List (Place n)) : ℤ := (F.map fun m => if m.1 = a then sg m.2.1 else 0).sum
def side2 (a : Fin n) (F : List (Place n)) : ℤ := (F.map fun m => if m.1 = a then sg m.2.2 else 0).sum

theorem comes_sides (F : List (Place n)) (a : Fin n) : comes F a = (side1 a F : ℂ) + (side2 a F : ℂ) * I := by
  induction F with
  | nil => simp [comes, side1, side2]
  | cons m F ih =>
    rw [comes_cons, Pi.add_apply, ih, Pi.single_apply]
    obtain ⟨b, p, q⟩ := m
    by_cases h : b = a
    · subst h; cases p <;> cases q <;> simp [side1, side2, sg, val] <;> ring
    · simp [side1, side2, h, Ne.symm h]

/-- **four numbers for four places.** How often a strip stood at each of its places, from the four -/
theorem how_often_there (F : List (Place n)) (a : Fin n) (p q : Bool) : 4 * (F.count (a, (p, q)) : ℤ) = often a F + sg p * side1 a F + sg q * side2 a F + sg p * sg q * alikeLess a F := by
  induction F with
  | nil => simp [often, side1, side2, alikeLess]
  | cons m F ih =>
    rw [List.count_cons]; push_cast; rw [mul_add, ih]
    obtain ⟨b, r, s⟩ := m
    by_cases h : b = a
    · subst h; cases p <;> cases q <;> cases r <;> cases s <;> simp [often, side1, side2, alikeLess, sg] <;> ring
    · simp [often, side1, side2, alikeLess, h]

/-- **What is left when only the order of the moments is lost:** what is left when the order of the signals is lost, and one number more for each strip. It says how often its two outputs stood alike -/
theorem whole_moments_tell (F G : List (Place n)) : F.Perm G ↔ (comes F = comes G ∧ ∀ a, often a F = often a G) ∧ ∀ a, alikeLess a F = alikeLess a G := by
  constructor
  · exact fun p => ⟨(what_the_signals_tell F G).1 (signals_perm p), fun a => (p.map _).sum_eq⟩
  · rintro ⟨⟨c, o⟩, x⟩
    refine List.perm_iff_count.2 fun m => ?_
    obtain ⟨a, p, q⟩ := m
    have e := congrFun c a; rw [comes_sides, comes_sides] at e
    have r := congrArg Complex.re e; have j := congrArg Complex.im e
    simp at r j
    have r' : side1 a F = side1 a G := by exact_mod_cast r
    have j' : side2 a F = side2 a G := by exact_mod_cast j
    have := (how_often_there F a p q).trans (((by rw [o, x, r', j'] : _ = _)).trans (how_often_there G a p q).symm)
    omega

theorem alikeLess_round (b a : Fin n) : alikeLess b (round a) = 0 := by
  by_cases h : a = b <;> simp [alikeLess, round, two, turn, h]
theorem alikeLess_all (b : Fin n) (F : List (Place n)) : alikeLess b (allOn F) = -alikeLess b F := by
  induction F with
  | nil => simp [alikeLess, allOn]
  | cons m F ih =>
    obtain ⟨a, p, q⟩ := m
    simp only [alikeLess, allOn, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
    by_cases h : a = b <;> cases p <;> cases q <;> simp [turn, h] <;> ring
theorem alikeLess_one (b s : Fin n) (F : List (Place n)) : alikeLess b (oneOn s F) = if b = s then -alikeLess b F else alikeLess b F := by
  let f : Place n → ℤ := fun m => if m.1 = b then (if m.2.1 = m.2.2 then 1 else -1) else 0
  have e : ∀ m : Place n, f (if m.1 = s then (m.1, turn m.2) else m) = if b = s then -f m else f m := by
    rintro ⟨a, p, q⟩
    by_cases h : a = s
    · subst h
      by_cases k : a = b
      · subst k; cases p <;> cases q <;> simp [f, turn]
      · simp [f, k]
    · by_cases k : a = b
      · subst k; simp [f, h]
      · simp [f, h, k]
  induction F with
  | nil => simp [alikeLess, oneOn]
  | cons m F ih =>
    show f (if m.1 = s then (m.1, turn m.2) else m) + alikeLess b (oneOn s F) = if b = s then -(f m + alikeLess b F) else f m + alikeLess b F
    rw [e, ih]; split_ifs <;> ring
theorem alikeLess_swap (b s t : Fin n) (F : List (Place n)) : alikeLess b (swapped s t F) = alikeLess (Equiv.swap s t b) F := by
  have : ∀ a, Equiv.swap s t a = b ↔ a = Equiv.swap s t b := fun a => ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp only [alikeLess, swapped, List.map_map]; congr 1; refine List.map_congr_left fun m _ => ?_
  simp [this m.1]

/-- **And that is enough to beat quantum theory.** A way of asking after the two strips of an occupant. It loses the order of whole moments, doesn't notice a round, sees no common turn, keeps the pairs, and steps and exchanges leave its total alone. It tells for certain if the strips stand an even or an odd number of steps apart -/
theorem even_or_odd : ∃ ν : Fin 2 → List (Place 2) → ℝ, (∀ o, InPairs (ν o)) ∧ (∀ o F G, F.Perm G → ν o F = ν o G) ∧ (∀ o a F, ν o (F ++ round a) = ν o F) ∧ (∀ o F, ν o (allOn F) = ν o F) ∧ (∀ o F, 0 ≤ ν o F) ∧
    (∀ s F, ∑ o, ν o (oneOn s F) = ∑ o, ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
    ∀ (o : Fin 2) (x : Bool × Bool) (k : Fin 4), ν o [(0, x), (1, turn^[k.val] x)] = if k.val % 2 = o.val then 4 else 0 := by
  let ν : Fin 2 → List (Place 2) → ℝ := fun o F => ((alikeLess 0 F + (-1) ^ o.val * alikeLess 1 F : ℤ) : ℝ) ^ 2
  have two' : ∀ o : Fin 2, o = 0 ∨ o = 1 := by decide
  have tot : ∀ F, ∑ o, ν o F = 2 * ((alikeLess 0 F : ℝ) ^ 2 + (alikeLess 1 F : ℝ) ^ 2) := fun F => by simp only [ν, Fin.sum_univ_two]; push_cast; simp; ring
  refine ⟨ν, fun o A B C => ?_, fun o F G p => ?_, fun o a F => ?_, fun o F => ?_, fun o F => sq_nonneg _, fun s F => ?_, fun s t F => ?_, fun o x k => ?_⟩
  · simp only [ν, alikeLess_two]; push_cast; ring
  · have := ((whole_moments_tell F G).1 p).2; simp only [ν, this]
  · simp only [ν, alikeLess_two, alikeLess_round, add_zero]
  · simp only [ν, alikeLess_all]; push_cast; ring
  · rw [tot, tot, alikeLess_one, alikeLess_one]; split_ifs <;> push_cast <;> ring
  · rw [tot, tot, alikeLess_swap, alikeLess_swap]
    rcases two' s with rfl | rfl <;> rcases two' t with rfl | rfl <;> simp <;> ring
  · obtain ⟨p, q⟩ := x
    rcases two' o with rfl | rfl <;> fin_cases k <;> cases p <;> cases q <;> simp [ν, alikeLess, turn] <;> norm_num

/-- **No question can, once the order of the signals is lost too.** Mix the two even ways of standing half and half, or the two odd ones. Every answer comes to both mixtures equally often -/
theorem even_or_odd_is_no_question {ν : List (Place n) → ℝ} (p : InPairs ν) (h : NoTime ν) (rel : ∀ F, ν (allOn F) = ν F) (a b : Fin n) (x y : Bool × Bool) :
    ν [(a, x), (b, y)] + ν [(a, x), (b, turn (turn y))] = ν [(a, x), (b, turn y)] + ν [(a, x), (b, turn (turn (turn y)))] := by
  have one : ∀ z : Bool × Bool, ν [(a, x), (b, z)] + ν [(a, x), (b, turn (turn z))] = 2 * ν [(a, x)] + ν [(b, z)] + ν [(b, turn (turn z))] := fun z => by
    have e := p [(a, x)] [(b, z)] [(b, turn (turn z))]
    have c := once_round_more p h [(a, x)] (b, z)
    have c0 := once_round_more p h [] (b, z)
    simp only [two, List.nil_append, List.cons_append, List.singleton_append] at e c c0
    rw [c, c0, nothing_nothing p] at e; linarith
  have t : ∀ z : Bool × Bool, ν [(b, turn z)] = ν [(b, z)] := fun z => rel [(b, z)]
  rw [one y, one (turn y)]; have t0 := t y; have t1 := t (turn y); have t2 := t (turn (turn y)); linarith

/-! ## 4. One query -/

/-- a strip that is kept beside the system goes two steps for each moment, whatever is seen -/
def besides (F : List (Place n)) : Bool × Bool := F.foldl (fun m _ => turn (turn m)) (false, false)
/-- and its first output is asked once, at the end -/
def lit (F : List (Place n)) : ℝ := if (besides F).1 then 1 else 0

theorem besides_is (F : List (Place n)) : ∀ m : Bool × Bool, F.foldl (fun m _ => turn (turn m)) m = if F.length % 2 = 0 then m else turn (turn m) := by
  induction F with
  | nil => exact fun m => rfl
  | cons x F ih =>
    intro m; rw [List.foldl_cons, ih, List.length_cons]
    have four : ∀ m : Bool × Bool, turn (turn (turn (turn m))) = m := by decide
    rcases Nat.mod_two_eq_zero_or_one F.length with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), four]
theorem lit_is (F : List (Place n)) : lit F = if F.length % 2 = 1 then 1 else 0 := by
  rw [lit, besides, besides_is]
  rcases Nat.mod_two_eq_zero_or_one F.length with h | h <;> simp [h, turn]
theorem lit_long {F G : List (Place n)} (h : F.length % 2 = G.length % 2) : lit F = lit G := by rw [lit_is, lit_is, h]
theorem signals_long (F : List (Place n)) : (signals F).length = 2 * F.length := by
  induction F with
  | nil => rfl
  | cons m F ih => rw [signals, List.flatMap_cons, List.length_append, ← signals, ih]; simp; ring

/-- **One query and one record are no safeguard.** The strip kept beside is asked once, and at most one record is made. All that is asked of a question is kept, and that two that cancel can be left out as well. But the pairs are not -/
theorem one_query_breaks_the_pairs : NoTime (lit (n := 3)) ∧ (∀ F : List (Place 3), ∀ m, lit (F ++ two m) = lit F) ∧ (∀ F : List (Place 3), lit (allOn F) = lit F) ∧ (∀ F : List (Place 3), 0 ≤ lit F) ∧
    (∀ s (F : List (Place 3)), lit (oneOn s F) = lit F) ∧ (∀ s t (F : List (Place 3)), lit (swapped s t F) = lit F) ∧ ¬ InPairs (lit (n := 3)) := by
  refine ⟨⟨fun F G p => lit_long ?_, fun a F => lit_long ?_⟩, fun F m => lit_long ?_, fun F => lit_long ?_, fun F => ?_, fun s F => lit_long ?_, fun s t F => lit_long ?_, fun h => ?_⟩
  · have := p.length_eq; rw [signals_long, signals_long] at this; omega
  · simp [round, two]; omega
  · simp [two]
  · simp [allOn]
  · rw [lit]; split_ifs <;> norm_num
  · simp [oneOn]
  · simp [swapped]
  · have := h [(0, (true, true))] [(1, (true, true))] [(2, (true, true))]
    simp only [lit_is] at this; norm_num at this

/-- **Nor is it one if the system's own strip is asked once.** Say a question keeps the pairs. Then it goes alike for a strip that has gone one step from `00` and for one that has gone three. But after one step its first output is marked, and after three it is not -/
theorem one_step_or_three {ν : List (Place n) → ℝ} (p : InPairs ν) (h : NoTime ν) (rel : ∀ F, ν (allOn F) = ν F) (a : Fin n) :
    ν [(a, turn^[1] (false, false)), (a, turn^[2] (false, false)), (a, turn^[3] (false, false))] = ν [(a, turn^[1] (false, false))] ∧
    (turn^[1] (false, false)).1 = true ∧ (turn^[3] (false, false)).1 = false := by
  refine ⟨?_, rfl, rfl⟩
  have pm : ∀ F G : List (Place n), F.Perm G → ν F = ν G := fun F G q => h.order _ _ (signals_perm q)
  have c := once_round_more p h [(a, turn^[2] (false, false))] (a, turn^[1] (false, false))
  have t : ν [(a, turn^[2] (false, false))] = ν [(a, turn^[1] (false, false))] := rel [(a, turn^[1] (false, false))]
  rw [← t, ← c]
  exact pm _ _ (List.Perm.swap _ _ _)

section
open Simple (Step)
/-- two strips that stand at `00` and `01`, the moments that a step of each and one exchange give, and the runs -/
def darkStart : Reading 2 := ![(false, false), (false, true)]
def turnsAndSwap : List (Place 2) := [(0, (true, false)), (1, (false, false)), (0, (false, false)), (1, (true, false))]

/-- **Three runs of two strips**. Each strip goes one step, and the two are exchanged once, three times or five. The moments are the same four, once, twice and three times over -/
theorem once_twice_thrice [Movers] {c : Fin (Movers.many 2)} (hc : Movers.mv 2 c = Equiv.swap 0 1) :
    seen [.inl 0, .inl 1, .inr c] darkStart = turnsAndSwap ∧ seen [.inl 0, .inl 1, .inr c, .inr c, .inr c] darkStart = turnsAndSwap ++ turnsAndSwap ∧
    seen [.inl 0, .inl 1, .inr c, .inr c, .inr c, .inr c, .inr c] darkStart = turnsAndSwap ++ turnsAndSwap ++ turnsAndSwap := by
  have f : List.finRange 2 = [0, 1] := rfl
  have m0 : Met (0 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have m1 : ¬ Met (1 : Fin 2) (.inl 0 : Step 2 (Movers.many 2)) := by simp [Met]
  have u0 : ¬ Met (0 : Fin 2) (.inl 1 : Step 2 (Movers.many 2)) := by simp [Met]
  have u1 : Met (1 : Fin 2) (.inl 1 : Step 2 (Movers.many 2)) := by simp [Met]
  have s0 : Met (0 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have s1 : Met (1 : Fin 2) (.inr c : Step 2 (Movers.many 2)) := by simp [Met, hc]
  have sA : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inl 0) y = ![turn (y 0), y 1] := fun y => by funext a; fin_cases a <;> simp [Simple.step]
  have sB : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inl 1) y = ![y 0, turn (y 1)] := fun y => by funext a; fin_cases a <;> simp [Simple.step]
  have sS : ∀ y : Reading 2, Simple.step (Movers.mv 2) (.inr c) y = ![y 1, y 0] := fun y => by funext a; fin_cases a <;> simp [Simple.step, hc]
  simp only [seen, f, List.filter_cons, List.filter_nil, m0, m1, u0, u1, s0, s1, sA, sB, sS]
  simp [turnsAndSwap, darkStart, turn]

/-- the same on the page, with its reference, and one question at the end -/
def pageSwap : Fin 1 → Equiv.Perm (Fin 3) := fun _ => Equiv.swap 1 2
def pageStart : Minimal.Page 2 := ⟨![(false, false), (false, false), (false, true)], ∅⟩
def pageRun (k : ℕ) : List (Minimal.Line 2 1) := [.hold (.inl 1), .hold (.inl 2)] ++ List.replicate (2 * k + 1) (.hold (.inr 0)) ++ [.record (1, false)]

set_option maxRecDepth 8192 in
/-- **each time the one question makes the one record,** and no other -/
theorem one_record_each_time : ∀ k : Fin 3, (Minimal.run pageSwap (pageRun k.val) pageStart).book = {(1, false)} := by decide +kernel

/-- **and that can't keep the pairs,** whatever a record counts for, if it counts alike in the three runs -/
theorem three_records_break_the_pairs (ν : List (Place 2) → ℝ) (u : ℝ) (hu : 0 < u) (one : ν turnsAndSwap = u) (two : ν (turnsAndSwap ++ turnsAndSwap) = u) (three : ν (turnsAndSwap ++ turnsAndSwap ++ turnsAndSwap) = u) : ¬ InPairs ν := fun h => by
  have := h turnsAndSwap turnsAndSwap turnsAndSwap; rw [one, two, three] at this; linarith
end

/-! ## 5. The step in the total can't be left out -/

/-- **Each strip is named by the square of its first side alone.** All the rest is kept, and the total goes by a step. The first strip has two moments and comes to `2 i`, and the second has one. The first is never named, though its weight is two thirds -/
theorem if_a_step_counts : ∃ ν : Fin 2 → List (Place 2) → ℝ, (∀ o, InPairs (ν o)) ∧ (∀ o, NoTime (ν o)) ∧ (∀ o F, 0 ≤ ν o F) ∧ (∀ s t F, ∑ o, ν o (swapped s t F) = ∑ o, ν o F) ∧
    (∀ o s x, s ≠ o → ν o [(s, x)] = 0) ∧
    (let F : List (Place 2) := [(0, (true, true)), (0, (false, true)), (1, (true, true))]
     ν 0 F / ∑ o, ν o F = 0 ∧ ∑ o, ν o F ≠ 0 ∧ normSq (comes F 0) / ∑ s, normSq (comes F s) = 2 / 3) := by
  have two' : ∀ o : Fin 2, o = 0 ∨ o = 1 := by decide
  refine ⟨fun o F => ((comes F o).re) ^ 2, fun o A B C => ?_, fun o => noTime_of_comes fun F G h => by simp only [h], fun o F => sq_nonneg _, fun s t F => ?_, fun o s x h => ?_, ?_⟩
  · simp only [comes_two, Pi.add_apply, add_re]; ring
  · have e : ∀ o, comes (swapped s t F) o = comes F (Equiv.swap s t o) := fun o => by
      have : ∀ a, Equiv.swap s t a = o ↔ a = Equiv.swap s t o := fun a => ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
      induction F with
      | nil => simp [swapped, comes_nil]
      | cons m F ih =>
        show comes ((Equiv.swap s t m.1, m.2) :: swapped s t F) o = _
        rw [comes_cons, comes_cons, Pi.add_apply, Pi.add_apply, ih, Pi.single_apply, Pi.single_apply]; congr 1
        exact if_congr (by rw [eq_comm, this, eq_comm]) rfl rfl
    simp only [e]; exact Equiv.sum_comp (Equiv.swap s t) fun o => ((comes F o).re) ^ 2
  · simp [comes_cons, comes_nil, Pi.single_eq_of_ne (Ne.symm h)]
  · simp only [Fin.sum_univ_two, comes_cons, comes_nil, val, normSq_apply]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

end Minimal.Stages.Own

#print axioms Simple.a_run_is
#print axioms Simple.few_runs
#print axioms Simple.never_near
#print axioms Minimal.one_way_back
#print axioms Minimal.asking_forgets
#print axioms Minimal.apart_exactly_when_it_asks_nothing
#print axioms Minimal.Stages.Own.whole_moments_tell
#print axioms Minimal.Stages.Own.even_or_odd
#print axioms Minimal.Stages.Own.even_or_odd_is_no_question
#print axioms Minimal.Stages.Own.one_query_breaks_the_pairs
#print axioms Minimal.Stages.Own.one_step_or_three
#print axioms Minimal.Stages.Own.if_a_step_counts
#print axioms Minimal.Stages.Own.once_twice_thrice
#print axioms Minimal.Stages.Own.one_record_each_time
#print axioms Minimal.Stages.Own.three_records_break_the_pairs
