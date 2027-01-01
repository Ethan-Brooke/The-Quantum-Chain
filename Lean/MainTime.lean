/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalWatch
import MinimalClock

/-!
# Time: the statements in the form in which the paper has them

Each theorem gathers, under one name, what the paper states of the order of pages, of duration, of clocks and of stationary histories. The proofs are in `MinimalTime`, `MinimalClock` and `MinimalWatch`. The numbers in the names are internal. The table of correspondence in the Technical Supplement gives the numbers of the printed theorems.
-/

set_option autoImplicit false

open Matrix Complex

namespace MainPaper

open Minimal
open Simple (Bits Step steps z M)

variable {n m : ℕ}

/-- **After.** One page is after another when it comes from it and there is no way back. (a) That is so exactly when it comes from it and its book holds more. (b) Nothing is after itself, what is after what is after is after, and there are no loops. (c) Whatever comes from a page is after it or can be undone, and never both -/
theorem theorem28 (σ : Fin m → Equiv.Perm (Fin (n + 1))) :
    (∀ P Q : Page n, After σ P Q ↔ Comes σ P Q ∧ P.book ⊂ Q.book) ∧
    ((∀ P : Page n, ¬ After σ P P) ∧ (∀ P Q R : Page n, After σ P Q → After σ Q R → After σ P R) ∧ ∀ P Q : Page n, After σ P Q → ¬ After σ Q P) ∧
    ∀ P Q : Page n, Comes σ P Q → (After σ P Q ∨ Comes σ Q P) ∧ ¬ (After σ P Q ∧ Comes σ Q P) :=
  ⟨after_iff σ, it_is_an_order σ, fun _ _ => after_or_undone σ⟩

/-- **Which came first.** (a) Two lines that do not meet leave the same page whichever is done first. (b) A turn or a mover, and a record, leave the same page either way about, from every page, exactly when they do not meet -/
theorem theorem29 (σ : Fin m → Equiv.Perm (Fin (n + 1))) :
    (∀ ℓ ℓ' : Line n m, Apart σ ℓ ℓ' → ∀ P : Page n, cross σ ℓ (cross σ ℓ' P) = cross σ ℓ' (cross σ ℓ P)) ∧
    ∀ (s : Step (n + 1) m) (o : Output n), (∀ P : Page n, cross σ (.hold s) (cross σ (.record o) P) = cross σ (.record o) (cross σ (.hold s) P)) ↔ Apart σ (.hold s) (.record o : Line n m) :=
  ⟨fun _ _ h P => either_line_first σ h P, an_order_is_a_fact_where_they_meet σ⟩

/-- **How long.** `L` is a length: it goes by the two pages, it adds up, and it is never less than nought. (a) What can be undone has none, so a turn has none and a mover has none. (b) If each new record is as long as another, `c`, the length is `c` times the records made. (c) There is such a length with `c = 1`. It is more than nought just where the one page is after the other, and is never more than `2n` -/
theorem theorem30 (σ : Fin m → Equiv.Perm (Fin (n + 1))) :
    (∀ L, Length σ L → (∀ P Q : Page n, Comes σ P Q → Comes σ Q P → L P Q = 0) ∧ (∀ (s : Step (n + 1) m) (P : Page n), L P (cross σ (.hold s) P) = 0) ∧
      ∀ c : ℝ, (∀ (P : Page n) (o : Output n), P.shows o = true → o ∉ P.book → L P (cross σ (.record o) P) = c) → ∀ P Q : Page n, Comes σ P Q → L P Q = c * ((Q.book.card : ℝ) - P.book.card)) ∧
    ∃ L, Length σ L ∧ (∀ (P : Page n) (o : Output n), P.shows o = true → o ∉ P.book → L P (cross σ (.record o) P) = 1) ∧ ∀ P Q : Page n, Comes σ P Q → (After σ P Q ↔ 0 < L P Q) ∧ L P Q ≤ 2 * n :=
  ⟨fun L h => ⟨fun _ _ c b => what_can_be_undone_has_no_length h c b, a_turn_has_no_length h, fun c alike P Q e => (there_is_one_length (σ := σ)).2.2 L c h alike P Q e⟩,
    since, (there_is_one_length (σ := σ)).1, (there_is_one_length (σ := σ)).2.1, fun P Q => after_is_some_length P Q⟩

/-- **How many ticks.** (a) None of a watch's rings is recorded, and it says `k`. A look at it makes one record, at the ring that it says, and it stands from then on. (b) Two like watches on rings of their own are both set to nought and tick together, and nothing else moves them or the reference. The one is looked at just after a first event, and the other just after a second,
`g` ticks later. Then the book holds what each said, `a` and `a + g`. (c) So the book tells `g`, up to whole rounds, and tells it outright if `g` is less than a round -/
theorem theorem31 {σ : Fin m → Equiv.Perm (Fin (n + 1))} {N : ℕ} [NeZero N] (two : 2 ≤ N) (W W' : Watch σ N) (d : ∀ i j, W.slot i ≠ W'.slot j) :
    (∀ (k : ℕ) (P : Page n), W.Unread P → W.Says k P → (run σ W.look P).book.card = P.book.card + 1 ∧ W.Told k (run σ W.look P) ∧ ∀ w, W.Kept w → W.Told k (run σ w (run σ W.look P)) ∧ cross σ W.tick (run σ w (run σ W.look P)) = run σ w (run σ W.look P)) ∧
    (∀ (P : Page n) (w₁ w₂ : List (Line n m)) (o₁ o₂ : Output n) (a g : ℕ), W.Says 0 P → W'.Says 0 P → W.Unread P → W'.Unread P → W.Kept w₁ → W'.Kept w₁ → W.Kept w₂ → W'.Kept w₂ →
      w₁.count W.tick = a → w₁.count W'.tick = a → w₂.count W'.tick = g → (∀ j, o₁.1 ≠ W.slot j ∧ o₁.1 ≠ W'.slot j) → (∀ j, o₂.1 ≠ W.slot j ∧ o₂.1 ≠ W'.slot j) →
      W.Told a (run σ (twoEvents W W' w₁ w₂ o₁ o₂) P) ∧ W'.Told (a + g) (run σ (twoEvents W W' w₁ w₂ o₁ o₂) P)) ∧
    ∀ (Q Q' : Page n) (a a' g g' : ℕ), Q.book = Q'.book → W.Told a Q → W'.Told (a + g) Q → W.Told a' Q' → W'.Told (a' + g') Q' → g ≡ g' [MOD N] ∧ (g < N → g' < N → g = g') :=
  ⟨fun k P u s => by
      obtain ⟨c, t⟩ := W.a_look_costs_one u s
      exact ⟨c, t, fun w h => ⟨W.it_stays_told two w h t, W.a_look_stops_it two (W.it_stays_told two w h t)⟩⟩,
    fun P w₁ w₂ o₁ o₂ a g s s' u u' k₁ k₁' k₂ k₂' c c' b e₁ e₂ => the_book_says_how_many W W' two d s s' u u' k₁ k₁' k₂ k₂' c c' b e₁ e₂,
    fun Q Q' a a' g g' same t t' r r' => the_ticks_between_are_told W W' same t t' r r'⟩

/-- **What is left to be put in.** (a) A round is some turns and movers. There is a number `N` such that `g` rounds and `g + N` leave the same page, whatever is done before and after. So no rule reads the number of rounds off the page that is left. (b) The page sets no rate. There is a page with two watches on which, between the same two records, the one ticks `a` times and the other `b` times, for any `a` and `b`. The book says both, and holds four records.
(c) If each round moves the hand of each of two like watches once, and they said the same, they say the same after any number of rounds -/
theorem theorem32 :
    (∀ (σ : Fin m → Equiv.Perm (Fin (n + 1))) (u : List (Line n m)), (∀ ℓ ∈ u, ∃ s, ℓ = .hold s) →
      (∃ N, 0 < N ∧ ∀ (w₁ w₂ : List (Line n m)) (g : ℕ) (P : Page n), run σ (w₁ ++ ((List.replicate (g + N) u).flatten ++ w₂)) P = run σ (w₁ ++ ((List.replicate g u).flatten ++ w₂)) P) ∧
      ∀ (w₁ w₂ : List (Line n m)) (P : Page n) (f : Page n → ℕ), ¬ ∀ g, f (run σ (w₁ ++ ((List.replicate g u).flatten ++ w₂)) P) = g) ∧
    (∀ (N M : ℕ) [NeZero N] [NeZero M], ∃ (n : ℕ) (σ : Fin 2 → Equiv.Perm (Fin (n + 1))) (W : Watch σ N) (V : Watch σ M) (P : Page n) (o₁ o₂ : Output n), ∀ a b : ℕ,
      let Q := run σ (.record o₁ :: ((List.replicate a W.tick ++ List.replicate b V.tick) ++ (.record o₂ :: (W.look ++ V.look)))) P
      o₁ ∈ Q.book ∧ o₂ ∈ Q.book ∧ W.Told a Q ∧ V.Told b Q ∧ Q.book.card = 4) ∧
    ∀ (σ : Fin m → Equiv.Perm (Fin (n + 1))) (N : ℕ) [NeZero N] (W W' : Watch σ N) (T : List (Line n m)), W.Kept T → W'.Kept T → T.count W.tick = 1 → T.count W'.tick = 1 → ∀ (g : ℕ) (P : Page n) (a : ℕ),
      W.Unread P → W'.Unread P → W.Says a P → W'.Says a P → W.Says (a + g) (run σ (List.replicate g T).flatten P) ∧ W'.Says (a + g) (run σ (List.replicate g T).flatten P) :=
  ⟨fun _ _ h => ⟨with_no_watch_nothing_tells h, fun w₁ w₂ P f => and_no_rule_reads_it h w₁ w₂ P f⟩, fun N M _ _ => the_page_sets_no_rate N M,
    fun _ _ _ W W' _ k k' c c' g _ _ u u' s s' => like_watches_keep_together W W' k k' c c' g u u' s s'⟩

/-- **A page that stands still.** The film of a run `u` of `d` rings from `x` has `N` blocks, and in block `k` what `u` has made after `k` times. (a) A tick leaves it as it is exactly when `u` done `N` times brings `x` home, and every run has such an `N`. (b) The number in block `k` is that in block 0, put to the run's own matrix `k` times. The matrix is one and the same at every tick, and is unitary.
(c) There are movers and lines that do a tick on every page with nothing recorded, and record nothing. On such a page that reads as the film they leave it reading so, and no length has passed. (d) Where the movers join the rings, some merged run asks whether the clock says `k`. It leaves the number of block `k`, doubled, and nothing in any other block -/
theorem theorem33 {d m : ℕ} (σ : Fin m → Equiv.Perm (Fin d)) (u : List (Step d m)) :
    (∀ (N : ℕ) [NeZero N] (x : Bits d), steps (clockMovers σ N) (tick N u) (film σ N u x) = film σ N u x ↔ (Simple.steps σ u)^[N] x = x) ∧
    (∃ N, 0 < N ∧ ∀ x : Bits d, (Simple.steps σ u)^[N] x = x) ∧
    (∀ (N : ℕ) (x : Bits d) (k : Fin N), (fun a => z (film σ N u x) (at' k a)) = (M σ u) ^ (k : ℕ) *ᵥ z x) ∧ (M σ u)ᴴ * M σ u = 1 ∧
    (∀ (N : ℕ) [NeZero N], ∃ (θ : Fin (m + 1) → Equiv.Perm (Fin (N * d + 1))) (w : List (Line (N * d) (m + 1))),
      ∀ P : Page (N * d), P.book = ∅ → (run θ w P).reads = steps (clockMovers σ N) (tick N u) P.reads ∧ (run θ w P).book = ∅ ∧
        ∀ x : Bits d, (Simple.steps σ u)^[N] x = x → P.reads = film σ N u x → (run θ w P).reads = P.reads ∧ ∀ L, Length θ L → L P (run θ w P) = 0) ∧
    ∀ (N m' : ℕ) (τ : Fin m' → Equiv.Perm (Fin (N * d))), Simple.Joined τ → ∀ k : Fin N, ∃ S : List (List (Step (N * d) m')), ∀ (x : Bits d) (l : Fin N) (a : Fin d),
      Simple.zs (Simple.done τ S [film σ N u x]) (at' l a) = if l = k then 2 * ((M σ u) ^ (k : ℕ) *ᵥ z x) a else 0 :=
  ⟨fun _ _ x => ⟨and_only_then σ u x, the_film_stands_still σ u x⟩, every_run_has_a_clock σ u, fun _ x k => (the_law_of_change σ u x k).1, Simple.run_unitary σ u,
    fun N _ => by
      obtain ⟨θ, hθ⟩ := can_be_had (clockMovers σ N)
      refine ⟨θ, (tick N u).map (onPage id), fun P h0 => ?_⟩
      have a := it_is_the_simple_model hθ (tick N u) P fun s _ => by rw [h0]; exact nothing_is_stopped θ _
      refine ⟨a.1, a.2.trans h0, fun x home q => ⟨?_, fun L h => no_record_no_length h _ _ a.2⟩⟩
      rw [a.1, q]; exact the_film_stands_still σ u x home, fun _ _ τ j k => (the_clock_can_be_asked σ τ j k).imp fun S h => h u⟩

end MainPaper

#print axioms MainPaper.theorem28
#print axioms MainPaper.theorem29
#print axioms MainPaper.theorem30
#print axioms MainPaper.theorem31
#print axioms MainPaper.theorem32
#print axioms MainPaper.theorem33
