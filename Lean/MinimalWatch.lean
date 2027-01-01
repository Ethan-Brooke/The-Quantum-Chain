/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalTime
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.OrderOfElement

/-!
# A watch: the clock joined to the records

A watch is some rings of the page in a round, one of them marked. A tick moves the mark on by one. To look at it is to try to record every ring of it. Just one takes, the marked one. So a look costs one record, it says how many ticks there have been, and it stops the watch.

1. The watch counts, whatever else goes on.
2. What a look does.
3. How many ticks lie between two records: the book tells it, up to whole rounds of the watch.
4. With no watch, nothing tells.
5. The page sets no rate. How many ticks there are between two records is not determined by the rules.

The file uses `MinimalPage` and `MinimalTime`.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn step steps)

variable {n m : ℕ}

/-- **a watch of `N` rings:** they stand in a round, and one mover brings to each the ring before it, and moves nothing else -/
structure Watch (σ : Fin m → Equiv.Perm (Fin (n + 1))) (N : ℕ) [NeZero N] where
  slot : Fin N → Fin n
  hand : Fin m
  apart : Function.Injective slot
  goes : ∀ k, σ hand (slot k).succ = (slot (k - 1)).succ
  rest : ∀ a, (∀ k, a ≠ (slot k).succ) → σ hand a = a

variable {σ : Fin m → Equiv.Perm (Fin (n + 1))}

namespace Watch

variable {N : ℕ} [NeZero N] (W : Watch σ N)

/-- **the watch says `k`:** of its rings the one at `k` is marked, counted round, and no other -/
def Says (k : ℕ) (P : Page n) : Prop := ∀ j, P.shows (W.slot j, false) = decide (j = Fin.ofNat N k)
/-- it has not been looked at -/
def Unread (P : Page n) : Prop := ∀ o ∈ P.book, ∀ j, o.1 ≠ W.slot j
/-- **the book says `k`** of the watch: that one record of it, and no other -/
def Told (k : ℕ) (P : Page n) : Prop := ∀ j b, (W.slot j, b) ∈ P.book ↔ j = Fin.ofNat N k ∧ b = false

/-- the line of its hand -/
def tick : Line n m := .hold (.inr W.hand)
/-- **a look:** try to record every ring of the watch -/
def look : List (Line n m) := (List.finRange N).map fun j => .record (W.slot j, false)

/-- a line that has nothing to do with the watch -/
def LeftBy : Line n m → Prop
  | .hold s => ¬ Moves σ s 0 ∧ ∀ j, ¬ Moves σ s (W.slot j).succ
  | .record o => ∀ j, o.1 ≠ W.slot j

/-- a run in which nothing touches the watch but its own hand -/
def Kept (w : List (Line n m)) : Prop := ∀ ℓ ∈ w, ℓ = W.tick ∨ W.LeftBy ℓ

theorem hand_zero : σ W.hand 0 = 0 := W.rest 0 fun _ => (Fin.succ_ne_zero _).symm

theorem hand_moves {a : Fin n} (h : Moves σ (.inr W.hand) a.succ) : ∃ j, a = W.slot j := by
  by_contra c; push Not at c
  exact h (W.rest _ fun k e => c k (Fin.succ_injective _ e))

theorem free {P : Page n} (u : W.Unread P) : ¬ Stopped σ P.book W.tick := by
  rintro ⟨o, ho, q | q⟩
  · exact q W.hand_zero
  · obtain ⟨j, e⟩ := W.hand_moves q; exact u o ho j e

theorem ofNat_succ (k : ℕ) : Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  apply Fin.ext; simp [Fin.ofNat, Fin.val_add, Nat.add_mod]

/-- a tick moves the mark on by one -/
theorem a_tick {k : ℕ} {P : Page n} (u : W.Unread P) (s : W.Says k P) : W.Says (k + 1) (cross σ W.tick P) ∧ W.Unread (cross σ W.tick P) := by
  have e : cross σ W.tick P = { P with ring := step σ (.inr W.hand) P.ring } := if_neg (W.free u)
  rw [e]; refine ⟨fun j => ?_, u⟩
  show side false (told (P.ring (σ W.hand 0)) (P.ring (σ W.hand (W.slot j).succ))) = _
  rw [W.hand_zero, W.goes]
  refine (s (j - 1)).trans ?_
  rw [ofNat_succ, decide_eq_decide, sub_eq_iff_eq_add]

/-- a line that has nothing to do with it leaves it as it is -/
theorem left {k : ℕ} {P : Page n} {ℓ : Line n m} (h : W.LeftBy ℓ) (s : W.Says k P) : W.Says k (cross σ ℓ P) := by
  rcases ℓ with t | o
  · intro j; refine Eq.trans ?_ (s j)
    rw [cross_eff]
    show side false (told (eff σ P.book t P.ring 0) (eff σ P.book t P.ring (W.slot j).succ)) = side false (told (P.ring 0) (P.ring (W.slot j).succ))
    rw [eff_apply σ _ t _ 0 h.1, eff_apply σ _ t _ _ (h.2 j)]
  · rw [record_is]; split_ifs <;> exact s

theorem left_unread {P : Page n} {ℓ : Line n m} (h : W.LeftBy ℓ) (u : W.Unread P) : W.Unread (cross σ ℓ P) := by
  rcases ℓ with t | o
  · unfold Unread; rw [hold_book]; exact u
  · rw [record_is]; split_ifs
    · intro o' ho'; rcases Finset.mem_insert.1 ho' with rfl | ho'
      · exact h
      · exact u o' ho'
    · exact u

/-- **1. The watch counts,** whatever else goes on: after any run it says how often its hand has gone -/
theorem it_counts (w : List (Line n m)) : ∀ {k : ℕ} {P : Page n}, W.Kept w → W.Unread P → W.Says k P → W.Unread (run σ w P) ∧ W.Says (k + w.count W.tick) (run σ w P) := by
  induction w with
  | nil => exact fun _ u s => ⟨u, s⟩
  | cons ℓ w ih =>
    intro k P h u s
    have hw : W.Kept w := fun ℓ' hℓ => h ℓ' (List.mem_cons_of_mem _ hℓ)
    rw [run_cons]
    by_cases e : ℓ = W.tick
    · subst e
      obtain ⟨s', u'⟩ := W.a_tick u s
      have := ih hw u' s'
      rwa [List.count_cons_self, show k + (w.count W.tick + 1) = k + 1 + w.count W.tick by omega]
    · have l := (h ℓ List.mem_cons_self).resolve_left e
      have := ih hw (W.left_unread l u) (W.left l s)
      rwa [List.count_cons_of_ne e]

/-! ## 2. A look -/

theorem looks {k : ℕ} (l : List (Fin N)) : ∀ {P : Page n}, W.Says k P →
    run σ (l.map fun j => .record (W.slot j, false)) P = if Fin.ofNat N k ∈ l then { P with book := insert (W.slot (Fin.ofNat N k), false) P.book } else P := by
  induction l with
  | nil => intro P _; simp
  | cons j l ih =>
    intro P s
    rw [List.map_cons, run_cons, record_is]
    by_cases e : j = Fin.ofNat N k
    · subst e
      have s' : W.Says k ({ P with book := insert (W.slot (Fin.ofNat N k), false) P.book } : Page n) := s
      rw [if_pos (by rw [s]; exact decide_eq_true rfl), ih s', if_pos List.mem_cons_self]
      split_ifs
      · exact Page.ext rfl (Finset.insert_idem _ _)
      · rfl
    · have q : Fin.ofNat N k ∈ j :: l ↔ Fin.ofNat N k ∈ l := List.mem_cons.trans (or_iff_right (Ne.symm e))
      rw [if_neg (by rw [s, decide_eq_true_eq]; exact e), ih s]; simp only [q]

/-- **2. A look takes just one record, and it is of the marked ring** -/
theorem a_look {k : ℕ} {P : Page n} (s : W.Says k P) : run σ W.look P = { P with book := insert (W.slot (Fin.ofNat N k), false) P.book } := by
  rw [look, W.looks _ s, if_pos (List.mem_finRange _)]

/-- so it costs one, and the book says what the watch said -/
theorem a_look_costs_one {k : ℕ} {P : Page n} (u : W.Unread P) (s : W.Says k P) : (run σ W.look P).book.card = P.book.card + 1 ∧ W.Told k (run σ W.look P) := by
  rw [W.a_look s]
  refine ⟨Finset.card_insert_of_notMem fun h => u _ h _ rfl, fun j b => ?_⟩
  constructor
  · intro h
    rcases Finset.mem_insert.1 h with e | h
    · exact ⟨W.apart (congrArg Prod.fst e), congrArg Prod.snd e⟩
    · exact absurd rfl (u _ h j)
  · rintro ⟨rfl, rfl⟩; exact Finset.mem_insert_self _ _

/-- **3. A look stops the watch.** Its hand does nothing any more -/
theorem a_look_stops_it (two : 2 ≤ N) {k : ℕ} {Q : Page n} (t : W.Told k Q) : cross σ W.tick Q = Q := by
  refine if_pos ⟨(W.slot (Fin.ofNat N k), false), (t _ _).2 ⟨rfl, rfl⟩, .inr fun e => ?_⟩
  have := W.apart (Fin.succ_injective _ ((W.goes _).symm.trans e))
  have one : (1 : Fin N) = 0 := by simpa using sub_eq_self.1 this
  have := congrArg Fin.val one
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt two] at this
  exact one_ne_zero this

/-- **and what the book says of it stays said** -/
theorem it_stays_told (two : 2 ≤ N) {k : ℕ} (w : List (Line n m)) : ∀ {Q : Page n}, W.Kept w → W.Told k Q → W.Told k (run σ w Q) := by
  induction w with
  | nil => exact fun _ t => t
  | cons ℓ w ih =>
    intro Q h t
    have hw : W.Kept w := fun ℓ' hℓ => h ℓ' (List.mem_cons_of_mem _ hℓ)
    rw [run_cons]
    rcases h ℓ List.mem_cons_self with rfl | l
    · rw [W.a_look_stops_it two t]; exact ih hw t
    · refine ih hw ?_
      rcases ℓ with s | o
      · unfold Told; rw [hold_book]; exact t
      · rw [record_is]; split_ifs
        · intro j b
          refine Iff.trans ?_ (t j b)
          show (W.slot j, b) ∈ insert o Q.book ↔ _
          rw [Finset.mem_insert, or_iff_right]
          rintro rfl; exact l j rfl
        · exact t

end Watch

/-! ## 3. How many ticks lie between two records -/

theorem look_leaves {N M : ℕ} [NeZero N] [NeZero M] (W : Watch σ N) (V : Watch σ M) (d : ∀ i j, W.slot i ≠ V.slot j) : V.Kept W.look ∧ W.Kept V.look := by
  constructor <;> intro ℓ h <;> obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  · exact .inr fun i => d j i
  · exact .inr fun i => (d i j).symm

theorem look_has_no_tick {N M : ℕ} [NeZero N] [NeZero M] (W : Watch σ N) (V : Watch σ M) : W.look.count V.tick = 0 := List.count_eq_zero.2 fun h => by
  obtain ⟨j, -, e⟩ := List.mem_map.1 h; exact absurd e (by simp [Watch.tick])

/-- a ring that no line of the run moves reads as it did, if the reference is left too -/
theorem untouched (w : List (Line n m)) (a : Fin n) (b : Bool) : ∀ P : Page n, (∀ s, .hold s ∈ w → ¬ Moves σ s 0 ∧ ¬ Moves σ s a.succ) → (run σ w P).shows (a, b) = P.shows (a, b) := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons ℓ w ih =>
    intro P h
    rw [run_cons, ih _ fun s hs => h s (List.mem_cons_of_mem _ hs)]
    rcases ℓ with s | o
    · obtain ⟨h0, ha⟩ := h s List.mem_cons_self
      rw [cross_eff]
      show side b (told (eff σ P.book s P.ring 0) (eff σ P.book s P.ring a.succ)) = side b (told (P.ring 0) (P.ring a.succ))
      rw [eff_apply σ _ s _ 0 h0, eff_apply σ _ s _ _ ha]
    · rw [record_is]; split_ifs <;> rfl

theorem holds_write_nothing (w : List (Line n m)) : ∀ P : Page n, (∀ ℓ ∈ w, ∃ s, ℓ = .hold s) → (run σ w P).book = P.book := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons ℓ w ih =>
    intro P h; obtain ⟨s, rfl⟩ := h _ List.mem_cons_self
    rw [run_cons, ih _ fun ℓ h' => h ℓ (List.mem_cons_of_mem _ h'), hold_book]

section two
variable {N : ℕ} [NeZero N] (W W' : Watch σ N)

/-- **a day of two events.** What goes on before the first; the first event is recorded, and the first watch looked at. What goes on between; the second is recorded, and the second watch looked at -/
def twoEvents (w₁ w₂ : List (Line n m)) (o₁ o₂ : Output n) : List (Line n m) := w₁ ++ (.record o₁ :: (W.look ++ (w₂ ++ (.record o₂ :: W'.look))))

theorem kept_append {N : ℕ} [NeZero N] (W : Watch σ N) {u v : List (Line n m)} (hu : W.Kept u) (hv : W.Kept v) : W.Kept (u ++ v) := fun ℓ h => (List.mem_append.1 h).elim (hu ℓ) (hv ℓ)

/-- **4. The book says how many ticks lie between two records.** Let two watches be set to nought and go together until the first event. Then the first is looked at with it, and stops. The second goes on, and is looked at with the second event. In the end the book holds what the first said and what the second said, and the second is more by the ticks between -/
theorem the_book_says_how_many (two : 2 ≤ N) (d : ∀ i j, W.slot i ≠ W'.slot j) {P : Page n} {w₁ w₂ : List (Line n m)} {o₁ o₂ : Output n} {a g : ℕ}
    (s : W.Says 0 P) (s' : W'.Says 0 P) (u : W.Unread P) (u' : W'.Unread P) (k₁ : W.Kept w₁) (k₁' : W'.Kept w₁) (k₂ : W.Kept w₂) (k₂' : W'.Kept w₂)
    (c : w₁.count W.tick = a) (c' : w₁.count W'.tick = a) (between : w₂.count W'.tick = g)
    (e₁ : ∀ j, o₁.1 ≠ W.slot j ∧ o₁.1 ≠ W'.slot j) (e₂ : ∀ j, o₂.1 ≠ W.slot j ∧ o₂.1 ≠ W'.slot j) :
    W.Told a (run σ (twoEvents W W' w₁ w₂ o₁ o₂) P) ∧ W'.Told (a + g) (run σ (twoEvents W W' w₁ w₂ o₁ o₂) P) := by
  have r : ∀ (o : Output n) (V : Watch σ N), Line.record o ≠ V.tick := fun o V => by simp [Watch.tick]
  obtain ⟨l', l⟩ := look_leaves W W' d
  have K₁ : W.Kept (w₁ ++ [.record o₁]) := kept_append W k₁ fun ℓ h => by rw [List.mem_singleton.1 h]; exact .inr fun j => (e₁ j).1
  constructor
  · have A := W.it_counts _ K₁ u s
    rw [List.count_append, c, List.count_singleton, if_neg (by simpa using r o₁ W), zero_add, add_zero] at A
    have B := (W.a_look_costs_one A.1 A.2).2
    have K : W.Kept (w₂ ++ (.record o₂ :: W'.look)) := kept_append W k₂ fun ℓ h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact .inr fun j => (e₂ j).1
      · exact l ℓ h
    have := W.it_stays_told two _ K B
    rwa [← run_append, ← run_append, show w₁ ++ [Line.record o₁] ++ (W.look ++ (w₂ ++ (Line.record o₂ :: W'.look))) = twoEvents W W' w₁ w₂ o₁ o₂ by simp [twoEvents]] at this
  · have K : W'.Kept (w₁ ++ [.record o₁] ++ W.look ++ w₂ ++ [.record o₂]) := by
      refine kept_append W' (kept_append W' (kept_append W' (kept_append W' k₁' fun ℓ h => ?_) l') k₂') fun ℓ h => ?_
      · rw [List.mem_singleton.1 h]; exact .inr fun j => (e₁ j).2
      · rw [List.mem_singleton.1 h]; exact .inr fun j => (e₂ j).2
    have A := W'.it_counts _ K u' s'
    rw [List.count_append, List.count_append, List.count_append, List.count_append, c', between, look_has_no_tick, List.count_singleton, List.count_singleton, if_neg (by simpa using r o₁ W'), if_neg (by simpa using r o₂ W')] at A
    have B := (W'.a_look_costs_one A.1 A.2).2
    rw [← run_append, show w₁ ++ [Line.record o₁] ++ W.look ++ w₂ ++ [Line.record o₂] ++ W'.look = twoEvents W W' w₁ w₂ o₁ o₂ by simp [twoEvents]] at B
    simpa using B

/-- **so it is a fact, up to whole rounds of the watch.** Two pages whose books agree say the same number of ticks between, but for whole rounds. Below one round it is the same number -/
theorem the_ticks_between_are_told {Q Q' : Page n} (same : Q.book = Q'.book) {a a' g g' : ℕ} (t : W.Told a Q) (t' : W'.Told (a + g) Q) (r : W.Told a' Q') (r' : W'.Told (a' + g') Q') :
    g ≡ g' [MOD N] ∧ (g < N → g' < N → g = g') := by
  have h : a % N = a' % N := by
    have := ((r _ _).1 (same ▸ (t (Fin.ofNat N a) false).2 ⟨rfl, rfl⟩)).1; simpa [Fin.ofNat, Fin.ext_iff] using this
  have h' : (a + g) % N = (a' + g') % N := by
    have := ((r' _ _).1 (same ▸ (t' (Fin.ofNat N (a + g)) false).2 ⟨rfl, rfl⟩)).1; simpa [Fin.ofNat, Fin.ext_iff] using this
  have k : g ≡ g' [MOD N] := Nat.ModEq.add_left_cancel h h'
  exact ⟨k, fun l l' => by rwa [Nat.ModEq, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt l'] at k⟩

/-- **like watches keep together.** Let a round of the rule move each hand once. After any number of rounds two watches that were together are together -/
theorem like_watches_keep_together {T : List (Line n m)} (k : W.Kept T) (k' : W'.Kept T) (c : T.count W.tick = 1) (c' : T.count W'.tick = 1) (g : ℕ) {P : Page n} {a : ℕ}
    (u : W.Unread P) (u' : W'.Unread P) (s : W.Says a P) (s' : W'.Says a P) :
    W.Says (a + g) (run σ (List.replicate g T).flatten P) ∧ W'.Says (a + g) (run σ (List.replicate g T).flatten P) := by
  have K : ∀ V : Watch σ N, V.Kept T → V.Kept (List.replicate g T).flatten := fun V h ℓ m => by
    obtain ⟨l, hl, hm⟩ := List.mem_flatten.1 m; rw [List.eq_of_mem_replicate hl] at hm; exact h ℓ hm
  have C : ∀ V : Watch σ N, T.count V.tick = 1 → (List.replicate g T).flatten.count V.tick = g := fun V h => by
    rw [List.count_flatten, List.map_replicate, List.sum_replicate, h, smul_eq_mul, mul_one]
  have A := (W.it_counts _ (K W k) u s).2; have B := (W'.it_counts _ (K W' k') u' s').2
  rw [C W c] at A; rw [C W' c'] at B; exact ⟨A, B⟩

end two

/-! ## 4. With no watch, nothing tells -/

/-- a run that records nothing moves no two pages to one -/
theorem holds_inj {u : List (Line n m)} (h : ∀ ℓ ∈ u, ∃ s, ℓ = .hold s) : Function.Injective (run σ u) := by
  induction u with
  | nil => exact fun _ _ e => e
  | cons ℓ u ih =>
    obtain ⟨s, rfl⟩ := h ℓ List.mem_cons_self
    intro P Q e
    replace e := ih (fun ℓ' h' => h ℓ' (List.mem_cons_of_mem _ h')) e
    change cross σ (.hold s) P = cross σ (.hold s) Q at e
    have b : ∀ R : Page n, (cross σ (.hold s) R).book = R.book := fun R => hold_book σ s R
    have bk : P.book = Q.book := by rw [← b P, ← b Q, e]
    rw [hold_is, hold_is, bk] at e
    split_ifs at e
    · have := congrArg (held (.hold s : Line n m)) e; rwa [held_twice, held_twice] at this
    · refine Page.ext ?_ bk
      have e := congrArg Page.ring e
      rcases s with i | j
      · funext a
        have q := congrFun e a
        change (if a = i then turn (P.ring a) else P.ring a) = if a = i then turn (Q.ring a) else Q.ring a at q
        split_ifs at q
        · exact (by decide : ∀ x y : Bool × Bool, turn x = turn y → x = y) _ _ q
        · exact q
      · funext a
        have q := congrFun e ((σ j).symm a)
        change P.ring (σ j ((σ j).symm a)) = Q.ring (σ j ((σ j).symm a)) at q
        rwa [Equiv.apply_symm_apply] at q

instance : Finite (Page n) := Finite.of_injective (fun P : Page n => (P.ring, P.book)) fun _ _ e => Page.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem run_rounds (u : List (Line n m)) (g : ℕ) (P : Page n) : run σ (List.replicate g u).flatten P = (run σ u)^[g] P := by
  induction g generalizing P with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ, List.flatten_cons, run_append, ih, Function.iterate_succ_apply]

/-- **5. With no watch looked at, nothing tells.** Take any rounds that record nothing. There is a number `N` of them after which all is home. So `N` rounds more, between two records or anywhere else, leave the same page, the same book and the same bill -/
theorem with_no_watch_nothing_tells {u : List (Line n m)} (h : ∀ ℓ ∈ u, ∃ s, ℓ = .hold s) :
    ∃ N, 0 < N ∧ ∀ (w₁ w₂ : List (Line n m)) (g : ℕ) (P : Page n), run σ (w₁ ++ ((List.replicate (g + N) u).flatten ++ w₂)) P = run σ (w₁ ++ ((List.replicate g u).flatten ++ w₂)) P := by
  let e : Equiv.Perm (Page n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (holds_inj (σ := σ) h))
  obtain ⟨N, pos, hN⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite e)
  refine ⟨N, pos, fun w₁ w₂ g P => ?_⟩
  have home : ∀ Q : Page n, (run σ u)^[N] Q = Q := fun Q => by
    have := congrArg (fun f : Equiv.Perm (Page n) => f Q) hN
    simpa [← Equiv.Perm.iterate_eq_pow, e] using this
  rw [run_append, run_append, run_append, run_append, run_rounds, run_rounds, Function.iterate_add_apply, home]

/-- so there is no way to read the number off what is left -/
theorem and_no_rule_reads_it {u : List (Line n m)} (h : ∀ ℓ ∈ u, ∃ s, ℓ = .hold s) (w₁ w₂ : List (Line n m)) (P : Page n) (f : Page n → ℕ) :
    ¬ ∀ g, f (run σ (w₁ ++ ((List.replicate g u).flatten ++ w₂)) P) = g := fun c => by
  obtain ⟨N, pos, hN⟩ := with_no_watch_nothing_tells (σ := σ) h
  have a := c (0 + N); rw [hN, c 0] at a; omega

/-! ## 5. The page sets no rate -/

/-- a mover for a watch can be had, for any rings -/
theorem a_hand_can_be_had {N : ℕ} [NeZero N] (s : Fin N → Fin n) (inj : Function.Injective s) :
    ∃ θ : Equiv.Perm (Fin (n + 1)), (∀ k, θ (s k).succ = (s (k - 1)).succ) ∧ ∀ a, (∀ k, a ≠ (s k).succ) → θ a = a := by
  let f : Fin N ↪ Fin (n + 1) := ⟨fun k => (s k).succ, fun a b e => inj (Fin.succ_injective _ e)⟩
  refine ⟨Equiv.Perm.viaFintypeEmbedding (Equiv.subRight (1 : Fin N)) f, fun k => Equiv.Perm.viaFintypeEmbedding_apply_image _ f k, fun a h => ?_⟩
  exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ f fun ⟨k, e⟩ => h k e.symm

/-- **6. The page sets no rate.** There is a page with two watches and two events on it, where between the same two records the one watch may go any number of ticks and the other any other. The book says both, and the bill is the same, four records -/
theorem the_page_sets_no_rate (N M : ℕ) [NeZero N] [NeZero M] : ∃ (n : ℕ) (σ : Fin 2 → Equiv.Perm (Fin (n + 1))) (W : Watch σ N) (V : Watch σ M) (P : Page n) (o₁ o₂ : Output n), ∀ a b : ℕ,
    let Q := run σ (.record o₁ :: ((List.replicate a W.tick ++ List.replicate b V.tick) ++ (.record o₂ :: (W.look ++ V.look)))) P
    o₁ ∈ Q.book ∧ o₂ ∈ Q.book ∧ W.Told a Q ∧ V.Told b Q ∧ Q.book.card = 4 := by
  let s : Fin N → Fin (N + M + 2) := fun k => Fin.castAdd 2 (Fin.castAdd M k)
  let t : Fin M → Fin (N + M + 2) := fun k => Fin.castAdd 2 (Fin.natAdd N k)
  let e : Fin 2 → Fin (N + M + 2) := Fin.natAdd (N + M)
  have si : Function.Injective s := fun a b h => Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)
  have ti : Function.Injective t := fun a b h => Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ h)
  have st : ∀ i j, s i ≠ t j := fun i j h => by have := congrArg Fin.val h; simp [s, t] at this; omega
  have se : ∀ i j, s i ≠ e j := fun i j h => by have := congrArg Fin.val h; simp [s, e] at this; omega
  have te : ∀ i j, t i ≠ e j := fun i j h => by have := congrArg Fin.val h; simp [t, e] at this; omega
  have ei : e 0 ≠ e 1 := fun h => by have := congrArg Fin.val h; simp [e] at this
  obtain ⟨θ, h1, h2⟩ := a_hand_can_be_had s si
  obtain ⟨φ, g1, g2⟩ := a_hand_can_be_had t ti
  let σ : Fin 2 → Equiv.Perm (Fin (N + M + 2 + 1)) := ![θ, φ]
  let W : Watch σ N := ⟨s, 0, si, h1, h2⟩
  let V : Watch σ M := ⟨t, 1, ti, g1, g2⟩
  let P : Page (N + M + 2) := ⟨Fin.cons (false, false) fun a => if a = s 0 ∨ a = t 0 ∨ a = e 0 ∨ a = e 1 then (true, true) else (false, false), ∅⟩
  have sh : ∀ a, P.shows (a, false) = decide (a = s 0 ∨ a = t 0 ∨ a = e 0 ∨ a = e 1) := fun a => by
    show side false (told (P.ring 0) (P.ring a.succ)) = _
    simp only [P, Fin.cons_zero, Fin.cons_succ, told_blank]; split_ifs with h <;> simp [side, h]
  refine ⟨N + M + 2, σ, W, V, P, (e 0, false), (e 1, false), fun a b => ?_⟩
  have z : ∀ (K : ℕ) [NeZero K], Fin.ofNat K 0 = (0 : Fin K) := fun K _ => by apply Fin.ext; simp [Fin.ofNat]
  have Ws : W.Says 0 P := fun j => by
    rw [show W.slot j = s j from rfl, sh, z N]; simp [st j, se j, si.eq_iff]
  have Vs : V.Says 0 P := fun j => by
    rw [show V.slot j = t j from rfl, sh, z M]; simp [(st _ j).symm, te j, ti.eq_iff]
  have Wu : W.Unread P := fun o ho => absurd ho (Finset.notMem_empty o)
  have Vu : V.Unread P := fun o ho => absurd ho (Finset.notMem_empty o)
  have wv : W.tick ≠ V.tick := fun h => by simp [Watch.tick, W, V] at h
  have VW : V.LeftBy W.tick := ⟨fun h => h W.hand_zero, fun j h => by obtain ⟨i, q⟩ := W.hand_moves h; exact st i j q.symm⟩
  have WV : W.LeftBy V.tick := ⟨fun h => h V.hand_zero, fun j h => by obtain ⟨i, q⟩ := V.hand_moves h; exact st j i q⟩
  let w : List (Line (N + M + 2) 2) := .record (e 0, false) :: ((List.replicate a W.tick ++ List.replicate b V.tick) ++ [.record (e 1, false)])
  have kW : W.Kept w := fun ℓ h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr fun j => (se j 0).symm
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl (List.eq_of_mem_replicate h)
        · rw [List.eq_of_mem_replicate h]; exact .inr WV
      · rw [List.mem_singleton.1 h]; exact .inr fun j => (se j 1).symm
  have kV : V.Kept w := fun ℓ h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inr fun j => (te j 0).symm
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [List.eq_of_mem_replicate h]; exact .inr VW
        · exact .inl (List.eq_of_mem_replicate h)
      · rw [List.mem_singleton.1 h]; exact .inr fun j => (te j 1).symm
  have rW : ∀ o : Output (N + M + 2), (Line.record o : Line (N + M + 2) 2) ≠ W.tick := fun _ h => by simp [Watch.tick] at h
  have rV : ∀ o : Output (N + M + 2), (Line.record o : Line (N + M + 2) 2) ≠ V.tick := fun _ h => by simp [Watch.tick] at h
  have cW : w.count W.tick = a := by
    rw [show w = .record (e 0, false) :: ((List.replicate a W.tick ++ List.replicate b V.tick) ++ [.record (e 1, false)]) from rfl]
    rw [List.count_cons_of_ne (rW _), List.count_append, List.count_append, List.count_replicate_self, List.count_replicate, List.count_singleton, if_neg (by simpa using wv.symm), if_neg (by simpa using rW _), add_zero, add_zero]
  have cV : w.count V.tick = b := by
    rw [show w = .record (e 0, false) :: ((List.replicate a W.tick ++ List.replicate b V.tick) ++ [.record (e 1, false)]) from rfl]
    rw [List.count_cons_of_ne (rV _), List.count_append, List.count_append, List.count_replicate_self, List.count_replicate, List.count_singleton, if_neg (by simpa using wv), if_neg (by simpa using rV _), zero_add, add_zero]
  obtain ⟨Wu', Ws'⟩ := W.it_counts w kW Wu Ws
  obtain ⟨Vu', Vs'⟩ := V.it_counts w kV Vu Vs
  rw [cW, zero_add] at Ws'; rw [cV, zero_add] at Vs'
  obtain ⟨L, -⟩ := look_leaves W V st
  let T : List (Line (N + M + 2) 2) := List.replicate a W.tick ++ List.replicate b V.tick
  have hh : ∀ ℓ ∈ T, ∃ s, ℓ = .hold s := fun ℓ h => by
    rcases List.mem_append.1 h with h | h <;> rw [List.eq_of_mem_replicate h] <;> exact ⟨_, rfl⟩
  have still : ∀ R : Page (N + M + 2), (run σ T R).shows (e 1, false) = R.shows (e 1, false) := fun R => untouched T _ _ R fun q hq => by
    rcases List.mem_append.1 hq with h | h
    · have := List.eq_of_mem_replicate h
      rw [show q = .inr W.hand from Line.hold.inj this]
      exact ⟨fun h => h W.hand_zero, fun h => by obtain ⟨i, q⟩ := W.hand_moves h; exact se i 1 q.symm⟩
    · have := List.eq_of_mem_replicate h
      rw [show q = .inr V.hand from Line.hold.inj this]
      exact ⟨fun h => h V.hand_zero, fun h => by obtain ⟨i, q⟩ := V.hand_moves h; exact te i 1 q.symm⟩
  have bk : (run σ w P).book = {(e 1, false), (e 0, false)} := by
    have first : cross σ (.record (e 0, false)) P = { P with book := {(e 0, false)} } := by rw [record_is, if_pos (by rw [sh]; simp)]; rfl
    have last : (run σ T { P with book := {(e 0, false)} }).shows (e 1, false) = true := by
      rw [still]; exact (sh _).trans (by simp)
    show (run σ (.record (e 0, false) :: (T ++ [.record (e 1, false)])) P).book = _
    rw [run_cons, first, run_append, run_cons, run_nil, record_is, if_pos last, holds_write_nothing T _ hh]
  have c1 := W.a_look_costs_one Wu' Ws'
  have K := V.it_counts W.look L Vu' Vs'
  rw [look_has_no_tick, add_zero] at K
  have c2 := V.a_look_costs_one K.1 K.2
  have whole : run σ (.record (e 0, false) :: (T ++ (.record (e 1, false) :: (W.look ++ V.look)))) P = run σ V.look (run σ W.look (run σ w P)) := by
    rw [← run_append, ← run_append]; congr 1; simp [w, T]
  show (e 0, false) ∈ (run σ (.record (e 0, false) :: (T ++ (.record (e 1, false) :: (W.look ++ V.look)))) P).book ∧ _
  simp only [show List.replicate a W.tick ++ List.replicate b V.tick = T from rfl]
  rw [whole]
  have grow : (run σ w P).book ⊆ (run σ V.look (run σ W.look (run σ w P))).book := (the_book_only_grows σ _ _).trans (the_book_only_grows σ _ _)
  refine ⟨grow (by rw [bk]; simp), grow (by rw [bk]; simp), fun j b' => ?_, c2.2, ?_⟩
  · rw [V.a_look K.2]; refine Iff.trans ?_ (c1.2 j b')
    show (W.slot j, b') ∈ insert _ _ ↔ _
    rw [Finset.mem_insert, or_iff_right]
    exact fun h => st j _ (congrArg Prod.fst h)
  · rw [c2.1, c1.1, bk, Finset.card_pair fun h => ei (congrArg Prod.fst h).symm]

/-- **two hands.** Two watches with no common measure of their rounds, going together, tell the ticks up to the product of the two -/
theorem two_hands {N M g g' : ℕ} (co : N.Coprime M) (h : g ≡ g' [MOD N]) (h' : g ≡ g' [MOD M]) : g ≡ g' [MOD N * M] := (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨h, h'⟩

end Minimal
#print axioms Minimal.Watch.it_counts
#print axioms Minimal.Watch.a_look_costs_one
#print axioms Minimal.Watch.a_look_stops_it
#print axioms Minimal.Watch.it_stays_told
#print axioms Minimal.the_book_says_how_many
#print axioms Minimal.the_ticks_between_are_told
#print axioms Minimal.like_watches_keep_together
#print axioms Minimal.with_no_watch_nothing_tells
#print axioms Minimal.and_no_rule_reads_it
#print axioms Minimal.the_page_sets_no_rate
