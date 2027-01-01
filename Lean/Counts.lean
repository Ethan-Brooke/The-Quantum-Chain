/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Price

/-!
**Which of the words on price are needed, what stands while raw, and the counts that are one.**
-/

set_option autoImplicit false

namespace Forcing

open Minimal.Stages (Reading Run Event State share)
open Simple (turn)

/-- a price that is a sum of what each record costs goes by the tally -/
theorem sums_go_by_tally {S : Type} [Fintype S] [DecidableEq S] (w : S → ℝ) : ByTally fun K : Finset S => ∑ p ∈ K, w p := by
  have e : ∀ F : List (Finset S), (F.map fun K => ∑ p ∈ K, w p).sum = ∑ p, (F.countP (fun K => p ∈ K) : ℝ) * w p := fun F => by
    induction F with
    | nil => simp
    | cons K F ih =>
      rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K), Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ K) (fun p => (((K :: F).countP fun K => p ∈ K : ℕ) : ℝ) * w p), Finset.filter_mem_eq_inter, Finset.univ_inter, ← add_assoc, ← Finset.sum_add_distrib]
      refine congrArg₂ _ (Finset.sum_congr rfl fun p hp => ?_) (Finset.sum_congr rfl fun p hp => ?_)
      · rw [List.countP_cons]; simp [hp]; ring
      · have : p ∉ K := (Finset.mem_filter.1 hp).2
        rw [List.countP_cons]; simp [this]
  intro F G h
  rw [e, e]; exact Finset.sum_congr rfl fun p _ => by rw [h p]

/-- **The model's occupant meets every word of it,** with each record at one -/
theorem the_model_is_an_occupant [Minimal.Stages.Movers] : Occupant (model 2) ∧ OneWay (model 2) ∧ (ByTally fun K : Finset (Fin 2 × Bool) => (K.card : ℝ)) ∧ NoBillChanges (fun K : Finset (Fin 2 × Bool) => (K.card : ℝ)) (model 2) := by
  obtain ⟨r, l, o, -⟩ := the_model_is_strips 2
  refine ⟨⟨r, ?_⟩, o, by simpa using sums_go_by_tally (S := Fin 2 × Bool) fun _ => 1, fun s x y => ?_⟩
  · obtain ⟨u, hu⟩ := any_arrangement (Equiv.swap (0 : Fin 2) 1) fun _ => 0
    have st : ∀ (x : Reading 2) a, strip (marks x) a = x a := fun x a => by simp [strip, marks]
    have : ∀ x : Reading 2, strip (marks (Minimal.Stages.run u x)) 0 = strip (marks x) 1 ∧ strip (marks (Minimal.Stages.run u x)) 1 = strip (marks x) 0 := fun x => by
      rw [st, st, st, st, hu]; simp
    exact ⟨u, this⟩
  · have := l s x y
    show ((kept _ _).card : ℝ) = ((kept _ _).card : ℝ)
    rw [kept_card, kept_card, this]

/-- the first strip's records at one and the second's at two -/
def dear (p : Fin 2 × Bool) : ℕ := if p.1 = 0 then 1 else 2

/-- **Why they must be exchanged.** Two strips side by side that nothing exchanges. They run, there is one way round, costs go by the tally, raw no bill changes, and a record of the one costs twice a record of the other -/
theorem without_the_exchange : Runs sideBySide ∧ OneWay sideBySide ∧ ∃ V : Finset (Fin 2 × Bool) → ℝ, ByTally V ∧ (∀ K, 0 ≤ V K) ∧ NoBillChanges V sideBySide ∧ V {(0, false)} = 1 ∧ V {(1, false)} = 2 := by
  refine ⟨beside_the_strip.2.2.1, beside_the_strip.2.2.2.2.1, fun K => ∑ p ∈ K, (dear p : ℝ), sums_go_by_tally _, fun K => Finset.sum_nonneg fun p _ => Nat.cast_nonneg _, ?_, by simp [dear], by simp [dear]⟩
  have : ∀ (s : Fin 2) (x y : Reading 2), ∑ p ∈ kept (marks (sideBySide.does s x)) (marks (sideBySide.does s y)), dear p = ∑ p ∈ kept (marks x) (marks y), dear p := by decide +kernel
  intro s x y
  have q := congrArg (Nat.cast (R := ℝ)) (this s x y)
  push_cast at q; exact q

/-- **Why one way round.** Two strips that run and are exchanged, and a mirror held to the one. Every record costs the same, raw no bill changes, and there is no one way round -/
theorem without_one_way_round : Occupant mirrored ∧ (ByTally fun K : Finset (Fin 2 × Bool) => (K.card : ℝ)) ∧ NoBillChanges (fun K : Finset (Fin 2 × Bool) => (K.card : ℝ)) mirrored ∧ ¬ OneWay mirrored := by
  refine ⟨⟨beside_the_strip.2.1.1, ([2] : List (Fin 4)), ?_⟩, by simpa using sums_go_by_tally (S := Fin 2 × Bool) fun _ => 1, fun s x y => ?_, beside_the_strip.2.1.2.2.1⟩
  · show ∀ x : Reading 2, strip (marks (mirrored.go ([2] : List (Fin 4)) x)) 0 = strip (marks x) 1 ∧ strip (marks (mirrored.go ([2] : List (Fin 4)) x)) 1 = strip (marks x) 0
    decide
  · show ((kept _ _).card : ℝ) = ((kept _ _).card : ℝ)
    rw [kept_card, kept_card, beside_the_strip.2.1.2.1 s x y]

/-- **Why raw must change no bill.** On the model itself, let the two strips' records cost one and two. Costs go by the tally, and the exchange changes a bill -/
theorem without_no_bill_changes [Minimal.Stages.Movers] : ∃ V : Finset (Fin 2 × Bool) → ℝ, ByTally V ∧ V {(0, false)} = 1 ∧ V {(1, false)} = 2 ∧ ¬ NoBillChanges V (model 2) := by
  have a : (fun K : Finset (Fin 2 × Bool) => ∑ p ∈ K, (dear p : ℝ)) {(0, false)} = 1 := by simp [dear]
  have b : (fun K : Finset (Fin 2 × Bool) => ∑ p ∈ K, (dear p : ℝ)) {(1, false)} = 2 := by simp [dear]
  refine ⟨_, sums_go_by_tally _, a, b, fun h => ?_⟩
  obtain ⟨ε, e⟩ := the_occupants_price the_model_is_an_occupant.1 (sums_go_by_tally _) h
  have p := e {(0, false)}; have q := e {(1, false)}
  rw [Finset.card_singleton] at p q
  have : (1 : ℝ) = 2 := a.symm.trans (p.trans (q.symm.trans b))
  norm_num at this

/-- **Why the tally.** On the model itself, let `k` records together cost `k` times `k`. Raw, no bill changes, and yet two records cost four times what one does -/
theorem without_the_tally [Minimal.Stages.Movers] : ∃ V : Finset (Fin 2 × Bool) → ℝ, (∀ K, 0 ≤ V K) ∧ NoBillChanges V (model 2) ∧ V {(0, false)} = 1 ∧ V {(0, false), (0, true)} = 4 := by
  refine ⟨fun K => (K.card : ℝ) ^ 2, fun K => sq_nonneg _, fun s x y => ?_, by simp, ?_⟩
  · have := model_nothing_lost 2 s x y
    show ((kept _ _).card : ℝ) ^ 2 = ((kept _ _).card : ℝ) ^ 2
    rw [kept_card, kept_card, this]
  · show ((({(0, false), (0, true)} : Finset (Fin 2 × Bool)).card : ℝ)) ^ 2 = 4
    rw [show ({(0, false), (0, true)} : Finset (Fin 2 × Bool)).card = 2 by decide]; norm_num

/-- **Why something must cost.** With records free, no bill ever changes, and a step may lose what it likes -/
theorem if_records_were_free : Occupant looksFirst ∧ OneWay looksFirst ∧ (ByTally fun _ : Finset (Fin 2 × Bool) => (0 : ℝ)) ∧ NoBillChanges (fun _ => 0) looksFirst ∧ ¬ NothingLost looksFirst :=
  ⟨⟨beside_the_strip.1.1, ([2] : List (Fin 4)), (by decide : ∀ x : Reading 2, strip (marks (looksFirst.go ([2] : List (Fin 4)) x)) 0 = strip (marks x) 1 ∧ strip (marks (looksFirst.go ([2] : List (Fin 4)) x)) 1 = strip (marks x) 0)⟩, beside_the_strip.1.2.2.1, by simpa using sums_go_by_tally (S := Fin 2 × Bool) fun _ => 0, fun _ _ _ => rfl, beside_the_strip.1.2.1⟩

/-- **Raw, nothing stands.** Whatever question is asked of the reading, if no raw step ever changes the answer, it has only the one answer. So an answer that stays is had only by stopping some step -/
theorem raw_nothing_stands {S : Type} [Fintype S] [DecidableEq S] {C : System S} (h : AllReached C) {β : Type} (f : (S → Bool) → β) (stays : ∀ s x, f (C.reads (C.does s x)) = f (C.reads x)) : ∀ o o', f o = f o' := by
  have go : ∀ (w : List C.Step) x, f (C.reads (C.go w x)) = f (C.reads x) := fun w => by
    induction w with
    | nil => exact fun x => rfl
    | cons s w ih => exact fun x => (ih _).trans (stays s x)
  obtain ⟨⟨x⟩, r⟩ := h
  intro o o'
  obtain ⟨w, rfl⟩ := r x o; obtain ⟨w', rfl⟩ := r x o'
  rw [go, go]

end Forcing

namespace Minimal

open Simple (Bits step)

variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- how many lines of a run put something new in the book -/
def newOnes : List (Line n m) → Page n → ℕ
  | [], _ => 0
  | ℓ :: w, P => (if (cross σ ℓ P).book = P.book then 0 else 1) + newOnes w (cross σ ℓ P)

theorem one_line (ℓ : Line n m) (P : Page n) : (cross σ ℓ P).book.card = P.book.card + if (cross σ ℓ P).book = P.book then 0 else 1 := by
  unfold cross
  split_ifs with s h h
  · rw [h]; rfl
  · exact absurd (held_book ℓ P) h
  · rw [h]; rfl
  · cases ℓ with
    | hold s' => exact absurd rfl h
    | record o =>
      dsimp only at h ⊢
      split_ifs at h ⊢ with d
      · exact Finset.card_insert_of_notMem fun q => h (Finset.insert_eq_self.2 q)
      · exact absurd rfl h

/-- **The counts are one.** Go from one page to another by any run. These four are the same number `k`:
the lines that made a new record; the records in the second book and not in the first; how much larger the second book is; and how many times over the readings left open were halved. So whatever road was taken, it is the same -/
theorem the_counts_are_one (w : List (Line n m)) (P : Page n) :
    newOnes σ w P = ((run σ w P).book \ P.book).card ∧ (run σ w P).book.card = P.book.card + newOnes σ w P ∧
    (leftOpen P.book).card = 2 ^ newOnes σ w P * (leftOpen (run σ w P).book).card := by
  have grow : ∀ (w : List (Line n m)) (P : Page n), (run σ w P).book.card = P.book.card + newOnes σ w P := fun w => by
    induction w with
    | nil => intro P; rfl
    | cons ℓ w ih => intro P; rw [run_cons, ih, one_line, newOnes]; omega
  have g := grow w P
  have sub := the_book_only_grows σ w P
  refine ⟨by rw [Finset.card_sdiff_of_subset sub]; omega, g, ?_⟩
  have a := how_many_are_left P.book; have b := how_many_are_left (run σ w P).book
  rw [g, pow_add] at b
  refine Nat.eq_of_mul_eq_mul_right (pow_pos two_pos P.book.card) ?_
  rw [a, ← b]; ring

/-- **And the bill is that count, in ε.** `stillOpen` is how many yes-or-no's are still open, the logarithm to base 2 of the readings left. At one price for each record, what a run costs is ε for each yes-or-no that it settles -/
theorem the_bill_is_what_is_settled (ε : ℝ) (w : List (Line n m)) (P : Page n) :
    ε * (run σ w P).book.card - ε * P.book.card = ε * stillOpen P.book - ε * stillOpen (run σ w P).book := by
  have a := (the_balance P.book).1; have b := (the_balance (run σ w P).book).1
  have a' : (stillOpen P.book : ℝ) + P.book.card = 2 * n := by exact_mod_cast a
  have b' : (stillOpen (run σ w P).book : ℝ) + (run σ w P).book.card = 2 * n := by exact_mod_cast b
  linear_combination ε * b' - ε * a'

end Minimal
#print axioms Forcing.the_model_is_an_occupant
#print axioms Forcing.without_the_exchange
#print axioms Forcing.without_one_way_round
#print axioms Forcing.without_no_bill_changes
#print axioms Forcing.without_the_tally
#print axioms Forcing.if_records_were_free
#print axioms Forcing.raw_nothing_stands
#print axioms Minimal.the_counts_are_one
#print axioms Minimal.the_bill_is_what_is_settled
