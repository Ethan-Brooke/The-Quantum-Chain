/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage

/-!
# Order and duration on the minimal page

1. *Before and after:* what can be reached, with no way back. This is a strict order without loops, and one page is after another exactly when something has been recorded on the way.
2. *Where an order is a fact:* only where two lines meet in a ring.
3. *How long:* a length that adds up, is never less than nought and goes by the two pages alone gives nothing to a turn. If each new record is as long as another, the length is the number of records.

A clock, a page that stands still with all of a run in it, is in `MinimalClock`. The numbering of the results goes on there. The file uses `MinimalPage`.

*Words.* A *ring* is the elementary unit: two bits, each of which takes over the value of the other, one of them turned over on the way. It has four states and runs through them in turn. A *page* is some rings, one of them the reference, together with a *book* of the records that have been made. A *line* is one operation on a page: a step of one ring, an exchange of rings (a *mover*), or a record. The *bill* counts the records.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn step steps)

variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-! ## 1. Before and after -/

/-- a page can be come to from another -/
def Comes (P Q : Page n) : Prop := ∃ w, run σ w P = Q

/-- **after:** it can be come to, and there is no way back -/
def After (P Q : Page n) : Prop := Comes σ P Q ∧ ¬ Comes σ Q P

theorem comes_self (P : Page n) : Comes σ P P := ⟨[], rfl⟩
theorem comes_on {P Q R : Page n} : Comes σ P Q → Comes σ Q R → Comes σ P R := by
  rintro ⟨w, rfl⟩ ⟨w', rfl⟩; exact ⟨w ++ w', run_append σ w w' P⟩

/-- there is a way back exactly when the book is the same -/
theorem back_iff {P Q : Page n} (h : Comes σ P Q) : Comes σ Q P ↔ Q.book = P.book := by
  obtain ⟨w, rfl⟩ := h; exact undone_exactly_when_nothing_new_is_recorded σ w P

/-- **1. One page is after another exactly when something has been recorded on the way** -/
theorem after_iff (P Q : Page n) : After σ P Q ↔ Comes σ P Q ∧ P.book ⊂ Q.book := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun b => h.2.ne ((back_iff σ h.1).1 b).symm⟩⟩
  obtain ⟨w, rfl⟩ := h.1
  exact Finset.ssubset_iff_subset_ne.2 ⟨the_book_only_grows σ w P, fun e => h.2 ((back_iff σ h.1).2 e.symm)⟩

/-- **2. It is an order, and it has no loops** -/
theorem it_is_an_order : (∀ P : Page n, ¬ After σ P P) ∧ (∀ P Q R : Page n, After σ P Q → After σ Q R → After σ P R) ∧ ∀ P Q : Page n, After σ P Q → ¬ After σ Q P := by
  refine ⟨fun P h => h.2 h.1, fun P Q R h h' => ?_, fun P Q h h' => h.2 h'.1⟩
  rw [after_iff] at *; exact ⟨comes_on σ h.1 h'.1, h.2.trans h'.2⟩

/-- **3. Whatever is come to is after, or can be undone,** and never both -/
theorem after_or_undone {P Q : Page n} (h : Comes σ P Q) : (After σ P Q ∨ Comes σ Q P) ∧ ¬ (After σ P Q ∧ Comes σ Q P) :=
  ⟨(em (Comes σ Q P)).elim .inr fun b => .inl ⟨h, b⟩, fun q => q.1.2 q.2⟩

/-! ## 2. Where an order is a fact -/

/-- the rings that a line moves -/
def Shifts : Line n m → Fin (n + 1) → Prop
  | .hold s, a => Moves σ s a
  | .record _, _ => False

/-- the rings that it moves or reads. A record reads its own ring and the reference -/
def Uses : Line n m → Fin (n + 1) → Prop
  | .hold s, a => Moves σ s a
  | .record o, a => a = 0 ∨ a = o.1.succ

/-- **two lines do not meet:** neither moves a ring that the other moves or reads -/
def Apart (ℓ ℓ' : Line n m) : Prop := ∀ a, ¬ (Shifts σ ℓ a ∧ Uses σ ℓ' a) ∧ ¬ (Shifts σ ℓ' a ∧ Uses σ ℓ a)

theorem apart_symm {ℓ ℓ' : Line n m} (h : Apart σ ℓ ℓ') : Apart σ ℓ' ℓ := fun a => (h a).symm

theorem hold_is (s : Simple.Step (n + 1) m) (P : Page n) : cross σ (.hold s) P = if Stopped σ P.book (.hold s) then held (.hold s) P else { P with ring := step σ s P.ring } := rfl
theorem record_is (o : Output n) (P : Page n) : cross σ (.record o) P = if P.shows o then { P with book := insert o P.book } else P := if_neg fun h => h

/-- what a step or a mover does to the rings, the book being what it is -/
def eff (B : Finset (Output n)) (s : Simple.Step (n + 1) m) (x : Bits (n + 1)) : Bits (n + 1) := (cross σ (.hold s) ⟨x, B⟩).ring
theorem cross_eff (s : Simple.Step (n + 1) m) (P : Page n) : cross σ (.hold s) P = ⟨eff σ P.book s P.ring, P.book⟩ := Page.ext rfl (hold_book σ s P)
theorem eff_apply (B : Finset (Output n)) (s : Simple.Step (n + 1) m) (x : Bits (n + 1)) (a : Fin (n + 1)) (h : ¬ Moves σ s a) : eff σ B s x a = x a := by
  unfold eff; rw [hold_is]; split_ifs
  · exact held_apply σ s _ a h
  · exact step_apply σ s _ a h

/-- what a step brings to a place that it moves: what stood at such a place, or a turn of what stood there, or what the records of that ring leave of a turn. Then there is a record, and nothing moves the reference -/
theorem eff_brings (B : Finset (Output n)) (s : Simple.Step (n + 1) m) (a : Fin (n + 1)) (h : Moves σ s a) :
    (∃ b, Moves σ s b ∧ ∀ x, eff σ B s x a = x b) ∨ (∀ x, eff σ B s x a = turn (x a)) ∨ ∃ c, (∀ x, eff σ B s x a = slid c (x 0) (x a)) ∧ ∀ (t : Simple.Step (n + 1) m) (x : Bits (n + 1)), eff σ B t x 0 = x 0 := by
  by_cases st : Stopped σ B (.hold s : Line n m)
  · have e : ∀ x, eff σ B s x = (held (.hold s : Line n m) ⟨x, B⟩).ring := fun x => by unfold eff; rw [hold_is, if_pos st]
    rcases s with i | j
    · have hi : a = i := h
      subst hi; clear h
      revert st e; refine Fin.cases (fun st e => ?_) (fun b st e => ?_) a
      · exact .inl ⟨0, rfl, fun x => by rw [e]; exact held_zero _ _⟩
      · refine .inr (.inr ⟨recs B b, fun x => by rw [e, held_succ, if_pos rfl], fun t x => ?_⟩)
        by_cases q : Moves σ t 0
        · obtain ⟨o, ho, -⟩ := st
          unfold eff; rw [hold_is, if_pos ⟨o, ho, .inl q⟩]; exact held_zero _ _
        · exact eff_apply σ B t x 0 q
    · exact .inl ⟨a, h, fun x => by rw [e]; rfl⟩
  · have e : ∀ x, eff σ B s x = step σ s x := fun x => by unfold eff; rw [hold_is, if_neg st]
    rcases s with i | j
    · have hi : a = i := h
      subst hi; exact .inr (.inl fun x => by rw [e]; exact if_pos rfl)
    · exact .inl ⟨σ j a, fun q => h ((σ j).injective q), fun x => by rw [e]; rfl⟩

theorem step_both (B : Finset (Output n)) {s t : Simple.Step (n + 1) m} (h : ∀ a, ¬ (Moves σ s a ∧ Moves σ t a)) (x : Bits (n + 1)) : eff σ B s (eff σ B t x) = eff σ B t (eff σ B s x) := by
  have one : ∀ {s t : Simple.Step (n + 1) m}, (∀ a, ¬ (Moves σ s a ∧ Moves σ t a)) → ∀ a, Moves σ s a → eff σ B s (eff σ B t x) a = eff σ B t (eff σ B s x) a := fun {s t} h a p => by
    have p' : ¬ Moves σ t a := fun q => h a ⟨p, q⟩
    rw [eff_apply σ B t _ a p']
    rcases eff_brings σ B s a p with ⟨b, hb, e⟩ | e | ⟨c, e, z⟩
    · rw [e, e, eff_apply σ B t _ b fun q => h b ⟨hb, q⟩]
    · rw [e, e, eff_apply σ B t _ a p']
    · rw [e, e, z, eff_apply σ B t _ a p']
  funext a
  by_cases p : Moves σ s a
  · exact one h a p
  · by_cases q : Moves σ t a
    · exact (one (fun a r => h a r.symm) a q).symm
    · rw [eff_apply σ B s _ a p, eff_apply σ B t _ a q, eff_apply σ B t _ a q, eff_apply σ B s _ a p]

theorem hold_record {s : Simple.Step (n + 1) m} {o : Output n} (h : Apart σ (.hold s) (.record o)) (P : Page n) :
    cross σ (.hold s) (cross σ (.record o) P) = cross σ (.record o) (cross σ (.hold s) P) :=
  hold_then_record σ s o (fun q => q.elim (fun q => (h 0).1 ⟨q, .inl rfl⟩) fun q => (h _).1 ⟨q, .inr rfl⟩) P

/-- **4. Two lines that do not meet have no order between them:** crossed either way round they leave the same page, whatever the page -/
theorem either_line_first {ℓ ℓ' : Line n m} (h : Apart σ ℓ ℓ') (P : Page n) : cross σ ℓ (cross σ ℓ' P) = cross σ ℓ' (cross σ ℓ P) := by
  rcases ℓ with s | o <;> rcases ℓ' with t | o'
  · rw [cross_eff σ t P, cross_eff σ s P, cross_eff, cross_eff]
    exact Page.ext (step_both σ P.book (fun a r => (h a).1 r) _) rfl
  · exact hold_record σ h P
  · exact (hold_record σ (apart_symm σ h) P).symm
  · have sh : ∀ (B : Finset (Output n)) (q : Output n), Page.shows { P with book := B } q = P.shows q := fun _ _ => rfl
    rw [record_is σ o' P, record_is σ o P]
    by_cases d : P.shows o = true <;> by_cases d' : P.shows o' = true
    · rw [if_pos d, if_pos d', record_is, record_is, if_pos ((sh _ _).trans d), if_pos ((sh _ _).trans d')]
      exact Page.ext rfl (Finset.insert_comm _ _ _)
    · rw [if_neg d', if_pos d, record_is, record_is, if_pos d, if_neg (by rw [sh]; exact d')]
    · rw [if_pos d', if_neg d, record_is, record_is, if_pos d', if_neg (by rw [sh]; exact d)]
    · rw [if_neg d', if_neg d, record_is, record_is, if_neg d', if_neg d]

/-- **5. The same of whole runs:** where no line of one meets a line of the other, either may be done first -/
theorem either_run_first {w w' : List (Line n m)} (h : ∀ ℓ ∈ w, ∀ ℓ' ∈ w', Apart σ ℓ ℓ') (P : Page n) : run σ w (run σ w' P) = run σ w' (run σ w P) := by
  have one : ∀ (ℓ : Line n m) (w' : List (Line n m)), (∀ ℓ' ∈ w', Apart σ ℓ ℓ') → ∀ P, cross σ ℓ (run σ w' P) = run σ w' (cross σ ℓ P) := by
    intro ℓ w'; induction w' with
    | nil => exact fun _ _ => rfl
    | cons a w' ih => intro g P; rw [run_cons, run_cons, ih (fun x hx => g x (List.mem_cons_of_mem _ hx)), either_line_first σ (g a List.mem_cons_self)]
  induction w generalizing P with
  | nil => rfl
  | cons ℓ w ih => rw [run_cons, run_cons, one ℓ w' (h ℓ List.mem_cons_self), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- where a step and a record meet there is a page, with nothing recorded, on which the step takes the mark away that the record reads -/
theorem a_page_that_tells (s : Simple.Step (n + 1) m) (o : Output n) (h : Moves σ s 0 ∨ Moves σ s o.1.succ) :
    ∃ x : Bits (n + 1), side o.2 (told (x 0) (x o.1.succ)) = true ∧ side o.2 (told (step σ s x 0) (step σ s x o.1.succ)) = false := by
  classical
  obtain ⟨a, b⟩ := o
  have ne : a.succ ≠ 0 := Fin.succ_ne_zero a
  rcases s with i | j
  · -- a turn, of the ring or of the reference
    obtain ⟨u, h1, h2, h3⟩ : ∃ u : Place, side b u = true ∧ side b (turn u) = false ∧ ∃ v : Place, side b v = true ∧ side b (told (turn (false, false)) v) = false := by clear h; revert b; decide
    obtain ⟨v, h4, h5⟩ := h3
    by_cases q : a.succ = i
    · refine ⟨Function.update (fun _ => (false, false)) a.succ u, ?_, ?_⟩
      · simpa [Function.update_of_ne ne.symm, told_blank] using h1
      · have : (0 : Fin (n + 1)) ≠ i := fun e => ne (q.trans e.symm)
        simp only [step, if_neg this, if_pos q, Function.update_self, Function.update_of_ne ne.symm, told_blank]; exact h2
    · have q0 : (0 : Fin (n + 1)) = i := h.elim id fun e => absurd e q
      refine ⟨Function.update (fun _ => (false, false)) a.succ v, ?_, ?_⟩
      · simpa [Function.update_of_ne ne.symm, told_blank] using h4
      · simp only [step, if_pos q0, if_neg q, Function.update_self, Function.update_of_ne ne.symm]; exact h5
  · by_cases q : σ j a.succ = a.succ
    · -- only the reference moves
      have q0 : σ j 0 ≠ 0 := h.elim id fun e => absurd q e
      have qa : σ j 0 ≠ a.succ := fun e => ne ((σ j).injective (q.trans e.symm))
      obtain ⟨v, h4, h5⟩ : ∃ v : Place, side b v = true ∧ side b (told (true, true) v) = false := by clear h; revert b; decide
      refine ⟨Function.update (Function.update (fun _ => (false, false)) (σ j 0) (true, true)) a.succ v, ?_, ?_⟩
      · simpa [Function.update_of_ne ne.symm, Function.update_of_ne q0.symm, told_blank] using h4
      · simp only [step]
        rw [q, Function.update_self, Function.update_of_ne qa, Function.update_self]; exact h5
    · obtain ⟨u, h1, h2, h3⟩ : ∃ u : Place, side b u = true ∧ side b (told u (false, false)) = false ∧ side b (told (false, false) (false, false)) = false := by clear h; revert b; decide
      refine ⟨Function.update (fun _ => (false, false)) a.succ u, ?_, ?_⟩
      · simpa [Function.update_of_ne ne.symm, told_blank] using h1
      · simp only [step]
        rw [Function.update_of_ne q]
        by_cases r : σ j 0 = a.succ
        · rw [r, Function.update_self]; exact h2
        · rw [Function.update_of_ne r]; exact h3

/-- **6. A step and a record have an order exactly where they meet.** Where the step moves the ring that is recorded, or the reference, which came first is a fact on some page. Where it moves neither, it is a fact on none -/
theorem an_order_is_a_fact_where_they_meet (s : Simple.Step (n + 1) m) (o : Output n) :
    (∀ P : Page n, cross σ (.hold s) (cross σ (.record o) P) = cross σ (.record o) (cross σ (.hold s) P)) ↔ Apart σ (.hold s) (.record o : Line n m) := by
  refine ⟨fun h => ?_, hold_record σ⟩
  by_contra c
  have mv : Moves σ s 0 ∨ Moves σ s o.1.succ := by
    by_contra q; push Not at q
    exact c fun a => ⟨fun ⟨p, r⟩ => r.elim (fun e => q.1 (e ▸ p)) fun e => q.2 (e ▸ p), fun r => r.1⟩
  obtain ⟨x, h1, h2⟩ := a_page_that_tells σ s o mv
  have e := congrArg Page.book (h ⟨x, ∅⟩)
  have l : (cross σ (.hold s) (cross σ (.record o) ⟨x, ∅⟩)).book = {o} := by
    rw [record_is, if_pos (show Page.shows (⟨x, ∅⟩ : Page n) o = true from h1), hold_book]; simp
  have r : (cross σ (.record o) (cross σ (.hold s) (⟨x, ∅⟩ : Page n))).book = ∅ := by
    rw [hold_is, if_neg (nothing_is_stopped σ (.hold s)), record_is, if_neg]
    show ¬ side o.2 (told (step σ s x 0) (step σ s x o.1.succ)) = true
    rw [h2]; decide
  rw [l, r] at e; exact Finset.singleton_ne_empty o e

/-! ## 3. How long -/

/-- **a length.** A number for two pages, one come to from the other. It goes by the two pages and by nothing else, it adds up along the way, and it is never less than nought -/
structure Length (L : Page n → Page n → ℝ) : Prop where
  adds : ∀ P Q R, Comes σ P Q → Comes σ Q R → L P R = L P Q + L Q R
  never_less : ∀ P Q, Comes σ P Q → 0 ≤ L P Q

variable {σ} {L : Page n → Page n → ℝ}

/-- **7. What can be undone has no length** -/
theorem what_can_be_undone_has_no_length (h : Length σ L) {P Q : Page n} (c : Comes σ P Q) (b : Comes σ Q P) : L P Q = 0 := by
  have none : L P P = 0 := by have := h.adds P P P (comes_self σ P) (comes_self σ P); linarith
  have := h.adds P Q P c b; have := h.never_less P Q c; have := h.never_less Q P b; linarith

/-- **8. So a turn has none, and no mover has any,** on any page -/
theorem a_turn_has_no_length (h : Length σ L) (s : Simple.Step (n + 1) m) (P : Page n) : L P (cross σ (.hold s) P) = 0 := by
  have c : Comes σ P (cross σ (.hold s) P) := ⟨[.hold s], rfl⟩
  exact what_can_be_undone_has_no_length h c ((back_iff σ c).2 (hold_book σ s P))

/-- and no run has any that records nothing new, however many lines are crossed -/
theorem no_record_no_length (h : Length σ L) (w : List (Line n m)) (P : Page n) (b : (run σ w P).book = P.book) : L P (run σ w P) = 0 :=
  what_can_be_undone_has_no_length h ⟨w, rfl⟩ ((back_iff σ ⟨w, rfl⟩).2 b)

/-- **9. The length is a count of the records.** Let each new record be as long as another. Then how long a run is, is how many records it has made, times that -/
theorem the_length_is_a_count (h : Length σ L) (c : ℝ) (alike : ∀ (P : Page n) (o : Output n), P.shows o = true → o ∉ P.book → L P (cross σ (.record o) P) = c) (w : List (Line n m)) :
    ∀ P : Page n, L P (run σ w P) = c * ((run σ w P).book.card - P.book.card) := by
  induction w with
  | nil => intro P; have e : L P P = 0 := no_record_no_length h [] P rfl
           rw [run_nil, e]; ring
  | cons ℓ w ih =>
    intro P
    have one : L P (cross σ ℓ P) = c * ((cross σ ℓ P).book.card - P.book.card) := by
      by_cases b : (cross σ ℓ P).book = P.book
      · have e : L P (cross σ ℓ P) = 0 := no_record_no_length h [ℓ] P b
        rw [b, e]; ring
      · rcases ℓ with s | o
        · exact absurd (hold_book σ s P) b
        · have d : P.shows o = true := by by_contra d; exact b (by rw [record_is, if_neg d])
          have ni : o ∉ P.book := fun i => b (by rw [record_is, if_pos d]; exact Finset.insert_eq_self.2 i)
          rw [alike P o d ni, record_is, if_pos d, Finset.card_insert_of_notMem ni]; push_cast; ring
    rw [run_cons, h.adds P (cross σ ℓ P) _ ⟨[ℓ], rfl⟩ ⟨w, rfl⟩, one, ih]; ring

/-- how many records have been made, from one page to another -/
def since (P Q : Page n) : ℝ := (Q.book.card : ℝ) - P.book.card

theorem since_is_a_length : Length σ (since (n := n)) where
  adds P Q R _ _ := by unfold since; ring
  never_less P Q := by
    rintro ⟨w, rfl⟩; unfold since
    have : (P.book.card : ℝ) ≤ (run σ w P).book.card := Nat.cast_le.2 (Finset.card_le_card (the_book_only_grows σ w P))
    linarith

/-- **10. There is such a length, and but for its unit there is one:** it is the count of the records -/
theorem there_is_one_length : Length σ (since (n := n)) ∧ (∀ (P : Page n) (o : Output n), P.shows o = true → o ∉ P.book → since P (cross σ (.record o) P) = 1) ∧
    ∀ (L : Page n → Page n → ℝ) (c : ℝ), Length σ L → (∀ (P : Page n) (o : Output n), P.shows o = true → o ∉ P.book → L P (cross σ (.record o) P) = c) → ∀ P Q, Comes σ P Q → L P Q = c * since P Q := by
  refine ⟨since_is_a_length, fun P o d ni => ?_, ?_⟩
  · unfold since; rw [record_is, if_pos d, Finset.card_insert_of_notMem ni]; push_cast; ring
  · rintro L c h a P Q ⟨w, rfl⟩; exact the_length_is_a_count h c a w P

/-- **11. The length and the order are of one kind.** A page is after another exactly when there is some length between them. And on `n` rings there is never more than `2 n` in all -/
theorem after_is_some_length (P Q : Page n) (h : Comes σ P Q) : (After σ P Q ↔ 0 < since P Q) ∧ since P Q ≤ 2 * n := by
  constructor
  · rw [after_iff]
    constructor
    · rintro ⟨_, s⟩; unfold since; have := Finset.card_lt_card s; have : (P.book.card : ℝ) < Q.book.card := by exact_mod_cast this
      linarith
    · intro p; refine ⟨h, ?_⟩
      obtain ⟨w, rfl⟩ := h
      exact Finset.ssubset_iff_subset_ne.2 ⟨the_book_only_grows σ w P, fun e => by unfold since at p; rw [← e] at p; linarith⟩
  · have : Q.book.card ≤ 2 * n := (Finset.card_le_univ _).trans (by simp [Fintype.card_prod, mul_comm])
    have : (Q.book.card : ℝ) ≤ 2 * n := by exact_mod_cast this
    have : (0 : ℝ) ≤ P.book.card := Nat.cast_nonneg _
    unfold since; linarith

/-- **each of the three is needed.** To count the lines crossed does not go by the pages: four turns leave the page that no line leaves. A number that adds up, but may be less than nought, can give a turn a length. And one that is never less, but does not add up, can too -/
theorem each_is_needed : (∀ (r : Fin (n + 1)) (x : Bits (n + 1)), run σ (List.replicate 4 (.hold (.inl r))) ⟨x, ∅⟩ = run σ [] (⟨x, ∅⟩ : Page n)) ∧
    (∃ L : Page n → Page n → ℝ, (∀ P Q R, L P R = L P Q + L Q R) ∧ ∃ P : Page n, L P (cross σ (.hold (.inl 0)) P) ≠ 0) ∧
    ∃ L : Page n → Page n → ℝ, (∀ P Q, 0 ≤ L P Q) ∧ (∀ P, L P P = 0) ∧ ∃ P : Page n, L P (cross σ (.hold (.inl 0)) P) ≠ 0 := by
  classical
  have t : ∀ (r : Fin (n + 1)) (x : Bits (n + 1)), cross σ (.hold (.inl r)) (⟨x, ∅⟩ : Page n) = ⟨step σ (.inl r) x, ∅⟩ := fun r x => if_neg (nothing_is_stopped σ _)
  refine ⟨fun r x => ?_, ⟨fun P Q => (if (Q.ring 0).1 then 1 else 0) - if (P.ring 0).1 then 1 else 0, fun _ _ _ => by ring, ⟨fun _ => (false, false), ∅⟩, ?_⟩,
    ⟨fun P Q => if P = Q then 0 else 1, fun P Q => by dsimp only; split_ifs <;> norm_num, fun P => if_pos rfl, ⟨fun _ => (false, false), ∅⟩, ?_⟩⟩
  · simp only [List.replicate, run_cons, run_nil, t]
    refine Page.ext (funext fun a => ?_) rfl
    by_cases q : a = r
    · simpa [step, q] using turn_four (x r)
    · simp [step, q]
  · rw [t]; simp [step, turn]
  · rw [t]; dsimp only
    rw [if_neg]; · norm_num
    · intro e; have := congrArg (fun P : Page n => P.ring 0) e; simp [step, turn] at this

end Minimal
#print axioms Minimal.after_iff
#print axioms Minimal.it_is_an_order
#print axioms Minimal.after_or_undone
#print axioms Minimal.either_line_first
#print axioms Minimal.either_run_first
#print axioms Minimal.an_order_is_a_fact_where_they_meet
#print axioms Minimal.what_can_be_undone_has_no_length
#print axioms Minimal.a_turn_has_no_length
#print axioms Minimal.no_record_no_length
#print axioms Minimal.the_length_is_a_count
#print axioms Minimal.there_is_one_length
#print axioms Minimal.after_is_some_length
#print axioms Minimal.each_is_needed
