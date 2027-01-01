/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import Mathlib.GroupTheory.Perm.Fin

/-!
**A meter with one mark to give, on the minimal page.**

A meter is some rings of the page: one that is home, where a marked ring stands, and a slot for each answer, all blank. To try for an answer is two lines that the page has already: exchange the home with
that answer's slot, and record what stands there. The first to try has the mark, and it is recorded. Whoever tries after finds the home blank, and a blank is not recorded. So there is just one answer.
Nothing is put in to choose, and nothing to keep the others out.
-/

set_option autoImplicit false

namespace Minimal

open Simple (Bits turn step steps)

variable {n m : ℕ} {σ : Fin m → Equiv.Perm (Fin (n + 1))} {ι : Type}

/-! ## 1. The meter -/

variable (σ ι) in
/-- **a meter:** a home, a slot for each answer, and for each slot a mover that exchanges it with the home -/
structure Meter where
  home : Fin n
  slot : ι → Fin n
  mover : ι → Fin m
  apart : Function.Injective slot
  away : ∀ a, slot a ≠ home
  brings : ∀ a, σ (mover a) = Equiv.swap home.succ (slot a).succ

namespace Meter

variable (μ : Meter σ ι)

/-- **ready:** its mark is at home, every slot is blank, and none of its rings is recorded. Nothing is asked of the rest of the page -/
structure Ready (P : Page n) : Prop where
  mark : P.shows (μ.home, false) = true
  empty : ∀ a, P.shows (μ.slot a, false) = false
  clear : ∀ o ∈ P.book, o.1 ≠ μ.home ∧ ∀ a, o.1 ≠ μ.slot a

/-- **answer `a` has it:** its slot is recorded, the home is blank, and so is every other slot -/
structure Has (a : ι) (P : Page n) : Prop where
  stands : (μ.slot a, false) ∈ P.book
  shows : P.shows (μ.slot a, false) = true
  gone : P.shows (μ.home, false) = false
  empty : ∀ b, b ≠ a → P.shows (μ.slot b, false) = false
  clear : ∀ o ∈ P.book, o.1 ≠ μ.home ∧ ∀ b, b ≠ a → o.1 ≠ μ.slot b

/-- **to try for answer `a`:** exchange the home with its slot, and record the slot -/
def attempt (a : ι) : List (Line n m) := [.hold (.inr (μ.mover a)), .record (μ.slot a, false)]

theorem attempt_is (a : ι) (P : Page n) : run σ (μ.attempt a) P = cross σ (.record (μ.slot a, false)) (cross σ (.hold (.inr (μ.mover a))) P) := by rw [attempt, run_cons, run_cons, run_nil]

/-- some answers, trying one after another -/
def tries (l : List ι) : List (Line n m) := l.flatMap μ.attempt

theorem moves (a : ι) (r : Fin (n + 1)) : Moves σ (.inr (μ.mover a)) r ↔ r = μ.home.succ ∨ r = (μ.slot a).succ := by
  show σ (μ.mover a) r ≠ r ↔ _
  rw [μ.brings, Equiv.swap_apply_ne_self_iff]
  exact and_iff_right fun e => μ.away a (Fin.succ_injective _ e).symm

theorem free (a : ι) (P : Page n) (h : ∀ o ∈ P.book, o.1 ≠ μ.home ∧ o.1 ≠ μ.slot a) : ¬ Stopped σ P.book (.hold (.inr (μ.mover a))) := by
  rintro ⟨o, ho, q | q⟩
  · rcases (μ.moves a 0).1 q with e | e <;> exact Fin.succ_ne_zero _ e.symm
  · rcases (μ.moves a o.1.succ).1 q with e | e
    · exact (h o ho).1 (Fin.succ_injective _ e)
    · exact (h o ho).2 (Fin.succ_injective _ e)

/-- the exchange, where nothing stops it -/
theorem exchanged (a : ι) (P : Page n) (h : ∀ o ∈ P.book, o.1 ≠ μ.home ∧ o.1 ≠ μ.slot a) :
    (cross σ (.hold (.inr (μ.mover a))) P).book = P.book ∧ ∀ r, (cross σ (.hold (.inr (μ.mover a))) P).reads r = P.reads (Equiv.swap μ.home (μ.slot a) r) := by
  rw [show cross σ (.hold (.inr (μ.mover a))) P = { P with ring := step σ (.inr (μ.mover a)) P.ring } from if_neg (μ.free a P h)]
  refine ⟨rfl, fun r => ?_⟩
  show told (P.ring (σ (μ.mover a) 0)) (P.ring (σ (μ.mover a) r.succ)) = told (P.ring 0) (P.ring (Equiv.swap μ.home (μ.slot a) r).succ)
  rw [μ.brings, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm, (Fin.succ_injective n).swap_apply]

theorem record_is (o : Output n) (P : Page n) : cross σ (.record o) P = if P.shows o then { P with book := insert o P.book } else P := if_neg fun h => h

/-! ## 2. The first to try has it -/

/-- **1. The first try takes the mark,** and it is recorded -/
theorem the_first_try [DecidableEq ι] (a : ι) (P : Page n) (h : μ.Ready P) : (run σ (μ.attempt a) P).book = insert (μ.slot a, false) P.book ∧ μ.Has a (run σ (μ.attempt a) P) := by
  obtain ⟨b, r⟩ := μ.exchanged a P fun o ho => ⟨(h.clear o ho).1, (h.clear o ho).2 a⟩
  set Q := cross σ (.hold (.inr (μ.mover a))) P with hQ
  have s : ∀ r', Q.shows (r', false) = P.shows (Equiv.swap μ.home (μ.slot a) r', false) := fun r' => by simp only [Page.shows, r]
  have q : run σ (μ.attempt a) P = { Q with book := insert (μ.slot a, false) Q.book } := by
    rw [attempt_is, ← hQ, record_is, if_pos (by rw [s, Equiv.swap_apply_right]; exact h.mark)]
  have sh : ∀ o, (run σ (μ.attempt a) P).shows o = Q.shows o := fun o => by rw [q]; rfl
  have bk : (run σ (μ.attempt a) P).book = insert (μ.slot a, false) P.book := by rw [q, ← b]
  refine ⟨bk, ⟨by rw [bk]; exact Finset.mem_insert_self _ _, by rw [sh, s, Equiv.swap_apply_right]; exact h.mark, by rw [sh, s, Equiv.swap_apply_left]; exact h.empty a, fun c hc => ?_, fun o ho => ?_⟩⟩
  · rw [sh, s, Equiv.swap_apply_of_ne_of_ne (μ.away c) fun e => hc (μ.apart e)]; exact h.empty c
  · rw [bk] at ho
    rcases Finset.mem_insert.1 ho with rfl | ho
    · exact ⟨μ.away a, fun c hc e => hc (μ.apart e).symm⟩
    · exact ⟨(h.clear o ho).1, fun c _ => (h.clear o ho).2 c⟩

/-- **2. Any try after it does nothing to the book,** and the answer is as it was. Another answer finds the home blank. The same one is stopped by its own record -/
theorem a_later_try [DecidableEq ι] (a b : ι) (P : Page n) (h : μ.Has a P) : (run σ (μ.attempt b) P).book = P.book ∧ μ.Has a (run σ (μ.attempt b) P) := by
  by_cases e : b = a
  · subst e
    have st : Stopped σ P.book (.hold (.inr (μ.mover b))) := ⟨_, h.stands, .inr ((μ.moves b _).2 (.inr rfl))⟩
    have q : run σ (μ.attempt b) P = P := by
      rw [attempt_is, show cross σ (.hold (.inr (μ.mover b))) P = P from if_pos st, record_is, if_pos h.shows]
      exact Page.ext rfl (Finset.insert_eq_self.2 h.stands)
    rw [q]; exact ⟨rfl, h⟩
  · obtain ⟨bk, r⟩ := μ.exchanged b P fun o ho => ⟨(h.clear o ho).1, (h.clear o ho).2 b e⟩
    set Q := cross σ (.hold (.inr (μ.mover b))) P with hQ
    have s : ∀ r', Q.shows (r', false) = P.shows (Equiv.swap μ.home (μ.slot b) r', false) := fun r' => by simp only [Page.shows, r]
    have q : run σ (μ.attempt b) P = Q := by
      rw [attempt_is, ← hQ, record_is, if_neg (by rw [s, Equiv.swap_apply_right, h.gone]; exact Bool.false_ne_true)]
    rw [q]
    refine ⟨bk, ⟨by rw [bk]; exact h.stands, ?_, by rw [s, Equiv.swap_apply_left]; exact h.empty b e, fun c hc => ?_, by rw [bk]; exact h.clear⟩⟩
    · rw [s, Equiv.swap_apply_of_ne_of_ne (μ.away a) fun k => e (μ.apart k).symm]; exact h.shows
    · rw [s]
      by_cases k : c = b
      · subst k; rw [Equiv.swap_apply_right]; exact h.gone
      · rw [Equiv.swap_apply_of_ne_of_ne (μ.away c) fun j => k (μ.apart j)]; exact h.empty c hc

theorem later_tries [DecidableEq ι] (a : ι) (l : List ι) : ∀ P : Page n, μ.Has a P → (run σ (μ.tries l) P).book = P.book ∧ μ.Has a (run σ (μ.tries l) P) := by
  induction l with
  | nil => exact fun P h => ⟨rfl, h⟩
  | cons b l ih =>
    intro P h
    obtain ⟨b1, h1⟩ := μ.a_later_try a b P h
    obtain ⟨b2, h2⟩ := ih _ h1
    rw [tries, List.flatMap_cons, run_append]; exact ⟨b2.trans b1, h2⟩

/-- **3. The first to try has it.** However many try, and in whatever order, one record is made, and it is the first one's -/
theorem the_first_has_it [DecidableEq ι] (a : ι) (l : List ι) (P : Page n) (h : μ.Ready P) :
    (run σ (μ.tries (a :: l)) P).book = insert (μ.slot a, false) P.book ∧ μ.Has a (run σ (μ.tries (a :: l)) P) := by
  obtain ⟨b1, h1⟩ := μ.the_first_try a P h
  obtain ⟨b2, h2⟩ := μ.later_tries a l _ h1
  rw [tries, List.flatMap_cons, run_append]; exact ⟨b2.trans b1, h2⟩

/-- **4. Just one answer comes,** if any try is made at all -/
theorem just_one_answer [DecidableEq ι] (l : List ι) (some' : l ≠ []) (P : Page n) (h : μ.Ready P) : ∃! a, (μ.slot a, false) ∈ (run σ (μ.tries l) P).book := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil some'
  obtain ⟨-, k⟩ := μ.the_first_has_it a l P h
  exact ⟨a, k.stands, fun b hb => by_contra fun e => (k.clear _ hb).2 b e rfl⟩

/-- and none, if none is made -/
theorem no_try_no_answer (P : Page n) (h : μ.Ready P) : ¬ ∃ a, (μ.slot a, false) ∈ (run σ (μ.tries []) P).book := fun ⟨a, ha⟩ => (h.clear _ ha).2 a rfl

/-- **5. It costs one record,** however many try -/
theorem it_costs_one [DecidableEq ι] (l : List ι) (some' : l ≠ []) (P : Page n) (h : μ.Ready P) : (run σ (μ.tries l) P).book.card = P.book.card + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil some'
  rw [(μ.the_first_has_it a l P h).1, Finset.card_insert_of_notMem fun q => (h.clear _ q).2 a rfl]

/-- **6. It stays,** whatever lines are crossed after, on the meter or off it -/
theorem it_stays [DecidableEq ι] (a : ι) (l : List ι) (P : Page n) (h : μ.Ready P) (w : List (Line n m)) :
    (μ.slot a, false) ∈ (run σ w (run σ (μ.tries (a :: l)) P)).book ∧ (run σ w (run σ (μ.tries (a :: l)) P)).shows (μ.slot a, false) = true := by
  obtain ⟨-, k⟩ := μ.the_first_has_it a l P h
  refine ⟨the_book_only_grows σ w _ k.stands, ?_⟩
  rw [what_is_recorded_stays σ w _ _ k.stands]; exact k.shows

/-- **7. And it can't be undone** -/
theorem it_can_not_be_undone [DecidableEq ι] (l : List ι) (some' : l ≠ []) (P : Page n) (h : μ.Ready P) : ¬ ∃ w, run σ w (run σ (μ.tries l) P) = P := fun q => by
  have := congrArg Finset.card ((undone_exactly_when_nothing_new_is_recorded σ _ P).1 q)
  rw [μ.it_costs_one l some' P h] at this; omega

/-- **8. What is measured is left alone:** every ring that is not the meter's reads as it did -/
theorem the_rest_is_left_alone [DecidableEq ι] (l : List ι) (P : Page n) (h : μ.Ready P) (r : Fin n) (hr : r ≠ μ.home) (hs : ∀ a, r ≠ μ.slot a) : (run σ (μ.tries l) P).reads r = P.reads r := by
  have one : ∀ (b : ι) (P : Page n), (run σ (μ.attempt b) P).reads r = P.reads r := fun b P => by
    have e : (cross σ (.hold (.inr (μ.mover b))) P).reads r = P.reads r := by
      by_cases st : Stopped σ P.book (.hold (.inr (μ.mover b)))
      · rw [show cross σ (.hold (.inr (μ.mover b))) P = P from if_pos st]
      · rw [show cross σ (.hold (.inr (μ.mover b))) P = { P with ring := step σ (.inr (μ.mover b)) P.ring } from if_neg st]
        show told (step σ (.inr (μ.mover b)) P.ring 0) (step σ (.inr (μ.mover b)) P.ring r.succ) = _
        rw [step_apply σ _ _ 0 fun q => ?_, step_apply σ _ _ r.succ fun q => ?_]; · rfl
        · rcases (μ.moves b _).1 q with e | e
          · exact hr (Fin.succ_injective _ e)
          · exact hs b (Fin.succ_injective _ e)
        · rcases (μ.moves b _).1 q with e | e <;> exact Fin.succ_ne_zero _ e.symm
    rw [attempt_is, record_is]; split_ifs <;> exact e
  clear h
  induction l generalizing P with
  | nil => rfl
  | cons b l ih => rw [tries, List.flatMap_cons, run_append]; exact (ih _).trans (one b P)

/-! ## 3. Which -/

/-- **9. Whoever tries can have it,** if it comes first -/
theorem whoever_tries_can_have_it [DecidableEq ι] (l : List ι) (a : ι) (ha : a ∈ l) (P : Page n) (h : μ.Ready P) : ∃ l', l'.Perm l ∧ (μ.slot a, false) ∈ (run σ (μ.tries l') P).book :=
  ⟨a :: l.erase a, (List.perm_cons_erase ha).symm, (μ.the_first_has_it a _ P h).2.stands⟩

/-- **10. Which came first is a fact, and it is no fact of the page before.** From one page, with the same two tries, the two orders end on two pages, with two answers -/
theorem the_page_before_does_not_say [DecidableEq ι] (a b : ι) (ne : a ≠ b) (P : Page n) (h : μ.Ready P) :
    (μ.slot a, false) ∈ (run σ (μ.tries [a, b]) P).book ∧ (μ.slot b, false) ∉ (run σ (μ.tries [a, b]) P).book ∧
      (μ.slot b, false) ∈ (run σ (μ.tries [b, a]) P).book ∧ (μ.slot a, false) ∉ (run σ (μ.tries [b, a]) P).book := by
  have k1 := (μ.the_first_has_it a [b] P h).2; have k2 := (μ.the_first_has_it b [a] P h).2
  exact ⟨k1.stands, fun q => (k1.clear _ q).2 b ne.symm rfl, k2.stands, fun q => (k2.clear _ q).2 a ne rfl⟩

open Classical in
/-- the page with the slots renamed: what stood in the slot of `π a` stands in the slot of `a` -/
noncomputable def rename (π : Equiv.Perm ι) (P : Page n) : Page n := { P with ring := fun r => if h : ∃ a, (μ.slot a).succ = r then P.ring (μ.slot (π h.choose)).succ else P.ring r }

/-- **11. No rule says which from the page before.** Let the slots stand alike. Then a rule that picks an answer from the page, and goes along when the answers are renamed, there is none -/
theorem no_rule_says_which [DecidableEq ι] (two : ∃ a b : ι, a ≠ b) (P : Page n) (alike : ∀ a b, P.ring (μ.slot a).succ = P.ring (μ.slot b).succ) (pick : Page n → ι) :
    ¬ ∀ (π : Equiv.Perm ι) (Q : Page n), pick (μ.rename π Q) = π.symm (pick Q) := fun fair => by
  have same : ∀ π, μ.rename π P = P := fun π => by
    refine Page.ext (funext fun r => ?_) rfl
    simp only [rename]
    split_ifs with h
    · rw [alike _ h.choose, h.choose_spec]
    · rfl
  obtain ⟨a, b, ne⟩ := two
  obtain ⟨c, hc⟩ : ∃ c, c ≠ pick P := by by_cases e : a = pick P; exacts [⟨b, fun q => ne (e.trans q.symm)⟩, ⟨a, e⟩]
  have := fair (Equiv.swap (pick P) c) P
  rw [same, Equiv.symm_swap, Equiv.swap_apply_left] at this
  exact hc this.symm

/-! ## 4. There is one -/

/-- **12. There is a meter for any number of answers,** on the page with a mover for each two of its rings, and it is ready -/
theorem there_is_one (k : ℕ) : ∃ (μ : Meter (n := k + 1) (everyExchange (k + 1 + 1)) (Fin k)) (P : Page (k + 1)), μ.Ready P ∧ P.book = ∅ ∧ ∀ a b, P.ring (μ.slot a).succ = P.ring (μ.slot b).succ := by
  refine ⟨⟨0, Fin.succ, fun a => finProdFinEquiv ((0 : Fin (k + 1)).succ, a.succ.succ), Fin.succ_injective k, fun a => Fin.succ_ne_zero a, fun a => by rw [everyExchange, Equiv.symm_apply_apply]⟩,
    blank fun r => if r = 0 then (true, true) else (false, false), ⟨?_, fun a => ?_, by simp [blank]⟩, rfl, fun a b => ?_⟩
  · rw [Page.shows, blank_reads]; rfl
  · rw [Page.shows, blank_reads]; simp [side, Fin.succ_ne_zero]
  · simp [blank, Fin.succ_ne_zero]

end Meter

/-! ## 5. How often, over all the orders -/

/-- **13. Of all the orders that there are,** the part in which one of `a`'s comes first is the part of them that are `a`'s -/
theorem first_of_all_the_orders {N : ℕ} {A : Type*} [DecidableEq A] (answer : Fin (N + 1) → A) (a : A) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin (N + 1)) => answer (π 0) = a).card * (N + 1) = Fintype.card (Equiv.Perm (Fin (N + 1))) * (Finset.univ.filter fun i => answer i = a).card := by
  have e : (Finset.univ.filter fun π : Equiv.Perm (Fin (N + 1)) => answer (π 0) = a).card = (Finset.univ.filter fun i => answer i = a).card * Fintype.card (Equiv.Perm (Fin N)) := by
    rw [← Finset.card_univ (α := Equiv.Perm (Fin N)), ← Finset.card_product]
    refine Finset.card_equiv Equiv.Perm.decomposeFin fun π => ?_
    have z : π 0 = (Equiv.Perm.decomposeFin π).1 := by
      conv_lhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply π]
      exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
    simp [z]
  rw [e, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ]; ring

end Minimal
#print axioms Minimal.Meter.the_first_has_it
#print axioms Minimal.Meter.just_one_answer
#print axioms Minimal.Meter.no_try_no_answer
#print axioms Minimal.Meter.it_costs_one
#print axioms Minimal.Meter.it_stays
#print axioms Minimal.Meter.it_can_not_be_undone
#print axioms Minimal.Meter.the_rest_is_left_alone
#print axioms Minimal.Meter.whoever_tries_can_have_it
#print axioms Minimal.Meter.the_page_before_does_not_say
#print axioms Minimal.Meter.no_rule_says_which
#print axioms Minimal.Meter.there_is_one
#print axioms Minimal.first_of_all_the_orders
