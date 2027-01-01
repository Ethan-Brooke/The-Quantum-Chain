/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneNumberLeft
import MinimalPage

/-!
# Early or late: what the rules of the page give, and what they cannot

A round is four crossings of one ring's own line. Put anywhere in any run of lines, on any page and with any book, it changes nothing (`a_round_anywhere`). So what does not go along with a round can't tell it, in any single case. What goes along by steps of its own comes back with it (`steps_go_along`).

This is no theorem for whatever goes along. On the page of Section 3 a tape is shifted at each moment. No record is made in the run, and at most one after it. The tape picks one moment of the run, and the page finds the strip that was moved then. One moment beside three is found 1 to 3, and after a round more at each 5 to 7 (`it_counts_the_moments`). Leave the tape where it is, and the round is not noticed (`and_without_the_tape_it_does_not`).

So the absence of a record is not enough for the absence of a trace. In Section 4 any number of rounds will do in place of one (`any_number_of_rounds`).
-/
set_option autoImplicit false

namespace Minimal
open Simple (Bits turn step)
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-! ## 1. A round anywhere -/

/-- to cross a ring's own line -/
abbrev own (a : Fin (n + 1)) : Line n m := .hold (.inl a)
/-- whether a line of a ring is stopped goes by the book alone, and crossing one doesn't change the book -/
theorem own_book (a : Fin (n + 1)) (P : Page n) : (cross σ (own a) P).book = P.book := hold_book σ _ P

/-- what the own line of `a` makes of a place: a turn, or what the records leave -/
def onto (B : Finset (Output n)) (r : Place) (a : Fin (n + 1)) (x : Place) : Place :=
  if Stopped σ B (own a) then Fin.cases (motive := fun _ => Place) x (fun b => slid (recs B b) r x) a else turn x

theorem own_is (a c : Fin (n + 1)) (P : Page n) : (cross σ (own a) P).ring c = if c = a then onto σ P.book (P.ring 0) a (P.ring c) else P.ring c := by
  unfold cross onto
  by_cases s : Stopped σ P.book (own a)
  · rw [if_pos s, if_pos s]
    by_cases ca : c = a
    · subst ca; rw [if_pos rfl]
      refine Fin.cases ?_ (fun b => ?_) c
      · exact held_zero _ P
      · rw [held_succ, if_pos rfl]; rfl
    · rw [if_neg ca]; exact held_apply σ _ P c ca
  · rw [if_neg s, if_neg s]
    by_cases ca : c = a
    · subst ca; rw [if_pos rfl]; exact if_pos rfl
    · rw [if_neg ca]; exact if_neg ca

theorem onto_four (B : Finset (Output n)) (r : Place) (a : Fin (n + 1)) (x : Place) : onto σ B r a (onto σ B r a (onto σ B r a (onto σ B r a x))) = x := by
  unfold onto
  split_ifs
  · refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    · show slid _ r (slid _ r (slid _ r (slid _ r x))) = x; rw [slid_twice, slid_twice]
  · exact turn_four x

/-- the reference moves by its own line only while the book is empty -/
theorem the_reference_stays {B : Finset (Output n)} (r x : Place) (h : B.Nonempty) : onto σ B r 0 x = x := by
  obtain ⟨o, ho⟩ := h
  exact if_pos ⟨o, ho, .inl rfl⟩
theorem free_of_the_reference (r r' : Place) (a : Fin (n + 1)) (x : Place) : onto σ ∅ r a x = onto σ ∅ r' a x := by
  unfold onto; rw [if_neg (nothing_is_stopped σ _), if_neg (nothing_is_stopped σ _)]

/-- **own lines may change places,** whatever is recorded -/
theorem own_own (a b : Fin (n + 1)) (P : Page n) : cross σ (own a) (cross σ (own b) P) = cross σ (own b) (cross σ (own a) P) := by
  by_cases ab : a = b
  · rw [ab]
  refine Page.ext (funext fun c => ?_) (by simp only [own_book])
  have zero : ∀ (d : Fin (n + 1)) (e : Fin (n + 1)) (x : Place), onto σ P.book ((cross σ (own d) P).ring 0) e x = onto σ P.book (P.ring 0) e x := fun d e x => by
    rcases P.book.eq_empty_or_nonempty with h | h
    · rw [h]; exact free_of_the_reference σ _ _ _ _
    · rw [own_is]; split_ifs with q
      · subst q; rw [the_reference_stays σ _ _ h]
      · rfl
  rw [own_is, own_is σ b c (cross σ (own a) P), own_book, own_book, zero, zero, own_is, own_is σ a c P]
  by_cases ca : c = a
  · subst ca; rw [if_pos rfl, if_neg ab, if_neg ab, if_pos rfl]
  · by_cases cb : c = b
    · subst cb; rw [if_neg ca, if_pos rfl, if_neg ca, if_pos rfl]
    · simp only [if_neg ca, if_neg cb]

/-- the own line of `a`, crossed `k` times -/
theorem own_times (a : Fin (n + 1)) (P : Page n) : ∀ k : ℕ, ((cross σ (own a))^[k] P).book = P.book ∧ (∀ c, c ≠ a → ((cross σ (own a))^[k] P).ring c = P.ring c) ∧
    ((cross σ (own a))^[k] P).ring a = (onto σ P.book (P.ring 0) a)^[k] (P.ring a) ∧ ∀ x, onto σ P.book (((cross σ (own a))^[k] P).ring 0) a x = onto σ P.book (P.ring 0) a x := by
  intro k; induction k with
  | zero => exact ⟨rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [Function.iterate_succ_apply']
    generalize (cross σ (own a))^[k] P = Q at h1 h2 h3 h4 ⊢
    refine ⟨(own_book σ a Q).trans h1, fun c ca => ?_, ?_, fun x => ?_⟩
    · rw [own_is, if_neg ca, h2 c ca]
    · rw [own_is, if_pos rfl, h1, h4, h3]
    · rcases P.book.eq_empty_or_nonempty with h | h
      · rw [h]; exact free_of_the_reference σ _ _ _ _
      · rw [own_is, h1]; split_ifs with q
        · subst q; rw [the_reference_stays σ _ _ h, the_reference_stays σ _ _ h]
        · exact h4 x
theorem own_four (a : Fin (n + 1)) (P : Page n) : (cross σ (own a))^[4] P = P := by
  obtain ⟨h1, h2, h3, _⟩ := own_times σ a P 4
  refine Page.ext (funext fun c => ?_) h1
  by_cases ca : c = a
  · subst ca; rw [h3]; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]; exact onto_four σ _ _ _ _
  · exact h2 c ca

/-- **a round:** a ring's own line, crossed four times -/
def round (a : Fin (n + 1)) : List (Line n m) := List.replicate 4 (own a)
theorem run_times (ℓ : Line n m) : ∀ (k : ℕ) (P : Page n), run σ (List.replicate k ℓ) P = (cross σ ℓ)^[k] P
  | 0, _ => rfl
  | k + 1, P => by rw [List.replicate_succ, run_cons, run_times ℓ k, Function.iterate_succ_apply]
theorem a_round_changes_nothing (a : Fin (n + 1)) (P : Page n) : run σ (round a) P = P := by rw [round, run_times, own_four]

/-- **A round, put anywhere in any run of lines, changes nothing:** not the rings and not the book, whatever was recorded before and whatever comes after. So a record made before it or after it is the same record, in every single case -/
theorem a_round_anywhere (a : Fin (n + 1)) (u v : List (Line n m)) (P : Page n) : run σ (u ++ round a ++ v) P = run σ (u ++ v) P := by
  rw [run_append, run_append, a_round_changes_nothing, ← run_append]

/-! ## 2. What goes along by steps -/

/-- own lines of any rings, one after another -/
def walkers (S : List (Fin (n + 1))) : List (Line n m) := S.map own
theorem walkers_commute (a : Fin (n + 1)) (S : List (Fin (n + 1))) : Function.Commute (cross σ (own a)) (run σ (walkers S)) := by
  induction S with
  | nil => exact fun P => rfl
  | cons b S ih =>
    intro P
    show cross σ (own a) (run σ (walkers S) (cross σ (own b) P)) = run σ (walkers S) (cross σ (own b) (cross σ (own a) P))
    rw [ih, own_own]
/-- **What goes along by steps of its own comes back with the round.** At each moment let any rings make any steps, the same at every moment. After four moments the page is as it was -/
theorem steps_go_along (S : List (Fin (n + 1))) : ∀ P : Page n, (run σ (walkers S))^[4] P = P := by
  induction S with
  | nil => exact fun P => rfl
  | cons a S ih =>
    intro P
    have e : run σ (walkers (a :: S)) = run σ (walkers S) ∘ cross σ (own a) := rfl
    rw [e, (walkers_commute σ a S).symm.comp_iterate]
    show (run σ (walkers S))^[4] ((cross σ (own a))^[4] P) = P
    rw [own_four, ih]

/-! ## 3. A page that counts moments -/
namespace Tape

/-- the places: `0` the reference, `1` and `2` the two strips, `3` to `14` the tape, `15` to `19` the first bin, `20` to `26` the second. The shift for the first strip brings the next of the tape to the first bin, and what was there one place on. So does the second, with the second bin -/
def lineA : List (Fin 27) := [19, 18, 17, 16, 15, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def lineB : List (Fin 27) := [26, 25, 24, 23, 22, 21, 20, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def shift (j : Fin 2) : Equiv.Perm (Fin 27) := if j = 0 then lineA.formPerm else lineB.formPerm

/-- **a moment at a strip:** its own line, and the shift that goes along -/
def moment (j : Fin 2) : List (Line 26 2) := [.hold (.inl (if j = 0 then 1 else 2)), .hold (.inr j)]
def moments (j : Fin 2) (k : ℕ) : List (Line 26 2) := (List.replicate k (moment j)).flatten
/-- after the run every place of the two bins is asked, always the same twelve -/
def ask : List (Line 26 2) := (List.finRange 12).map fun i => .record (⟨14 + i.val, by have := i.isLt; omega⟩, false)
/-- twelve trials: one place of the tape is marked, and it is another in each -/
def start (t : Fin 12) : Page 26 := ⟨fun a => if a.val = 3 + t.val then (true, true) else (false, false), ∅⟩
/-- what is found: nothing, or the first strip, or the second -/
def found (w : List (Line 26 2)) (t : Fin 12) : Option (Fin 2) :=
  let B := (run shift (w ++ ask) (start t)).book
  if ∃ i : Fin 5, ((⟨14 + i.val, by have := i.isLt; omega⟩, false) : Output 26) ∈ B then some 0 else if ∃ i : Fin 7, ((⟨19 + i.val, by have := i.isLt; omega⟩, false) : Output 26) ∈ B then some 1 else none

/-- one moment at the first strip and three at the second. Two of the three cancel -/
def before : List (Line 26 2) := moments 0 1 ++ moments 1 3
/-- and a round more at each -/
def after : List (Line 26 2) := before ++ moments 0 4 ++ moments 1 4
/-- a round more at each, and the tape left where it is -/
def afterAlone : List (Line 26 2) := before ++ round 1 ++ round 2

/-- **It counts the moments.** Of twelve trials the first strip is found in 1 and the second in 3. After a round more at each it is 5 and 7 -/
theorem it_counts_the_moments :
    (List.ofFn (found before) = [some 0, some 1, some 1, some 1, none, none, none, none, none, none, none, none]) ∧
    (List.ofFn (found after) = [some 0, some 1, some 1, some 1, some 0, some 0, some 0, some 0, some 1, some 1, some 1, some 1]) := by
  constructor <;> decide +kernel
/-- in no trial is anything recorded in the run, and in none is more than one record made after it -/
theorem one_record_at_most : ∀ t : Fin 12, (run shift after (start t)).book = ∅ ∧ (run shift (before ++ ask) (start t)).book.card ≤ 1 ∧ (run shift (after ++ ask) (start t)).book.card = 1 := by decide +kernel
/-- **leave the tape where it is, and the round is not noticed** -/
theorem and_without_the_tape_it_does_not (t : Fin 12) : found afterAlone t = found before t := by
  have e : ∀ P, run shift (afterAlone ++ ask) P = run shift (before ++ ask) P := fun P => by
    have h1 := a_round_anywhere shift 1 before (round 2 ++ ask) P; have h2 := a_round_anywhere shift 2 before ask P
    rw [afterAlone]; simp only [List.append_assoc] at h1 h2 ⊢; exact h1.trans h2
  unfold found; rw [e]
end Tape
end Minimal

/-! ## 4. Any number of rounds will do -/
namespace Minimal.Stages.Own
open Complex
open Simple (turn val)
variable {n : ℕ}

/-- a strip that is there goes round `k` times more -/
def moreRounds (k : ℕ) (l : List (Bool × Bool)) : List (Bool × Bool) := if l = [] then [] else l ++ (List.replicate k cycle).flatten
theorem moreRounds_is (k : ℕ) (l : List (Bool × Bool)) (ne : l ≠ []) (v : ℝ) : mix v (moreRounds k l) = mix v l + (1 - v) * (4 * k) := by
  have c : comesTo (List.replicate k cycle).flatten = 0 := by
    induction k with
    | zero => simp [comesTo]
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, comesTo_two, ih, comesTo_cycle, add_zero]
  have len : ((List.replicate k cycle).flatten.length : ℝ) = 4 * k := by simp [cycle]; ring
  rw [moreRounds, if_neg ne, mix, mix, comesTo_two, c, add_zero, List.length_append]; push_cast; rw [len]; ring

namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
include h

/-- **Any number of rounds will do.** Take one run that has one moment at `s`, and at `o` three that come to as much as one. If there is some number of rounds, one or more, after which the shares are as they were, then the squares hold for every run -/
theorem any_number_of_rounds (four : 4 ≤ n) (o s : Fin n) (x : Runs n) (m : Bool × Bool) (xs : x s = [m]) (xo : (x o).length = 3) (z : normSq (comesTo (x o)) = 2) (k : ℕ) (k1 : 1 ≤ k)
    (r : q (fun t => moreRounds k (x t)) = q x) : ∀ y a b, q y a * normSq (comesTo (y b)) = q y b * normSq (comesTo (y a)) := by
  obtain ⟨v, _, _, hv⟩ := h.one_number_is_left four
  have p := h.found x s _ xs
  have e1 := hv x o s; have e2 := hv (fun t => moreRounds k (x t)) o s
  have no : x o ≠ [] := by intro e; rw [e] at xo; simp at xo
  rw [r, moreRounds_is k _ no, moreRounds_is k _ (by rw [xs]; simp)] at e2
  have mo : mix v (x o) = 3 - 2 * v := by rw [mix, z, xo]; push_cast; ring
  rw [xs, mix_one, mo] at e1 e2
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have v1 : v = 1 := by
    have : (q x s * k) * (v - 1) ^ 2 = 0 := by linear_combination (-1 / 8 : ℝ) * ((1 + (1 - v) * (4 * k)) * e1 - e2)
    have := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left (mul_pos p k0).ne'); linarith
  intro y a b
  have := hv y a b; simp only [mix, v1] at this; linarith
end Kept
end Minimal.Stages.Own

#print axioms Minimal.a_round_anywhere
#print axioms Minimal.steps_go_along
#print axioms Minimal.Tape.it_counts_the_moments
#print axioms Minimal.Tape.one_record_at_most
#print axioms Minimal.Tape.and_without_the_tape_it_does_not
#print axioms Minimal.Stages.Own.Kept.any_number_of_rounds
