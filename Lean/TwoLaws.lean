/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import EarlyOrLate
import DrawnFree

/-!
# The two laws of the calculus of indications, and superposition

G. Spencer-Brown's two laws are that a call made again is the call, and that a crossing made again is no crossing. On the page the first is what records do (`a_record_made_again_is_the_record`), and the second is what a ring does that runs with no record (`a_side_crossed_twice`, `twice_round_is_home`).

* *The laws allow superposition and don't force it.* The page that counts moments, `Tape` in `EarlyOrLate`, is itself drawn in marks, by the same two laws (`the_tape_is_drawn_in_marks`).
* *Moments are no calls.* A moment made again is never just the moment: it counts twice at the least, and four times where the squares hold (`a_moment_made_again_is_not_the_moment`).
-/
set_option autoImplicit false

namespace Minimal
open Simple (Bits turn step)
variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- **calling, on the page:** a record made again is the record -/
theorem a_record_made_again_is_the_record (o : Output n) (P : Page n) : cross σ (.record o) (cross σ (.record o) P) = cross σ (.record o) P := by
  have e : ∀ Q : Page n, cross σ (.record o) Q = if Q.shows o then { Q with book := insert o Q.book } else Q := fun Q => if_neg fun h => h
  rw [e P]
  by_cases s : P.shows o
  · rw [if_pos s, e, if_pos (show ({ P with book := insert o P.book } : Page n).shows o = true from s)]
    simp
  · rw [if_neg s, e, if_neg s]

/-- **crossing, on the page:** two steps cross each of the two sides once -/
theorem a_side_crossed_once : ∀ p : Place, turn (turn p) = (!p.1, !p.2) := by decide
/-- and two more cross each of them again, which is no crossing -/
theorem a_side_crossed_twice : ∀ p : Place, turn (turn (turn (turn p))) = (!!p.1, !!p.2) ∧ (!!p.1, !!p.2) = p := by decide

/-- so a ring that has no record, taken twice round, is home, and so is the whole page -/
theorem twice_round_is_home (a : Fin (n + 1)) (P : Page n) : run σ (round a) P = P := a_round_changes_nothing σ a P

/-- **The page that counts is drawn in marks.** Every line of it does in marks what it does on the page, whatever the order in which the marks are redrawn. So the two laws of the mark hold in it throughout -/
theorem the_tape_is_drawn_in_marks (w : List (Line 26 2)) (P : Page 26) (z : Marks.Mk 26 2 → Bool) :
    Marks.Through Tape.shift (w.flatMap Marks.stages) (Marks.rest Tape.shift P) z ↔ z = Marks.rest Tape.shift (run Tape.shift w P) := Marks.any_run Tape.shift w P z

end Minimal

namespace Minimal.Stages.Own
open Complex
open Simple (turn val)
variable {n : ℕ}
namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
include h

/-- **Moments are no calls.** Under the rules of `RecordStays` without the round, a strip with the same moment twice is found, beside a strip with one, at least twice as often as that one, and at most four times. If a moment made again were just the moment, it would be found as often -/
theorem a_moment_made_again_is_not_the_moment (four : 4 ≤ n) (x : Runs n) (o s : Fin n) (m m' : Bool × Bool) (xo : x o = [m, m]) (xs : x s = [m']) :
    2 * q x s ≤ q x o ∧ q x o ≤ 4 * q x s ∧ q x o ≠ q x s := by
  obtain ⟨v, v0, v1, hv⟩ := h.one_number_is_left four
  have p := h.found x s m' xs
  have e := hv x o s
  rw [xo, xs, mix_one, (how_well_fringes_show v m).1, mul_one] at e
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, by rw [e]; intro c; nlinarith⟩
end Kept
end Minimal.Stages.Own

#print axioms Minimal.a_record_made_again_is_the_record
#print axioms Minimal.the_tape_is_drawn_in_marks
#print axioms Minimal.Stages.Own.Kept.a_moment_made_again_is_not_the_moment
