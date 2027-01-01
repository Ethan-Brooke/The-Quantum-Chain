/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheMark
import MinimalChain

/-!
**The page: marks, the strip, records.** Gathered as `theorem1` to `theorem11`. (The numbers are those of the names `MainPaper.theoremN`, and not those of the article.) Most only name what is proved in `TheMark`, `MinimalPage` and `MinimalChain`.
A place is `(p, q)`, and 1 is written for marked.
-/

set_option autoImplicit false

namespace MainPaper

open Minimal
open Simple (Bits turn)

/-! ## 1. The ring -/

/-- **A mark.** (a) Every drawing comes to the mark or to nothing by the two laws, and two drawings are the same by the two laws exactly when both come to the mark or both come to nothing. (b) A mark with a row of things under it comes to the mark exactly when none of them does. (c) No other yes-or-no on drawings is left alone by the two laws, says yes to the mark and no to nothing -/
theorem theorem1 : (∀ f : Mark.Form, Mark.Same f .blank ∨ Mark.Same f (.mark .blank)) ∧ (∀ f g : Mark.Form, Mark.Same f g ↔ Mark.value f = Mark.value g) ∧
    (∀ l : List Mark.Form, Mark.value (.mark (Mark.row l)) = true ↔ ∀ f ∈ l, Mark.value f = false) ∧
    ∀ v : Mark.Form → Bool, (∀ f g, Mark.Same f g → v f = v g) → v .blank = false → v (.mark .blank) = true → v = Mark.value :=
  ⟨fun f => by cases h : Mark.value f; exacts [.inl ((Mark.the_two_laws _ _).2 h), .inr ((Mark.the_two_laws _ _).2 h)], Mark.the_two_laws, fun l => by rw [Mark.cross_is, Mark.cross_true]; simp, Mark.there_is_no_other⟩

/-- **a memory.** Two marks, each under the other, stand still in just two ways: the one marked and the other not -/
theorem a_memory : ∀ x y : Bool, (x = Mark.cross [y] ∧ y = Mark.cross [x]) ↔ y = !x := by decide

/-- counting in twos: the first output changes at every step, and the second when the first was marked -/
def inTwos (p : Place) : Place := (!p.1, xor p.2 p.1)

/-- **The turn.** The turn takes `(p, q)` to `(not q, p)`. (a) Twice turns both over, and four times is home. (b) A rule that runs through all four places, and changes just one output at every step, is the turn or the turn back.
(c) Neither condition can be left out. To change the first output alone changes just one, and never comes to all four places. Counting in twos runs through all four, and changes both outputs at two of its steps -/
theorem theorem2 : ((∀ p : Place, turn (turn p) = (!p.1, !p.2)) ∧ ∀ p : Place, turn^[4] p = p) ∧
    (∀ f : Place → Place, (∀ p q, ∃ k : Fin 4, f^[k] p = q) → (∀ p, (f p).1 = p.1 ↔ (f p).2 ≠ p.2) → (∀ p, f p = turn p) ∨ ∀ p, f p = turn (turn (turn p))) ∧
    ((∀ p : Place, (!p.1, p.2).1 = p.1 ↔ (!p.1, p.2).2 ≠ p.2) ∧ ¬ ∀ p q : Place, ∃ k : Fin 4, (fun x : Place => (!x.1, x.2))^[k] p = q) ∧
    (∀ p q : Place, ∃ k : Fin 4, inTwos^[k] p = q) ∧ (Finset.univ.filter fun p : Place => (inTwos p).1 ≠ p.1 ∧ (inTwos p).2 ≠ p.2).card = 2 :=
  ⟨⟨by decide, turn_four⟩, the_turn_is_the_only_one, and_both_conditions_are_needed.2.2, by decide, by decide⟩

/-! ## 2. The strip -/

/-- a strip with two stations and two edges, and a step along it. The seam lies between station 0 and station 1. Passing it changes the edge when the strip has a twist -/
def along (twist : Bool) (x : Bool × Bool) : Bool × Bool := (!x.1, xor x.2 (twist && !x.1))

/-- where a place lies on the strip: its station says if the two outputs differ, and its edge is the first output -/
def onStrip : Place ≃ Bool × Bool where
  toFun p := (xor p.1 p.2, p.1)
  invFun x := (x.2, xor x.1 x.2)
  left_inv := by decide
  right_inv := by decide

/-- **The strip.** (a) The turn is a step along the twisted strip. (b) Once round is the other edge at the same station, and twice round is home. Round a plain strip, once is home. (c) However the four places are named, the turn is no step along a plain strip -/
theorem theorem3 : (∀ p : Place, onStrip (turn p) = along true (onStrip p)) ∧
    ((∀ x, (along true)^[2] x = (x.1, !x.2)) ∧ (∀ x, (along true)^[4] x = x) ∧ ∀ x, (along false)^[2] x = x) ∧
    ∀ e : Place ≃ Bool × Bool, ¬ ∀ p, e (turn p) = along false (e p) :=
  ⟨by decide, by decide, fun e h => absurd (e.injective (show e (turn (turn (true, true))) = e (true, true) by rw [h, h]; exact (by decide : ∀ x, (along false)^[2] x = x) _)) (by decide)⟩

/-- **Raw, it has no side.** (a) Whatever the turn leaves alone is the same at all four places. (b) On a plain strip something is left alone, and it is not the same at every place: the edge -/
theorem theorem4 : (∀ {β : Type} (f : Place → β), (∀ p, f (turn p) = f p) → ∀ p q, f p = f q) ∧
    (∀ x, (along false x).2 = x.2) ∧ ¬ ∀ x y : Bool × Bool, x.2 = y.2 :=
  ⟨fun f h => raw_it_has_no_side f h, by decide, by decide⟩

/-! ## 3. A record -/

/-- **Told against another.** `on` counts the turns from `(0, 0)`. (a) A ring told against another stands as many turns on as it is ahead of it. (b) Turn both, and nothing told is changed -/
theorem theorem5 : (∀ r x : Place, on (told r x) = on x - on r) ∧ ∀ r x : Place, told (turn r) (turn x) = told r x := ⟨by decide, told_both⟩

/-- **A record is a cut.** (a) A step leaves the first output alone exactly from station 1, and the second exactly from station 0. So to keep one output is to cut the strip at one place, across both edges.
(b) With some outputs recorded, what no allowed step alters is just what the recorded outputs settle. (c) One output recorded leaves two places, and one step joins them. Both leave one place -/
theorem theorem6 : (∀ p : Place, ((turn p).1 = p.1 ↔ (onStrip p).1 = true) ∧ ((turn p).2 = p.2 ↔ (onStrip p).1 = false)) ∧
    (∀ {β : Type} (a b : Bool) (f : Place → β), (∀ p, leaves a b p → f (turn p) = f p) ↔ ∀ p q : Place, (a = true → side false p = side false q) → (b = true → side true p = side true q) → f p = f q) ∧
    (Finset.univ.filter fun p : Place => p.1 = true) = {(true, false), (true, true)} ∧ turn (true, false) = (true, true) ∧ (Finset.univ.filter fun p : Place => p.1 = true ∧ p.2 = true) = {(true, true)} :=
  ⟨by decide, fun a b f => what_has_an_answer a b f, by decide, by decide, by decide⟩

/-- **found by turning.** From each place just one number of turns, of 0 to 3, brings both outputs to stand marked -/
theorem found_by_turning : ∀ p : Place, (Finset.univ.filter fun k : Fin 4 => turn^[k] p = (true, true)).card = 1 := by decide

variable {n m : ℕ} (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- **What a record does on the page.** (a) An output that stands marked is recorded when it is asked, and one that does not is not. (b) The own line of a ring turns it while it has no record. With one output recorded it turns the other output over, and with both it does nothing. While any record stands, the reference's own line does nothing, and nor does a mover that would move the recorded ring or the reference.
(c) Whatever lines are crossed after, a recorded output reads as it did. (d) Asked again, the answer is the same, and no more is recorded -/
theorem theorem7 (P : Page n) (o : Output n) :
    ((cross σ (.record o) P).book = if P.shows o then insert o P.book else P.book) ∧
    ((∀ a, (cross σ (.hold (.inl a.succ)) P).book = P.book ∧ (cross σ (.hold (.inl a.succ)) P).reads = Function.update P.reads a (ownStep (recs P.book a) (P.reads a))) ∧
      (o ∈ P.book → cross σ (.hold (.inl 0)) P = P ∧ ∀ j, σ j 0 ≠ 0 ∨ σ j o.1.succ ≠ o.1.succ → cross σ (.hold (.inr j)) P = P)) ∧
    (o ∈ P.book → ∀ w : List (Line n m), (run σ w P).shows o = P.shows o) ∧
    cross σ (.record o) (cross σ (.record o) P) = cross σ (.record o) P := by
  refine ⟨?_, ⟨fun a => own_line σ a P, fun h => ⟨?_, fun j q => if_pos ⟨o, h, q⟩⟩⟩, fun h w => what_is_recorded_stays σ w P o h, asked_again_the_same σ o P⟩
  · rw [cross, if_neg (show ¬ Stopped σ P.book (.record o) from fun h => h)]
    show (if P.shows o then { P with book := insert o P.book } else P).book = _
    split_ifs <;> rfl
  · rw [show cross σ (.hold (.inl 0)) P = held (.hold (.inl 0) : Line n m) P from if_pos ⟨o, h, .inl rfl⟩]
    refine Page.ext (funext fun a => ?_) rfl
    refine Fin.cases (held_zero _ P) (fun b => ?_) a
    rw [held_succ, if_neg (Fin.succ_ne_zero b)]

/-- **What can't be undone.** A run can be undone exactly when it has recorded nothing new. And of runs that each record something new there are at most `2 n`, one after another -/
theorem theorem8 : (∀ (w : List (Line n m)) (P : Page n), (∃ w', run σ w' (run σ w P) = P) ↔ (run σ w P).book = P.book) ∧
    ∀ (c : ℕ → Page n) (k : ℕ), (∀ i < k, ∃ w, c (i + 1) = run σ w (c i) ∧ (c (i + 1)).book ≠ (c i).book) → k ≤ 2 * n :=
  ⟨undone_exactly_when_nothing_new_is_recorded σ, the_arrow_runs_out σ⟩

/-! ## 4. The chain -/

/-- **Each record halves what is open.** (a) One record more, and half as many readings are left. (b) With `k` records, `n` rings have `4 ^ n / 2 ^ k` readings left.
(c) All that are left, added up as plus and minus one: at a recorded output they come to how many they are, and at any other to nothing -/
theorem theorem9 (K : Finset (Output n)) :
    (∀ o ∉ K, (leftOpen K).card = 2 * (leftOpen (insert o K)).card) ∧ (leftOpen K).card * 2 ^ K.card = 4 ^ n ∧
    ∀ o, ∑ r ∈ leftOpen K, sgn (r o) = if o ∈ K then ((leftOpen K).card : ℤ) else 0 :=
  ⟨each_record_halves K, how_many_are_left K, together_they_show_the_record K⟩

/-- **A full book tells no more.** Two pages whose every record is true, and which have every output recorded, read alike, and go on so whatever lines are crossed -/
theorem theorem10 (P P' : Page n) (t : P.True) (t' : P'.True) (f : P.book = Finset.univ) (f' : P'.book = Finset.univ) (w : List (Line n m)) :
    (run σ w P).book = (run σ w P').book ∧ (run σ w P).reads = (run σ w P').reads := a_full_book_tells_no_more σ P P' t t' f f' w

/-- **The fifth says which.** For the two histories of the example -/
theorem theorem11 :
    (run exchange theFour start).book = (run exchange (changed ++ theFour) start).book ∧ (run exchange theFour start).book.card = 4 ∧
    (run exchange (theFour ++ theThird) start).book = {(0, false), (0, true), (1, false), (1, true), (2, false)} ∧
    (run exchange (changed ++ theFour ++ theThird) start).book = {(0, false), (0, true), (1, false), (1, true), (2, true)} := by decide +kernel

end MainPaper

#print axioms MainPaper.a_memory
#print axioms MainPaper.found_by_turning
#print axioms MainPaper.theorem1
#print axioms MainPaper.theorem2
#print axioms MainPaper.theorem3
#print axioms MainPaper.theorem4
#print axioms MainPaper.theorem5
#print axioms MainPaper.theorem6
#print axioms MainPaper.theorem7
#print axioms MainPaper.theorem8
#print axioms MainPaper.theorem9
#print axioms MainPaper.theorem10
#print axioms MainPaper.theorem11
