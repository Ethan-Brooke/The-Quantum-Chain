/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheMark
import MinimalClauses2
import Mathlib.Logic.Equiv.Set

/-!
**Two families as one form.** The chain says when two families are one form by drawing it: lay out what each leaves, the second turned over, with a side of its own beside every output. They are one form when that row is its own reverse once the sides have changed names.
Here it is said with nothing but the two laws, and it comes to this: every question that may be asked is paid the same by both.
-/

set_option autoImplicit false

namespace Mark

open Form

/-- **a drawing with sides left open:** anything may be put at a side -/
inductive Open where
  | side (k : ℕ)
  | blank
  | mark (f : Open)
  | beside (f g : Open)

/-- the drawing with forms put at its sides -/
def Open.filled (r : ℕ → Form) : Open → Form
  | .side k => r k
  | .blank => .blank
  | .mark f => .mark (f.filled r)
  | .beside f g => .beside (f.filled r) (g.filled r)

/-- the sides given other names -/
def Open.named (q : ℕ → ℕ) : Open → Open
  | .side k => .side (q k)
  | .blank => .blank
  | .mark f => .mark (f.named q)
  | .beside f g => .beside (f.named q) (g.named q)

/-- a closed form, as one with no sides -/
def closed : Form → Open
  | .blank => .blank
  | .mark f => .mark (closed f)
  | .beside f g => .beside (closed f) (closed g)

/-- **one form:** whatever is put at the sides, the two laws carry the one to the other -/
def Alike (f g : Open) : Prop := ∀ r : ℕ → Form, Same (f.filled r) (g.filled r)

/-- a row of forms, each held to a side of its own, from the `k`-th side on. It is marked where some form is marked together with its side -/
def rowFrom : ℕ → List Form → Open
  | _, [] => .blank
  | k, f :: l => .beside (.mark (.beside (.mark (.side k)) (.mark (closed f)))) (rowFrom (k + 1) l)

/-- **it is its own reverse:** the row, and the row with everything in it crossed, are one form once the sides have changed names -/
def OwnReverse (l : List Form) : Prop := ∃ q : Equiv.Perm ℕ, Alike ((rowFrom 0 l).named q) (rowFrom 0 (l.map .mark))

theorem closed_filled (r : ℕ → Form) : ∀ f : Form, (closed f).filled r = f
  | .blank => rfl
  | .mark f => congrArg Form.mark (closed_filled r f)
  | .beside f g => congrArg₂ Form.beside (closed_filled r f) (closed_filled r g)

theorem closed_named (q : ℕ → ℕ) : ∀ f : Form, (closed f).named q = closed f
  | .blank => rfl
  | .mark f => congrArg Open.mark (closed_named q f)
  | .beside f g => congrArg₂ Open.beside (closed_named q f) (closed_named q g)

/-- what a row reads: some form is marked, and so is what stands at its side -/
theorem row_reads (q : ℕ → ℕ) (r : ℕ → Form) (l : List Form) : ∀ k, value (((rowFrom k l).named q).filled r) = true ↔ ∃ i, ∃ h : i < l.length, value (r (q (k + i))) = true ∧ value l[i] = true := by
  induction l with
  | nil => intro k; simp [rowFrom, Open.named, Open.filled, value]
  | cons f l ih =>
    intro k
    have : value (((rowFrom k (f :: l)).named q).filled r) = ((value (r (q k)) && value f) || value (((rowFrom (k + 1) l).named q).filled r)) := by
      simp only [rowFrom, Open.named, Open.filled, value, closed_named, closed_filled]; cases value (r (q k)) <;> cases value f <;> rfl
    rw [this, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (h | ⟨i, h, e⟩)
      · exact ⟨0, by simp, by simpa using h⟩
      · exact ⟨i + 1, by simpa using h, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using e⟩
    · rintro ⟨i, h, e⟩
      cases i with
      | zero => exact Or.inl (by simpa using e)
      | succ i => exact Or.inr ⟨i, by simpa using h, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using e⟩

theorem named_id : ∀ f : Open, f.named id = f
  | .side _ => rfl
  | .blank => rfl
  | .mark f => congrArg Open.mark (named_id f)
  | .beside f g => congrArg₂ Open.beside (named_id f) (named_id g)

/-- the places in a row where the form is marked, and where it is not -/
def markedAt (l : List Form) (b : Bool) : Finset ℕ := (Finset.range l.length).filter fun i => (l[i]?.map value) = some b

theorem mem_markedAt (l : List Form) (b : Bool) (i : ℕ) : i ∈ markedAt l b ↔ ∃ h : i < l.length, value l[i] = b := by
  rw [markedAt, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h, e⟩ => ⟨h, by simpa [List.getElem?_eq_getElem h] using e⟩, fun ⟨h, e⟩ => ⟨h, by simpa [List.getElem?_eq_getElem h] using e⟩⟩

theorem card_markedAt (l : List Form) (b : Bool) : (markedAt l b).card = l.countP fun f => value f == b := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l f ih =>
    have e : markedAt (l ++ [f]) b = if value f = b then insert l.length (markedAt l b) else markedAt l b := by
      ext i
      rw [mem_markedAt]
      split_ifs with hf
      · rw [Finset.mem_insert, mem_markedAt]
        constructor
        · rintro ⟨h, e⟩
          rcases Nat.lt_or_ge i l.length with hi | hi
          · exact Or.inr ⟨hi, by rwa [List.getElem_append_left hi] at e⟩
          · left; simp at h; omega
        · rintro (rfl | ⟨h, e⟩)
          · exact ⟨by simp, by simpa using hf⟩
          · exact ⟨by simp; omega, by rwa [List.getElem_append_left h]⟩
      · rw [mem_markedAt]
        constructor
        · rintro ⟨h, e⟩
          rcases Nat.lt_or_ge i l.length with hi | hi
          · exact ⟨hi, by rwa [List.getElem_append_left hi] at e⟩
          · exfalso; have : i = l.length := by simp at h; omega
            subst this; exact hf (by simpa using e)
        · rintro ⟨h, e⟩; exact ⟨by simp; omega, by rwa [List.getElem_append_left h]⟩
    rw [e, List.countP_append]
    split_ifs with hf
    · rw [Finset.card_insert_of_notMem (by rw [mem_markedAt]; rintro ⟨h, -⟩; omega), ih]; simp [hf]
    · rw [ih]; simp [hf]

/-- two sets of places, apart and of one size, can change names with one another -/
theorem names_change (M U : Finset ℕ) (d : Disjoint M U) (c : M.card = U.card) : ∃ q : Equiv.Perm ℕ, ∀ j, j ∈ U ↔ ∃ i ∈ M, q i = j := by
  let e := Finset.equivOfCardEq c
  let f : ℕ → ℕ := fun x => if h : x ∈ M then e ⟨x, h⟩ else if h : x ∈ U then e.symm ⟨x, h⟩ else x
  have inv : Function.Involutive f := fun x => by
    by_cases h : x ∈ M
    · have hx : f x = e ⟨x, h⟩ := dif_pos h
      have hU : (e ⟨x, h⟩ : ℕ) ∈ U := (e ⟨x, h⟩).2
      have nM : (e ⟨x, h⟩ : ℕ) ∉ M := fun hm => Finset.disjoint_left.mp d hm hU
      rw [hx]; show (if h : _ then _ else _) = _; rw [dif_neg nM, dif_pos hU]; simp
    · by_cases h' : x ∈ U
      · have hx : f x = e.symm ⟨x, h'⟩ := by show (if h : _ then _ else _) = _; rw [dif_neg h, dif_pos h']
        have hM : (e.symm ⟨x, h'⟩ : ℕ) ∈ M := (e.symm ⟨x, h'⟩).2
        rw [hx]; show (if h : _ then _ else _) = _; rw [dif_pos hM]; simp
      · have hx : f x = x := by show (if h : _ then _ else _) = _; rw [dif_neg h, dif_neg h']
        rw [hx, hx]
  refine ⟨inv.toPerm f, fun j => ⟨fun hj => ⟨e.symm ⟨j, hj⟩, (e.symm ⟨j, hj⟩).2, ?_⟩, ?_⟩⟩
  · show (if h : _ then _ else _) = _; rw [dif_pos (e.symm ⟨j, hj⟩).2]; simp
  · rintro ⟨i, hi, rfl⟩; show (if h : _ then _ else _) ∈ U; rw [dif_pos hi]; exact (e ⟨i, hi⟩).2

/-- **a row is its own reverse exactly when as many of its forms are marked as are not** -/
theorem own_reverse_iff (l : List Form) : OwnReverse l ↔ (l.countP fun f => value f == true) = l.countP fun f => value f == false := by
  rw [← card_markedAt, ← card_markedAt]
  have reads : ∀ (q : Equiv.Perm ℕ), Alike ((rowFrom 0 l).named q) (rowFrom 0 (l.map .mark)) ↔ ∀ v : ℕ → Bool, (∃ i ∈ markedAt l true, v (q i) = true) ↔ ∃ i ∈ markedAt l false, v i = true := fun q => by
    have one : ∀ r : ℕ → Form, Same (((rowFrom 0 l).named q).filled r) ((rowFrom 0 (l.map .mark)).filled r) ↔ ((∃ i ∈ markedAt l true, value (r (q i)) = true) ↔ ∃ i ∈ markedAt l false, value (r i) = true) := fun r => by
      rw [the_two_laws, Bool.eq_iff_iff, row_reads, ← named_id (rowFrom 0 (l.map .mark)), row_reads]
      refine iff_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · rintro ⟨i, h, a, b⟩; exact ⟨i, (mem_markedAt l true i).2 ⟨h, b⟩, by simpa using a⟩
      · rintro ⟨i, h, a⟩; obtain ⟨h, b⟩ := (mem_markedAt l true i).1 h; exact ⟨i, h, by simpa using a, b⟩
      · rintro ⟨i, h, a, b⟩; exact ⟨i, (mem_markedAt l false i).2 ⟨by simpa using h, by simpa [value] using b⟩, by simpa using a⟩
      · rintro ⟨i, h, a⟩; obtain ⟨h, b⟩ := (mem_markedAt l false i).1 h; exact ⟨i, by simpa using h, by simpa using a, by simpa [value] using b⟩
    constructor
    · intro h v
      have := (one fun k => simple (v k)).1 (h _)
      have sv : ∀ b, value (simple b) = b := by decide
      simpa only [sv] using this
    · exact fun h r => (one r).2 (h fun k => value (r k))
  constructor
  · rintro ⟨q, h⟩
    have key := (reads q).1 h
    have : (markedAt l true).map q.toEmbedding = markedAt l false := by
      ext j
      have := key fun x => decide (x = j)
      simp only [decide_eq_true_eq] at this
      rw [Finset.mem_map]
      exact ⟨fun ⟨i, hi, e⟩ => by obtain ⟨i', h1, h2⟩ := this.1 ⟨i, hi, e⟩; rwa [← h2], fun hj => by obtain ⟨i, h1, h2⟩ := this.2 ⟨j, hj, rfl⟩; exact ⟨i, h1, h2⟩⟩
    rw [← this, Finset.card_map]
  · intro c
    have d : Disjoint (markedAt l true) (markedAt l false) := Finset.disjoint_left.mpr fun i h h' => by
      obtain ⟨_, a⟩ := (mem_markedAt _ _ _).1 h; obtain ⟨_, b⟩ := (mem_markedAt _ _ _).1 h'; rw [a] at b; exact absurd b (by decide)
    obtain ⟨q, hq⟩ := names_change _ _ d c
    refine ⟨q, (reads q).2 fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi, e⟩; exact ⟨q i, (hq _).2 ⟨i, hi, rfl⟩, e⟩
    · rintro ⟨j, hj, e⟩; obtain ⟨i, hi, rfl⟩ := (hq j).1 hj; exact ⟨i, hi, e⟩

end Mark

namespace Minimal.Stages

open Matrix hiding vec
open Complex Mark
open Simple (Bits turn Step step steps val size_nonneg size_zero)

variable [Movers] {n : ℕ}

/-- the marks of a family of readings, laid out: each output of each member, a mark or nothing -/
def laidOut (F : Fam n) : List Form := F.flatMap fun x => (outputs n).map fun o => simple (side o.2 (x o.1))
/-- the one family, and the other turned over, laid out together -/
def withTheOtherTurnedOver (F F' : Fam n) : List Form := laidOut F ++ (laidOut F').map .mark

/-- what a family leaves drawn when it is prepared by the runs `A`, asked by the runs `S` beside `L` times nothing, and tested by itself -/
def leftDrawn (A S : Merged n) (L : ℕ) (F : Fam n) : Fam n := (after A F).flatMap fun e => (List.replicate L [] ++ S).flatMap fun u => (after A F).map fun x => run (test e) (run u x)

/-- **two families are one form,** for every question that may be asked: what they leave drawn, the one with the other turned over, is its own reverse in the calculus -/
def OneForm (F F' : Fam n) : Prop := ∀ (A S : Merged n) (L : ℕ), 1 ≤ L ∧ S.length ≤ L → OwnReverse (withTheOtherTurnedOver (leftDrawn A S L F) (leftDrawn A S L F'))

/-- how many outputs of a family stand marked, less how many do not -/
def net (F : Fam n) : ℤ := (F.map fun x => 2 * ((marked x).card : ℤ) - 2 * n).sum

omit [Movers] in
theorem counted_one (x : Reading n) (b : Bool) : (((outputs n).map fun o => simple (side o.2 (x o.1))).countP fun f => value f == b) = ∑ a, (((x a).1 == b).toNat + ((x a).2 == b).toNat) := by
  rw [outputs, List.map_flatMap, List.countP_flatMap, Fin.sum_univ_def]
  congr 1; refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp, List.map_cons, List.map_nil, side, if_true]
  have key : ∀ p : Place, ([simple (if (false : Bool) = true then p.2 else p.1), simple p.2].countP fun f => value f == b) = ((p.1 == b).toNat + (p.2 == b).toNat) := by revert b; decide
  exact key (x a)

theorem counted_marks (F : Fam n) : (((laidOut F).countP fun f => value f == true : ℕ) : ℤ) - ((laidOut F).countP fun f => value f == false : ℕ) = net F := by
  have one : ∀ x : Reading n, ((((outputs n).map fun o => simple (side o.2 (x o.1))).countP fun f => value f == true : ℕ) : ℤ) - (((outputs n).map fun o => simple (side o.2 (x o.1))).countP fun f => value f == false : ℕ) = 2 * ((marked x).card : ℤ) - 2 * n := fun x => by
    rw [counted_one, counted_one, marked, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, show (2 * n : ℤ) = ∑ _a : Fin n, 2 by simp [mul_comm], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool]; simp only [side]
    rcases x a with ⟨p, q⟩; cases p <;> cases q <;> rfl
  induction F with
  | nil => rfl
  | cons x F ih =>
    rw [show laidOut (x :: F) = ((outputs n).map fun o => simple (side o.2 (x o.1))) ++ laidOut F from rfl, List.countP_append, List.countP_append, show net (x :: F) = (2 * ((marked x).card : ℤ) - 2 * n) + net F by simp [net], ← ih, ← one]
    push_cast; ring

theorem reversed_iff (F F' : Fam n) : OwnReverse (withTheOtherTurnedOver F F') ↔ net F = net F' := by
  have neg : ∀ (l : List Form) (b : Bool), ((l.map .mark).countP fun f => value f == b) = l.countP fun f => value f == !b := fun l b => by
    rw [List.countP_map]; congr 1; funext f; simp only [Function.comp, value]; cases value f <;> cases b <;> rfl
  rw [own_reverse_iff, withTheOtherTurnedOver, List.countP_append, List.countP_append, neg, neg, ← counted_marks, ← counted_marks]
  simp only [Bool.not_true, Bool.not_false]; omega

/-- what is left drawn is paid by twice the score -/
theorem net_left (A S : Merged n) (L : ℕ) (F : Fam n) : net (leftDrawn A S L F) = 2 * scores (after A F) (List.replicate L [] ++ S) (after A F) := by
  have app : ∀ F F' : Fam n, net (F ++ F') = net F + net F' := fun F F' => by simp [net]
  have one : ∀ (e : Reading n) (u : Run n) (Q : Fam n), net (Q.map fun x => run (test e) (run u x)) = 2 * (Q.map fun x => score e u x).sum := fun e u Q => by
    induction Q with
    | nil => rfl
    | cons x Q ih =>
      rw [List.map_cons, show ∀ (y : Reading n) (l : Fam n), net (y :: l) = (2 * ((marked y).card : ℤ) - 2 * n) + net l from fun y l => by simp [net], ih, marked_after_test, alikeAt_card, List.map_cons, List.sum_cons, score]; ring
  have two : ∀ (e : Reading n) (W : Merged n) (Q : Fam n), net (W.flatMap fun u => Q.map fun x => run (test e) (run u x)) = 2 * (W.map fun u => (Q.map fun x => score e u x).sum).sum := fun e W Q => by
    induction W with
    | nil => rfl
    | cons u W ih => rw [List.flatMap_cons, app, one, ih, List.map_cons, List.sum_cons]; ring
  have three : ∀ (E : Fam n) (W : Merged n) (Q : Fam n), net (E.flatMap fun e => W.flatMap fun u => Q.map fun x => run (test e) (run u x)) = 2 * scores E W Q := fun E W Q => by
    induction E with
    | nil => rfl
    | cons e E ih => rw [List.flatMap_cons, app, two, ih]; simp only [scores, List.map_cons, List.sum_cons]; ring
  exact three _ _ _

/-- **two families are one form exactly when every question that may be asked is paid the same by both** -/
theorem one_form_iff (F F' : Fam n) : OneForm F F' ↔ ∀ (A S : Merged n) (L : ℕ), 1 ≤ L ∧ S.length ≤ L → scores (after A F) (List.replicate L [] ++ S) (after A F) = scores (after A F') (List.replicate L [] ++ S) (after A F') := by
  refine forall_congr' fun A => forall_congr' fun S => forall_congr' fun L => imp_congr_right fun _ => ?_
  rw [reversed_iff, net_left, net_left]; omega

/-- **and so exactly when one turn takes the one number to the other** -/
theorem one_form_is_one_turn (F F' : Fam n) : OneForm F F' ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ num F' = u • num F := by
  rw [one_form_iff]
  constructor
  · intro h
    rw [← one_turn_unseen]
    intro S
    have a : ∀ F : Fam n, after [[]] F = F := fun F => by rw [after, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact List.map_id F
    have split : ∀ F : Fam n, (scores F (List.replicate (S.length + 1) [] ++ S) F : ℝ) = (S.length + 1 : ℕ) * (scores F [[]] F : ℝ) + scores F S F := fun F => by
      rw [scores_eq, scores_eq, scores_eq, mat_append, mat_nothings, mat_single, mat1_nil, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, add_re, smul_eq_mul, ← ofReal_natCast, re_ofReal_mul]; ring
    have h0 := h [[]] [] 1 ⟨le_refl 1, by simp⟩
    have h1 := h [[]] S (S.length + 1) ⟨by omega, by omega⟩
    rw [a, a] at h0 h1
    have h0' : (scores F [[]] F : ℝ) = scores F' [[]] F' := by exact_mod_cast h0
    have h1' : (scores F (List.replicate (S.length + 1) [] ++ S) F : ℝ) = scores F' (List.replicate (S.length + 1) [] ++ S) F' := by exact_mod_cast h1
    rw [split, split, h0'] at h1'
    exact_mod_cast (by linarith : (scores F S F : ℝ) = scores F' S F')
  · rintro ⟨u, hu, e⟩ A S L _
    refine (one_turn_unseen _ _).2 ⟨u, hu, ?_⟩ _
    rw [num_after, num_after, e, mulVec_smul]

end Minimal.Stages
#print axioms Mark.own_reverse_iff
#print axioms Minimal.Stages.one_form_is_one_turn
