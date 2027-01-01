/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalPage
import TheMark
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The page drawn in marks

The page and its operations are drawn here in the calculus of indications of G. Spencer-Brown, *Laws of Form* (1969): as marks, each of which stands over some others and is redrawn when they change. A record stops only the side of a ring that it shows. The other side stays free.

There is no clock. Marks are redrawn in any order, one at a time or many, and none is left out for ever.

*What is shown.* Every line of the page is crossed in marks, and the page comes to where the model says, whatever the order (`crossing`, `any_run`). The ways that the marks can stand still are exactly the pages of the model (`at_rest_exactly`). No two pages are drawn alike (`told_by_its_marks`).

*How the free side is done.* Each ring that is read has two hands. The first hand looks at a ring and keeps what it sees. The second, the *free hand*, looks at its own ring and keeps the opposite of what it saw. It is worked by the ring's own line, together with the first. It may write to one side only: the side that is free, when just one of the ring's outputs is recorded. `pick` finds which side that is, from the book and the reference, and `bar` holds the hand back at the other.

*Words.* A *ring* is the elementary unit: two bits, each of which takes over the value of the other, one of them turned over on the way. It has four states and runs through them in turn. A *page* is some rings, one of them the reference, together with a *book* of the records that have been made. A *line* is one operation on a page: a step of one ring, an exchange of rings (a *mover*), or a record. The *bill* counts the records.
-/

set_option autoImplicit false

open Filter

namespace Minimal.Marks

open Simple (Bits turn step)

variable {n m : ℕ}

/-! ## 1. Marks redrawn in any order -/

section anyOrder
variable {M : Type} {f : (M → Bool) → M → Bool} {y : ℕ → M → Bool}

/-- **a course of redrawing.** `f` says what each mark would be if it were redrawn now. At each moment each mark is redrawn, or left as it is, and none is left out for ever -/
structure Goes (f : (M → Bool) → M → Bool) (y : ℕ → M → Bool) : Prop where
  each : ∀ t μ, y (t + 1) μ = y t μ ∨ y (t + 1) μ = f (y t) μ
  none_left_out : ∀ μ, ∃ᶠ t in atTop, y (t + 1) μ = f (y t) μ

/-- to redraw all of them together is one such course -/
theorem all_together (f : (M → Bool) → M → Bool) (z : M → Bool) : Goes f fun t => f^[t] z :=
  ⟨fun t μ => .inr (by rw [Function.iterate_succ_apply']), fun μ => Frequently.of_forall fun t => by rw [Function.iterate_succ_apply']⟩

/-- **what stays.** Say of each mark what it may be. If all may be what they are, and whenever all are as they may be each would be redrawn as it may be, then so it is for ever -/
theorem Goes.stays (h : Goes f y) (A : M → Bool → Prop) (h0 : ∀ μ, A μ (y 0 μ)) (c : ∀ t, (∀ μ, A μ (y t μ)) → ∀ μ, A μ (f (y t) μ)) : ∀ t μ, A μ (y t μ) := by
  intro t; induction t with
  | zero => exact h0
  | succ t ih => intro μ; rcases h.each t μ with e | e <;> rw [e]; exacts [ih μ, c t ih μ]

/-- **what comes.** If from some moment on a mark would always be redrawn as `v`, then from some moment on it is `v` -/
theorem Goes.comes (h : Goes f y) (μ : M) (v : Bool) (c : ∀ᶠ t in atTop, f (y t) μ = v) : ∀ᶠ t in atTop, y t μ = v := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 c
  obtain ⟨t, ht, e⟩ := frequently_atTop.1 (h.none_left_out μ) T
  refine eventually_atTop.2 ⟨t + 1, fun s hs => ?_⟩
  induction s, hs using Nat.le_induction with
  | base => rw [e, hT t ht]
  | succ s hs ih => rcases h.each s μ with e | e <;> rw [e]; exacts [ih, hT s (by omega)]

/-- **from `z` it comes to `z'`, whatever the course** -/
def Settles (f : (M → Bool) → M → Bool) (z z' : M → Bool) : Prop := ∀ y, Goes f y → y 0 = z → ∀ᶠ t in atTop, y t = z'

/-- it comes to one place only -/
theorem Settles.one {z z' z'' : M → Bool} (h : Settles f z z') (h' : Settles f z z'') : z' = z'' := by
  obtain ⟨t, a, b⟩ := ((h _ (all_together f z) rfl).and (h' _ (all_together f z) rfl)).exists
  exact a.symm.trans b
end anyOrder

/-! ## 2. The marks of the page, and what stands under each -/

/-- **the marks.** `b` says which output, and `s` which of the two marks that hold one another there -/
inductive Mk (n m : ℕ) where
  /-- a ring's four -/
  | ring (a : Fin (n + 1)) (b s : Bool)
  /-- a hand's thirteen. At each ring there is a hand for the ring's own line, and one for each mover -/
  | look (a : Fin (n + 1)) (k : Option (Fin m)) (b s : Bool)
  | keep (a : Fin (n + 1)) (k : Option (Fin m)) (b s : Bool)
  | gate (a : Fin (n + 1)) (k : Option (Fin m))
  | write (a : Fin (n + 1)) (k : Option (Fin m)) (b s : Bool)
  /-- **the new hand's twenty-two,** one hand for each ring that is read. It works by the gate of the ring's own line -/
  | half (a : Fin n) (b s : Bool)
  | mind (a : Fin n) (b s : Bool)
  | put (a : Fin n) (b s : Bool)
  | pick (a : Fin n) (c i j : Bool)
  | bar (a : Fin n) (b : Bool)
  /-- an output's eight. Four tell it against the reference, one for each place where that can stand. `book` and `book'` hold one another: `book` is the record -/
  | tell (o : Output n) (i j : Bool)
  | gateOf (o : Output n)
  | enter (o : Output n)
  | book' (o : Output n)
  | book (o : Output n)
  deriving DecidableEq

open Mk

variable (σ : Fin m → Equiv.Perm (Fin (n + 1)))

/-- the line that works a hand -/
def lineAt (a : Fin (n + 1)) : Option (Fin m) → Simple.Step (n + 1) m
  | none => .inl a
  | some j => .inr j

/-- the mark that a hand looks at. A mover's hand looks at the ring that the mover brings. A ring's own looks at the ring itself, with its wires crossed once. That is the twist -/
def seen (a : Fin (n + 1)) : Option (Fin m) → Bool → Bool → Mk n m
  | none, b, s => ring a (!b) (xor s (!b))
  | some j, b, s => ring (σ j a) b s

/-- the mark that stands for an output, told against a reference at `(i, j)` -/
def wire (i j b : Bool) : Bool × Bool := match i, j with
  | false, false => (b, false)
  | true, false => (!b, b)
  | true, true => (b, true)
  | false, true => (!b, !b)

def hands (m : ℕ) : List (Option (Fin m)) := none :: (List.finRange m).map some
def outputs (n : ℕ) : List (Output n) := (List.finRange n).flatMap fun a => [(a, false), (a, true)]
/-- the records that stop a line -/
def stops (ℓ : Simple.Step (n + 1) m) : List (Output n) := (outputs n).filter fun o => decide (Moves σ ℓ 0 ∨ Moves σ ℓ o.1.succ)
/-- the new hand at a ring, if it is one that is read -/
def newAt (a : Fin (n + 1)) : List (Fin n) := (List.finRange n).filter fun c => decide (c.succ = a)
/-- **which picks bear on a side:** output `c` is the one recorded, the reference stands at `(i, j)`, and there the other output is told by side `b` -/
def picks (b : Bool) : List (Bool × Bool × Bool) :=
  ([false, true].flatMap fun c => [false, true].flatMap fun i => [false, true].map fun j => (c, i, j)).filter fun q => (wire q.2.1 q.2.2 (!q.1)).1 == b

/-- what is done at the lines: `shut` and `pass` at those of rings and movers, `note` at those of records -/
structure Lines (n m : ℕ) where
  shut : Simple.Step (n + 1) m → Bool
  pass : Simple.Step (n + 1) m → Bool
  note : Output n → Bool

/-- **what stands under each mark, and the mark over it.** This is the whole drawing -/
def redrawn (L : Lines n m) (z : Mk n m → Bool) : Mk n m → Bool
  | ring a b s => Mark.cross (z (ring a b (!s)) :: (((hands m).map fun k => z (write a k b s)) ++ (newAt a).map fun c => z (put c b s)))
  | look a k b s => Mark.cross [L.shut (lineAt a k), z (seen σ a k b s)]
  | keep a k b s => Mark.cross [z (keep a k b (!s)), z (look a k b s)]
  | gate a k => Mark.cross [L.pass (lineAt a k)]
  | write a k b s => Mark.cross (z (gate a k) :: z (keep a k b s) :: (stops σ (lineAt a k)).map fun o => z (book o))
  | half a b s => Mark.cross [L.shut (.inl a.succ), z (ring a.succ b (!s))]
  | mind a b s => Mark.cross [z (mind a b (!s)), z (half a b s)]
  | put a b s => Mark.cross [z (gate a.succ none), z (mind a b s), z (bar a b)]
  | pick a c i j => Mark.cross [z (book' (a, c)), z (book (a, !c)), z (ring 0 false i), z (ring 0 true j)]
  | bar a b => Mark.cross ((picks b).map fun q => z (pick a q.1 q.2.1 q.2.2))
  | tell o i j => Mark.cross [z (ring 0 false i), z (ring 0 true j), z (ring o.1.succ (wire i j o.2).1 (wire i j o.2).2)]
  | gateOf o => Mark.cross [L.note o]
  | enter o => Mark.cross [z (gateOf o), z (tell o false false), z (tell o true false), z (tell o true true), z (tell o false true)]
  | book' o => Mark.cross [z (book o), z (enter o)]
  | book o => Mark.cross [z (book' o)]

theorem mem_hands (k : Option (Fin m)) : k ∈ hands m := by cases k <;> simp [hands]
theorem mem_outputs (o : Output n) : o ∈ outputs n := by
  obtain ⟨a, b⟩ := o; rw [outputs, List.mem_flatMap]; exact ⟨a, List.mem_finRange a, by cases b <;> simp⟩
theorem mem_stops (ℓ : Simple.Step (n + 1) m) (o : Output n) : o ∈ stops σ ℓ ↔ (Moves σ ℓ 0 ∨ Moves σ ℓ o.1.succ) := by simp [stops, mem_outputs]
theorem mem_newAt (a : Fin (n + 1)) (c : Fin n) : c ∈ newAt a ↔ c.succ = a := by simp [newAt]

/-- something is written to side `b` of a ring, at its mark `s` -/
def written (z : Mk n m → Bool) (a : Fin (n + 1)) (b s : Bool) : Bool := (((hands m).map fun k => z (write a k b s)) ++ (newAt a).map fun c => z (put c b s)).any _root_.id
theorem ring_is (L : Lines n m) (z : Mk n m → Bool) (a : Fin (n + 1)) (b s : Bool) : redrawn σ L z (ring a b s) = Mark.cross [z (ring a b (!s)), written z a b s] := by
  show Mark.cross (_ :: _) = _; simp [Mark.cross, written]
theorem written_iff (z : Mk n m → Bool) (a : Fin (n + 1)) (b s : Bool) : written z a b s = true ↔ (∃ k, z (write a k b s) = true) ∨ ∃ c : Fin n, c.succ = a ∧ z (put c b s) = true := by
  rw [written, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, e⟩
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv; exact .inl ⟨k, e⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv; exact .inr ⟨c, (mem_newAt a c).1 hc, e⟩
  · rintro (⟨k, e⟩ | ⟨c, hc, e⟩)
    · exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨k, mem_hands k, rfl⟩), e⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨c, (mem_newAt a c).2 hc, rfl⟩), e⟩

/-! ## 3. The page at rest -/

/-- what a hand finds -/
def found (x : Bits (n + 1)) (a : Fin (n + 1)) : Option (Fin m) → Place
  | none => turn (x a)
  | some j => x (σ j a)

/-- output `k` is recorded and the other isn't, and the reference stands at `(i, j)` -/
def picked (c : Bool × Bool) (r : Place) (k i j : Bool) : Bool := side k c && !side (!k) c && (r == (i, j))
/-- **side `b` of the ring is free:** just one output is recorded, and side `b` tells the other -/
def free (c : Bool × Bool) (r : Place) (b : Bool) : Bool := (picks b).any fun q => picked c r q.1 q.2.1 q.2.2

/-- **the page at rest** that has these rings and this book -/
def rest (P : Page n) : Mk n m → Bool
  | ring a b s => xor (side b (P.ring a)) s
  | look a k b s => !xor (side b (found σ P.ring a k)) s
  | keep a k b s => xor (side b (found σ P.ring a k)) s
  | gate _ _ => true
  | write _ _ _ _ => false
  | half a b s => xor (side b (P.ring a.succ)) s
  | mind a b s => xor (!side b (P.ring a.succ)) s
  | put _ _ _ => false
  | pick a c i j => picked (recs P.book a) (P.ring 0) c i j
  | bar a b => !free (recs P.book a) (P.ring 0) b
  | tell o i j => (P.ring 0 == (i, j)) && !side o.2 (told (P.ring 0) (P.ring o.1.succ))
  | gateOf _ => true
  | enter _ => false
  | book' o => !decide (o ∈ P.book)
  | book o => decide (o ∈ P.book)

theorem seen_is (x : Bits (n + 1)) (z : Mk n m → Bool) (h : ∀ a b s, z (ring a b s) = xor (side b (x a)) s) (a : Fin (n + 1)) (k : Option (Fin m)) (b s : Bool) :
    z (seen σ a k b s) = xor (side b (found σ x a k)) s := by
  cases k with
  | some j => exact h _ _ _
  | none =>
    rw [seen, h]; show _ = xor (side b (turn (x a))) s
    generalize x a = p; revert p b s; decide

theorem tell_is : ∀ (r x : Place) (i j b : Bool), Mark.cross [xor (side false r) i, xor (side true r) j, xor (side (wire i j b).1 x) (wire i j b).2] = ((r == (i, j)) && !side b (told r x)) := by decide
theorem enter_is : ∀ (r x : Place) (g b : Bool), Mark.cross [g, (r == (false, false)) && !side b (told r x), (r == (true, false)) && !side b (told r x), (r == (true, true)) && !side b (told r x), (r == (false, true)) && !side b (told r x)] =
    (!g && side b (told r x)) := by decide
theorem held_pair : ∀ l v s : Bool, (l = true → xor v s = false) → Mark.cross [xor v (!s), l] = xor v s := by decide
theorem other_side : ∀ v s : Bool, xor v (!s) = !xor v s := by decide
theorem not_side : ∀ v s : Bool, xor (!v) s = !xor v s := by decide
theorem book_pair : ∀ w v : Bool, (w = true → v = true) → Mark.cross [v, w] = !v := by decide
theorem recs_side (B : Finset (Output n)) (a : Fin n) (k : Bool) : side k (recs B a) = decide ((a, k) ∈ B) := by cases k <;> rfl
theorem pick_is : ∀ (c : Bool × Bool) (r : Place) (k i j : Bool), Mark.cross [!side k c, side (!k) c, xor (side false r) i, xor (side true r) j] = picked c r k i j := by decide
theorem bar_is (c : Bool × Bool) (r : Place) (b : Bool) : Mark.cross ((picks b).map fun q => picked c r q.1 q.2.1 q.2.2) = !free c r b := by
  simp only [Mark.cross, free, List.any_map]; rfl

/-- **the free side is the one that the new rule turns over** -/
theorem free_is : ∀ (c : Bool × Bool) (r x : Place) (b : Bool), c ≠ (false, false) → side b (slid c r x) = xor (side b x) (free c r b) := by decide
theorem none_free : ∀ (r : Place) (b : Bool), free (false, false) r b = false := by decide

/-! ## 4. The parts, one by one -/

section parts
variable {σ} {L : Lines n m} {y : ℕ → Mk n m → Bool} (h : Goes (redrawn σ L) y)
include h

theorem gate_comes (a : Fin (n + 1)) (k : Option (Fin m)) : ∀ᶠ t in atTop, y t (gate a k) = !L.pass (lineAt a k) :=
  h.comes _ _ (.of_forall fun t => by show Mark.cross [_] = _; simp [Mark.cross])
theorem gateOf_comes (o : Output n) : ∀ᶠ t in atTop, y t (gateOf o) = !L.note o :=
  h.comes _ _ (.of_forall fun t => by show Mark.cross [_] = _; simp [Mark.cross])

/-- a hand whose line does not pass writes nothing -/
theorem idle (a : Fin (n + 1)) (k : Option (Fin m)) (p : L.pass (lineAt a k) = false) (g0 : y 0 (gate a k) = true) (w0 : ∀ b s, y 0 (write a k b s) = false) :
    ∀ t, y t (gate a k) = true ∧ ∀ b s, y t (write a k b s) = false := by
  have := h.stays (fun μ v => (μ = gate a k → v = true) ∧ ∀ b s, μ = write a k b s → v = false) (fun μ => ⟨by rintro rfl; exact g0, by rintro b s rfl; exact w0 b s⟩) fun t A μ => by
    refine ⟨by rintro rfl; show Mark.cross [_] = _; simp [Mark.cross, p], ?_⟩
    rintro b s rfl; show Mark.cross (y t (gate a k) :: _) = _; rw [(A (gate a k)).1 rfl]; simp [Mark.cross]
  exact fun t => ⟨(this t _).1 rfl, fun b s => (this t _).2 b s rfl⟩

/-- nor does the new hand -/
theorem idle_put (a : Fin n) (p : L.pass (.inl a.succ) = false) (g0 : y 0 (gate a.succ none) = true) (w0 : ∀ b s, y 0 (put a b s) = false) : ∀ t b s, y t (put a b s) = false := by
  have := h.stays (fun μ v => (μ = gate a.succ none → v = true) ∧ ∀ b s, μ = put a b s → v = false) (fun μ => ⟨by rintro rfl; exact g0, by rintro b s rfl; exact w0 b s⟩) fun t A μ => by
    refine ⟨by rintro rfl; show Mark.cross [L.pass (.inl a.succ)] = _; simp [Mark.cross, p], ?_⟩
    rintro b s rfl; show Mark.cross [y t (gate a.succ none), _, _] = _; rw [(A (gate a.succ none)).1 rfl]; simp [Mark.cross]
  exact fun t b s => (this t _).2 b s rfl

/-- nor does it at a side where it is barred -/
theorem barred (a : Fin n) (b : Bool) (up : ∀ t, y t (bar a b) = true) (w0 : ∀ s, y 0 (put a b s) = false) : ∀ t s, y t (put a b s) = false := by
  have := h.stays (fun μ v => ∀ s, μ = put a b s → v = false) (fun μ => by rintro s rfl; exact w0 s) fun t A μ => by
    rintro s rfl; show Mark.cross [_, _, y t (bar a b)] = _; rw [up]; simp [Mark.cross]
  exact fun t s => this t _ s rfl

/-- **two marks that hold one another, with a mark that is shut over each:** they keep what they have -/
theorem latched (μ ν : Bool → Mk n m) (e : ∀ z s, redrawn σ L z (μ s) = Mark.cross [z (μ (!s)), z (ν s)]) (low : ∀ z s, redrawn σ L z (ν s) = false) (v : Bool)
    (k0 : ∀ s, y 0 (μ s) = xor v s) (l0 : ∀ s, y 0 (ν s) = true → xor v s = false) : ∀ t s, y t (μ s) = xor v s := by
  have := h.stays (fun μ' w => (∀ s, μ' = μ s → w = xor v s) ∧ ∀ s, μ' = ν s → w = true → xor v s = false)
    (fun μ' => ⟨by rintro s rfl; exact k0 s, by rintro s rfl; exact l0 s⟩) fun t A μ' => by
    refine ⟨?_, ?_⟩
    · rintro s rfl; rw [e, (A (μ (!s))).1 (!s) rfl]; exact held_pair _ _ _ ((A (ν s)).2 s rfl)
    · rintro s rfl q; rw [low] at q; exact absurd q (by decide)
  exact fun t s => (this t _).1 s rfl

theorem keeps (a : Fin (n + 1)) (k : Option (Fin m)) (sh : L.shut (lineAt a k) = true) (c : Place) (k0 : ∀ b s, y 0 (keep a k b s) = xor (side b c) s) (l0 : ∀ b s, y 0 (look a k b s) = true → xor (side b c) s = false) :
    ∀ t b s, y t (keep a k b s) = xor (side b c) s := fun t b s =>
  latched h (fun s => keep a k b s) (fun s => look a k b s) (fun _ _ => rfl) (fun z s => by show Mark.cross [_, _] = _; simp [Mark.cross, sh]) _ (k0 b) (l0 b) t s
theorem minds (a : Fin n) (sh : L.shut (.inl a.succ) = true) (b v : Bool) (k0 : ∀ s, y 0 (mind a b s) = xor v s) (l0 : ∀ s, y 0 (half a b s) = true → xor v s = false) :
    ∀ t s, y t (mind a b s) = xor v s :=
  latched h (fun s => mind a b s) (fun s => half a b s) (fun _ _ => rfl) (fun z s => by show Mark.cross [_, _] = _; simp [Mark.cross, sh]) _ k0 l0

theorem look_shut (a : Fin (n + 1)) (k : Option (Fin m)) (sh : L.shut (lineAt a k) = true) (b s : Bool) : ∀ᶠ t in atTop, y t (look a k b s) = false :=
  h.comes _ _ (.of_forall fun t => by show Mark.cross [_, _] = _; simp [Mark.cross, sh])
theorem half_shut (a : Fin n) (sh : L.shut (.inl a.succ) = true) (b s : Bool) : ∀ᶠ t in atTop, y t (half a b s) = false :=
  h.comes _ _ (.of_forall fun t => by show Mark.cross [_, _] = _; simp [Mark.cross, sh])

/-- **two marks that hold one another, with a mark that tells them:** where the one that is told no is told so at last, both come right -/
theorem pair_comes (μ : Bool → Mk n m) (w : Bool → ℕ → Bool) (e : ∀ s t, redrawn σ L (y t) (μ s) = Mark.cross [y t (μ (!s)), w s t]) (v : Bool) (hw : ∀ s, ∀ᶠ t in atTop, w s t = !xor v s) : ∀ s, ∀ᶠ t in atTop, y t (μ s) = xor v s := by
  have low : ∀ᶠ t in atTop, y t (μ v) = false := h.comes _ _ ((hw v).mono fun t q => by rw [e, q]; simp [Mark.cross])
  have high : ∀ᶠ t in atTop, y t (μ (!v)) = true := h.comes _ _ ((low.and (hw (!v))).mono fun t q => by rw [e, Bool.not_not, q.1, q.2]; cases v <;> rfl)
  intro s; by_cases q : s = v
  · subst q; exact low.mono fun t q => by rw [q]; simp
  · have : s = !v := by revert q; cases s <;> cases v <;> decide
    subst this; exact high.mono fun t q => by rw [q]; cases v <;> rfl

/-- a hand that is open follows -/
theorem follows (a : Fin (n + 1)) (k : Option (Fin m)) (sh : L.shut (lineAt a k) = false) (c : Place) (hc : ∀ b s, ∀ᶠ t in atTop, y t (seen σ a k b s) = xor (side b c) s) :
    (∀ b s, ∀ᶠ t in atTop, y t (look a k b s) = !xor (side b c) s) ∧ ∀ b s, ∀ᶠ t in atTop, y t (keep a k b s) = xor (side b c) s := by
  have l : ∀ b s, ∀ᶠ t in atTop, y t (look a k b s) = !xor (side b c) s := fun b s => h.comes _ _ ((hc b s).mono fun t q => by show Mark.cross [_, _] = _; rw [sh, q]; simp [Mark.cross])
  exact ⟨l, fun b => pair_comes h (fun s => keep a k b s) (fun s t => y t (look a k b s)) (fun _ _ => rfl) _ (l b)⟩
/-- and so does the new one, and keeps the opposite -/
theorem follows' (a : Fin n) (sh : L.shut (.inl a.succ) = false) (x : Place) (hc : ∀ b s, ∀ᶠ t in atTop, y t (ring a.succ b s) = xor (side b x) s) :
    (∀ b s, ∀ᶠ t in atTop, y t (half a b s) = xor (side b x) s) ∧ ∀ b s, ∀ᶠ t in atTop, y t (mind a b s) = xor (!side b x) s := by
  have l : ∀ b s, ∀ᶠ t in atTop, y t (half a b s) = xor (side b x) s := fun b s => h.comes _ _ ((hc b (!s)).mono fun t q => by show Mark.cross [_, _] = _; rw [sh, q, other_side]; simp [Mark.cross])
  exact ⟨l, fun b => pair_comes h (fun s => mind a b s) (fun s t => y t (half a b s)) (fun _ _ => rfl) _ fun s => (l b s).mono fun t q => by rw [q, not_side, Bool.not_not]⟩

/-- a side of a ring stays as it is while nothing that is written to it says otherwise -/
theorem side_stays (a : Fin (n + 1)) (b v : Bool) (r0 : ∀ s, y 0 (ring a b s) = xor v s) (w : ∀ t s, written (y t) a b s = true → xor v s = false) : ∀ t s, y t (ring a b s) = xor v s := by
  have := h.stays (fun μ w => ∀ s, μ = ring a b s → w = xor v s) (fun μ => by rintro s rfl; exact r0 s) fun t A μ => by
    rintro s rfl; rw [ring_is, A (ring a b (!s)) (!s) rfl]; exact held_pair _ _ _ (w t s)
  exact fun t s => this t _ s rfl
/-- and comes to what is written to it -/
theorem side_comes (a : Fin (n + 1)) (b v : Bool) (w : ∀ s, ∀ᶠ t in atTop, written (y t) a b s = !xor v s) : ∀ s, ∀ᶠ t in atTop, y t (ring a b s) = xor v s :=
  pair_comes h (fun s => ring a b s) (fun s t => written (y t) a b s) (fun s t => ring_is σ L (y t) a b s) v w

/-- what tells an output against the reference comes right when the two rings have -/
theorem tells (o : Output n) (r x : Place) (hr : ∀ b s, ∀ᶠ t in atTop, y t (ring 0 b s) = xor (side b r) s) (hx : ∀ b s, ∀ᶠ t in atTop, y t (ring o.1.succ b s) = xor (side b x) s) (i j : Bool) :
    ∀ᶠ t in atTop, y t (tell o i j) = ((r == (i, j)) && !side o.2 (told r x)) :=
  h.comes _ _ (((hr false i).and ((hr true j).and (hx (wire i j o.2).1 (wire i j o.2).2))).mono fun t q => by show Mark.cross [_, _, _] = _; rw [q.1, q.2.1, q.2.2, tell_is])

/-- what picks the free side comes right when the reference and the book have -/
theorem picks_come (a : Fin n) (B : Finset (Output n)) (r : Place) (hr : ∀ b s, ∀ᶠ t in atTop, y t (ring 0 b s) = xor (side b r) s)
    (hb : ∀ k, (∀ᶠ t in atTop, y t (book (a, k)) = decide ((a, k) ∈ B)) ∧ ∀ᶠ t in atTop, y t (book' (a, k)) = !decide ((a, k) ∈ B)) :
    (∀ c i j, ∀ᶠ t in atTop, y t (pick a c i j) = picked (recs B a) r c i j) ∧ ∀ b, ∀ᶠ t in atTop, y t (bar a b) = !free (recs B a) r b := by
  have p : ∀ c i j, ∀ᶠ t in atTop, y t (pick a c i j) = picked (recs B a) r c i j := fun c i j =>
    h.comes _ _ (((hb c).2.and ((hb (!c)).1.and ((hr false i).and (hr true j)))).mono fun t q => by
      show Mark.cross [_, _, _, _] = _; rw [q.1, q.2.1, q.2.2.1, q.2.2.2, ← recs_side, ← recs_side, pick_is])
  refine ⟨p, fun b => ?_⟩
  have all := eventually_all.2 fun c => eventually_all.2 fun i => eventually_all.2 fun j => p c i j
  exact h.comes _ _ (all.mono fun t q => by show Mark.cross ((picks b).map _) = _; rw [← bar_is]; simp only [q])
/-- and stays right while they stay -/
theorem bar_stays (a : Fin n) (B : Finset (Output n)) (r : Place) (hr : ∀ t b s, y t (ring 0 b s) = xor (side b r) s)
    (hb : ∀ t k, y t (book (a, k)) = decide ((a, k) ∈ B) ∧ y t (book' (a, k)) = !decide ((a, k) ∈ B))
    (p0 : ∀ c i j, y 0 (pick a c i j) = picked (recs B a) r c i j) (b0 : ∀ b, y 0 (bar a b) = !free (recs B a) r b) : ∀ t b, y t (bar a b) = !free (recs B a) r b := by
  have := h.stays (fun μ w => (∀ c i j, μ = pick a c i j → w = picked (recs B a) r c i j) ∧ ∀ b, μ = bar a b → w = !free (recs B a) r b)
    (fun μ => ⟨by rintro c i j rfl; exact p0 c i j, by rintro b rfl; exact b0 b⟩) fun t A μ => by
    refine ⟨?_, ?_⟩
    · rintro c i j rfl; show Mark.cross [_, _, _, _] = _; rw [(hb t c).2, (hb t (!c)).1, hr, hr, ← recs_side, ← recs_side, pick_is]
    · rintro b rfl; show Mark.cross ((picks b).map _) = _; rw [← bar_is]
      have q : ∀ c i j, y t (pick a c i j) = picked (recs B a) r c i j := fun c i j => (A _).1 c i j rfl
      simp only [q]
  exact fun t b => (this t _).2 b rfl

/-- with its line at rest nothing is entered in the book -/
theorem nothing_entered (o : Output n) (p : L.note o = false) (g0 : y 0 (gateOf o) = true) (e0 : y 0 (enter o) = false) : ∀ t, y t (gateOf o) = true ∧ y t (enter o) = false := by
  have := h.stays (fun μ w => (μ = gateOf o → w = true) ∧ (μ = enter o → w = false)) (fun μ => ⟨by rintro rfl; exact g0, by rintro rfl; exact e0⟩) fun t A μ => by
    refine ⟨by rintro rfl; show Mark.cross [_] = _; simp [Mark.cross, p], ?_⟩
    rintro rfl; show Mark.cross (y t (gateOf o) :: _) = _; rw [(A (gateOf o)).1 rfl]; simp [Mark.cross]
  exact fun t => ⟨(this t _).1 rfl, (this t _).2 rfl⟩

/-- a record is as it was while nothing is entered but what it says already -/
theorem book_stays (o : Output n) (v : Bool) (ent : ∀ t, y t (enter o) = true → v = true) (k0 : y 0 (book o) = v) (k0' : y 0 (book' o) = !v) : ∀ t, y t (book o) = v ∧ y t (book' o) = !v := by
  have := h.stays (fun μ w => (μ = book o → w = v) ∧ (μ = book' o → w = !v)) (fun μ => ⟨by rintro rfl; exact k0, by rintro rfl; exact k0'⟩) fun t A μ => by
    refine ⟨?_, ?_⟩
    · rintro rfl; show Mark.cross [y t (book' o)] = _; rw [(A (book' o)).2 rfl]; simp [Mark.cross]
    · rintro rfl; show Mark.cross [y t (book o), y t (enter o)] = _
      rw [(A (book o)).1 rfl]; exact book_pair _ _ (ent t)
  exact fun t => ⟨(this t _).1 rfl, (this t _).2 rfl⟩

/-- a hand under a record that stands writes nothing -/
theorem held_back (a : Fin (n + 1)) (k : Option (Fin m)) (o : Output n) (ho : o ∈ stops σ (lineAt a k)) (st : ∀ t, y t (book o) = true) (w0 : ∀ b s, y 0 (write a k b s) = false) : ∀ t b s, y t (write a k b s) = false := by
  have := h.stays (fun μ w => ∀ b s, μ = write a k b s → w = false) (fun μ => by rintro b s rfl; exact w0 b s) fun t A μ => by
    rintro b s rfl
    exact Mark.cross_false.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨o, ho, rfl⟩)), st t⟩
  exact fun t b s => this t _ b s rfl

/-- what a hand writes is never against what it keeps -/
theorem writes_true (a : Fin (n + 1)) (k : Option (Fin m)) (c : Place) (kp : ∀ t b s, y t (keep a k b s) = xor (side b c) s) (w0 : ∀ b s, y 0 (write a k b s) = true → xor (side b c) s = false) :
    ∀ t b s, y t (write a k b s) = true → xor (side b c) s = false := by
  have := h.stays (fun μ w => ∀ b s, μ = write a k b s → w = true → xor (side b c) s = false) (fun μ => by rintro b s rfl; exact w0 b s) fun t A μ => by
    rintro b s rfl e
    rw [← kp t b s]; exact Mark.cross_true.1 e _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact fun t b s => this t _ b s rfl
theorem puts_true (a : Fin n) (b v : Bool) (kp : ∀ t s, y t (mind a b s) = xor v s) (w0 : ∀ s, y 0 (put a b s) = true → xor v s = false) : ∀ t s, y t (put a b s) = true → xor v s = false := by
  have := h.stays (fun μ w => ∀ s, μ = put a b s → w = true → xor v s = false) (fun μ => by rintro s rfl; exact w0 s) fun t A μ => by
    rintro s rfl e
    rw [← kp t s]; exact Mark.cross_true.1 e _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact fun t s => this t _ s rfl
end parts

/-- where no hand writes, nothing is written -/
theorem not_written {z : Mk n m → Bool} {a : Fin (n + 1)} {b s : Bool} (hw : ∀ k, z (write a k b s) = false) (hp : ∀ c : Fin n, c.succ = a → z (put c b s) = false) : written z a b s = false := by
  rw [Bool.eq_false_iff]; intro e
  rcases (written_iff z a b s).1 e with ⟨k, q⟩ | ⟨c, hc, q⟩
  · rw [hw] at q; exact Bool.false_ne_true q
  · rw [hp c hc] at q; exact Bool.false_ne_true q
theorem put_is : ∀ v s f : Bool, Mark.cross [false, xor (!v) s, !f] = (f && xor v s) := by decide

/-! ## 5. One stage of a line -/

/-- **the page while some lines are worked:** the hands of those lines, `H`, look at nothing. The old ones keep `c`, and the new ones the opposite of `d`. Their gates stand at `g`. If `w` the old ones write, and where `u` says so the new ones do -/
def mid (Q : Page n) (H : Simple.Step (n + 1) m → Bool) (c : Fin (n + 1) → Option (Fin m) → Place) (d : Bits n) (g w : Bool) (u : Fin n → Bool → Bool) : Mk n m → Bool
  | look a k b s => if H (lineAt a k) then false else rest σ Q (look a k b s)
  | keep a k b s => if H (lineAt a k) then xor (side b (c a k)) s else rest σ Q (keep a k b s)
  | gate a k => if H (lineAt a k) then g else true
  | write a k b s => if H (lineAt a k) then w && !xor (side b (c a k)) s else false
  | half a b s => if H (.inl a.succ) then false else rest σ Q (half a b s)
  | mind a b s => if H (.inl a.succ) then xor (!side b (d a)) s else rest σ Q (mind a b s)
  | put a b s => if H (.inl a.succ) then u a b && xor (side b (d a)) s else false
  | μ => rest σ Q μ

theorem mid_none (Q : Page n) (c : Fin (n + 1) → Option (Fin m) → Place) (d : Bits n) (g w : Bool) (u : Fin n → Bool → Bool) : mid σ Q (fun _ => false) c d g w u = rest σ Q := by funext μ; cases μ <;> rfl

def nowhere : Simple.Step (n + 1) m → Bool := fun _ => false
def noOutput : Output n → Bool := fun _ => false
def noSide : Fin n → Bool → Bool := fun _ _ => false
def only (ℓ : Simple.Step (n + 1) m) : Simple.Step (n + 1) m → Bool := fun k => decide (k = ℓ)

instance : Finite (Mk n m) := by
  let f : Mk n m → Fin 13 × Option (Fin (n + 1)) × Option (Option (Fin m)) × Bool × Bool × Bool := fun
    | ring a b s => (0, some a, none, b, s, false)
    | look a k b s => (1, some a, some k, b, s, false)
    | keep a k b s => (2, some a, some k, b, s, false)
    | gate a k => (3, some a, some k, false, false, false)
    | write a k b s => (4, some a, some k, b, s, false)
    | half a b s => (5, some a.succ, none, b, s, false)
    | mind a b s => (6, some a.succ, none, b, s, false)
    | put a b s => (7, some a.succ, none, b, s, false)
    | pick a c i j => (8, some a.succ, none, c, i, j)
    | bar a b => (9, some a.succ, none, b, false, false)
    | tell o i j => (10, some o.1.succ, none, o.2, i, j)
    | gateOf o => (11, some o.1.succ, none, o.2, false, false)
    | enter o => (11, some o.1.succ, none, o.2, true, false)
    | book' o => (12, some o.1.succ, none, o.2, false, false)
    | book o => (12, some o.1.succ, none, o.2, true, false)
  exact Finite.of_injective f fun x y e => by cases x <;> cases y <;> simp_all [f, Prod.ext_iff]

theorem lineAt_inj (a : Fin (n + 1)) {k k' : Option (Fin m)} (h : lineAt a k = lineAt a k') : k = k' := by cases k <;> cases k' <;> simp_all [lineAt]

section stage
variable {σ} {S P : Simple.Step (n + 1) m → Bool} {y : ℕ → Mk n m → Bool} (h : Goes (redrawn σ ⟨S, P, noOutput⟩) y)
include h

/-- **where all the parts come right the page does** -/
theorem arrives (Q : Page n) (H : Simple.Step (n + 1) m → Bool) (c : Fin (n + 1) → Option (Fin m) → Place) (d : Bits n) (g w : Bool) (u : Fin n → Bool → Bool) (opn : ∀ k, H k = false → S k = false ∧ P k = false)
    (idle0 : ∀ a k, H (lineAt a k) = false → y 0 (gate a k) = true ∧ ∀ b s, y 0 (write a k b s) = false)
    (idle1 : ∀ a : Fin n, H (.inl a.succ) = false → ∀ b s, y 0 (put a b s) = false)
    (bk : ∀ o, y 0 (gateOf o) = true ∧ y 0 (enter o) = false ∧ y 0 (book o) = decide (o ∈ Q.book) ∧ y 0 (book' o) = !decide (o ∈ Q.book))
    (rg : ∀ a b s, ∀ᶠ t in atTop, y t (ring a b s) = xor (side b (Q.ring a)) s)
    (hd : ∀ a k, H (lineAt a k) = true → (∀ᶠ t in atTop, y t (gate a k) = g) ∧ ∀ b s, (∀ᶠ t in atTop, y t (look a k b s) = false) ∧ (∀ᶠ t in atTop, y t (keep a k b s) = xor (side b (c a k)) s) ∧
      ∀ᶠ t in atTop, y t (write a k b s) = (w && !xor (side b (c a k)) s))
    (hd' : ∀ a : Fin n, H (.inl a.succ) = true → ∀ b s, (∀ᶠ t in atTop, y t (half a b s) = false) ∧ (∀ᶠ t in atTop, y t (mind a b s) = xor (!side b (d a)) s) ∧
      ∀ᶠ t in atTop, y t (put a b s) = (u a b && xor (side b (d a)) s)) : ∀ᶠ t in atTop, y t = mid σ Q H c d g w u := by
  have ne := fun o => nothing_entered h o rfl (bk o).1 (bk o).2.1
  have bs := fun o => book_stays h o _ (fun t e => absurd e (by rw [(ne o t).2]; decide)) (bk o).2.2.1 (bk o).2.2.2
  have fl : ∀ a k, H (lineAt a k) = false → _ := fun a k e => follows h a k (opn _ e).1 (found σ Q.ring a k) fun b s => by
    have := eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun s => rg a b s
    exact this.mono fun t q => seen_is σ Q.ring (y t) q a k b s
  have pk := fun a => picks_come h a Q.book (Q.ring 0) (rg 0) fun k => ⟨.of_forall fun t => (bs (a, k) t).1, .of_forall fun t => (bs (a, k) t).2⟩
  suffices ∀ μ, ∀ᶠ t in atTop, y t μ = mid σ Q H c d g w u μ from (eventually_all.2 this).mono fun t q => funext q
  intro μ
  cases μ with
  | ring a b s => exact rg a b s
  | look a k b s =>
    cases e : H (lineAt a k)
    · simpa [mid, e, rest] using (fl a k e).1 b s
    · simpa [mid, e] using ((hd a k e).2 b s).1
  | keep a k b s =>
    cases e : H (lineAt a k)
    · simpa [mid, e, rest] using (fl a k e).2 b s
    · simpa [mid, e] using ((hd a k e).2 b s).2.1
  | gate a k =>
    cases e : H (lineAt a k)
    · exact .of_forall fun t => by simpa [mid, e] using (idle h a k (opn _ e).2 (idle0 a k e).1 (idle0 a k e).2 t).1
    · simpa [mid, e] using (hd a k e).1
  | write a k b s =>
    cases e : H (lineAt a k)
    · exact .of_forall fun t => by simpa [mid, e] using (idle h a k (opn _ e).2 (idle0 a k e).1 (idle0 a k e).2 t).2 b s
    · simpa [mid, e] using ((hd a k e).2 b s).2.2
  | half a b s =>
    cases e : H (.inl a.succ)
    · simpa [mid, e, rest] using (follows' h a (opn _ e).1 (Q.ring a.succ) (rg a.succ)).1 b s
    · simpa [mid, e] using (hd' a e b s).1
  | mind a b s =>
    cases e : H (.inl a.succ)
    · simpa [mid, e, rest] using (follows' h a (opn _ e).1 (Q.ring a.succ) (rg a.succ)).2 b s
    · simpa [mid, e] using (hd' a e b s).2.1
  | put a b s =>
    cases e : H (.inl a.succ)
    · exact .of_forall fun t => by simpa [mid, e] using idle_put h a (opn _ e).2 (idle0 a.succ none e).1 (idle1 a e) t b s
    · simpa [mid, e] using (hd' a e b s).2.2
  | pick a c i j => exact (pk a).1 c i j
  | bar a b => exact (pk a).2 b
  | tell o i j => exact tells h o _ _ (rg 0) (rg o.1.succ) i j
  | gateOf o => exact .of_forall fun t => (ne o t).1
  | enter o => exact .of_forall fun t => (ne o t).2
  | book' o => exact .of_forall fun t => (bs o t).2
  | book o => exact .of_forall fun t => (bs o t).1
end stage

/-! ## 6. A line of a ring or a mover -/

variable (ℓ : Simple.Step (n + 1) m)

def shutting : Lines n m := ⟨only ℓ, nowhere, noOutput⟩
def passing : Lines n m := ⟨only ℓ, only ℓ, noOutput⟩
def atRest : Lines n m := ⟨nowhere, nowhere, noOutput⟩

/-- what a line brings to a ring is what its hand there found. A ring with no hand of the line is let be -/
theorem step_is (x : Bits (n + 1)) (a : Fin (n + 1)) : (∀ k, lineAt a k = ℓ → step σ ℓ x a = found σ x a k) ∧ ((∀ k, lineAt a k ≠ ℓ) → step σ ℓ x a = x a) := by
  constructor
  · rintro k rfl; cases k <;> simp [lineAt, step, found]
  · intro h; rcases ℓ with r | j
    · have : a ≠ r := fun e => h none (by rw [e]; rfl)
      simp [step, this]
    · exact absurd rfl (h (some j))

variable {σ ℓ}
theorem only_yes {k : Simple.Step (n + 1) m} : only ℓ k = true ↔ k = ℓ := by simp [only]
theorem only_no {k : Simple.Step (n + 1) m} : only ℓ k = false ↔ k ≠ ℓ := by simp [only]

/-- a stopped line that isn't the ring's own leaves it where it is -/
theorem held_else (Q : Page n) (a : Fin (n + 1)) (no : ∀ c : Fin n, c.succ = a → (.inl c.succ : Simple.Step (n + 1) m) ≠ ℓ) : (held (.hold ℓ : Line n m) Q).ring a = Q.ring a := by
  revert no; refine Fin.cases (fun _ => held_zero _ Q) (fun c no => ?_) a
  rcases ℓ with i | j
  · exact held_apply (σ := fun j => Equiv.refl _) (.inl i) Q c.succ fun e => no c rfl (congrArg Sum.inl e)
  · rfl
/-- the ring's own line, stopped, turns over the free side and no other -/
theorem held_own (Q : Page n) (c : Fin n) (e : (.inl c.succ : Simple.Step (n + 1) m) = ℓ) (r : recs Q.book c ≠ (false, false)) (b : Bool) :
    side b ((held (.hold ℓ : Line n m) Q).ring c.succ) = xor (side b (Q.ring c.succ)) (free (recs Q.book c) (Q.ring 0) b) := by
  subst e; rw [held_succ, if_pos rfl]; exact free_is _ _ _ _ r
theorem stopped_own (Q : Page n) (c : Fin n) : Stopped σ Q.book (.hold (.inl c.succ) : Line n m) ↔ recs Q.book c ≠ (false, false) := by
  constructor
  · rintro ⟨⟨a, k⟩, ho, e | e⟩
    · exact absurd (show (0 : Fin (n + 1)) = c.succ from e) (Fin.succ_ne_zero c).symm
    · have : a = c := Fin.succ_injective _ (show a.succ = c.succ from e)
      subst this; intro q; have := recs_side Q.book a k; rw [q] at this; cases k <;> simp_all [side]
  · intro r; by_contra s; apply r
    simp only [recs, Prod.mk.injEq, decide_eq_false_iff_not]
    exact ⟨fun q => s ⟨_, q, .inr rfl⟩, fun q => s ⟨_, q, .inr rfl⟩⟩

/-- **shut** -/
theorem stage1 (Q : Page n) : Settles (redrawn σ (shutting ℓ)) (rest σ Q) (mid σ Q (only ℓ) (found σ Q.ring) (fun a => Q.ring a.succ) true false noSide) := fun y h h0 => by
  have id := fun a k => idle h a k rfl (by rw [h0]; rfl) fun b s => by rw [h0]; rfl
  have ip := fun a => idle_put h a rfl (by rw [h0]; rfl) fun b s => by rw [h0]; rfl
  refine arrives h Q (only ℓ) _ _ true false noSide (fun k e => ⟨e, rfl⟩) (fun a k _ => ⟨by rw [h0]; rfl, fun b s => by rw [h0]; rfl⟩) (fun a _ b s => by rw [h0]; rfl) (fun o => by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun a b s => .of_forall fun t => side_stays h a b _ (fun s => by rw [h0]; rfl) (fun t s e => absurd e (by rw [not_written (fun k => (id a k t).2 b s) fun c _ => ip c t b s]; decide)) t s)
    (fun a k e => ⟨.of_forall fun t => (id a k t).1, fun b s => ⟨look_shut h a k e b s, ?_, ?_⟩⟩) fun a e b s => ⟨half_shut h a e b s, ?_, ?_⟩
  · exact .of_forall fun t => keeps h a k e _ (fun b s => by rw [h0]; rfl) (fun b s => by rw [h0]; simp [rest]) t b s
  · exact .of_forall fun t => by rw [(id a k t).2]; rfl
  · exact .of_forall fun t => minds h a e b _ (fun s => by rw [h0]; rfl) (fun s => by rw [h0]; simp [rest]) t s
  · exact .of_forall fun t => by rw [ip a t b s]; rfl

/-- does the line go through, or is it stopped by a record -/
def goes (σ : Fin m → Equiv.Perm (Fin (n + 1))) (ℓ : Simple.Step (n + 1) m) (Q : Page n) : Bool := !decide (Stopped σ Q.book (.hold ℓ : Line n m))
/-- where the new hands may write -/
def may (Q : Page n) : Fin n → Bool → Bool := fun a b => free (recs Q.book a) (Q.ring 0) b

/-- **passed.** If no record is in the way, the rings come to read what the old hands keep. If one is, the ring whose own line it is has its free side turned over by the new hand, and nothing else is written -/
theorem stage2 (Q : Page n) : Settles (redrawn σ (passing ℓ)) (mid σ Q (only ℓ) (found σ Q.ring) (fun a => Q.ring a.succ) true false noSide)
    (mid σ (Minimal.cross σ (.hold ℓ) Q) (only ℓ) (found σ Q.ring) (fun a => Q.ring a.succ) false (goes σ ℓ Q) (may Q)) := fun y h h0 => by
  have bk : ∀ o, y 0 (gateOf o) = true ∧ y 0 (enter o) = false ∧ y 0 (book o) = decide (o ∈ Q.book) ∧ y 0 (book' o) = !decide (o ∈ Q.book) := fun o => by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩
  have bs : ∀ o t, y t (book o) = decide (o ∈ Q.book) ∧ y t (book' o) = !decide (o ∈ Q.book) := fun o => book_stays h o _ (fun t e => absurd e (by rw [(nothing_entered h o rfl (bk o).1 (bk o).2.1 t).2]; decide)) (bk o).2.2.1 (bk o).2.2.2
  have w0 : ∀ a k b s, y 0 (write a k b s) = false := fun a k b s => by rw [h0]; simp [mid]
  have p0 : ∀ a b s, y 0 (put a b s) = false := fun a b s => by rw [h0]; simp [mid, noSide]
  have id := fun a k (e : lineAt a k ≠ ℓ) => idle h a k (only_no.2 e) (by rw [h0]; simp [mid]) (w0 a k)
  have ip := fun (a : Fin n) (e : (.inl a.succ : Simple.Step (n + 1) m) ≠ ℓ) => idle_put h a (only_no.2 e) (by rw [h0]; simp [mid]) (p0 a)
  have kp := fun a k (e : only ℓ (lineAt a k) = true) => keeps h a k e (found σ Q.ring a k) (fun b s => by rw [h0]; simp [mid, e]) fun b s => by rw [h0]; simp [mid, e]
  have md := fun (a : Fin n) (e : only ℓ (.inl a.succ) = true) b => minds h a e b (!side b (Q.ring a.succ)) (fun s => by rw [h0]; simp [mid, e]) fun s => by rw [h0]; simp [mid, e]
  have gt := fun a k (e : only ℓ (lineAt a k) = true) => (gate_comes h a k).mono fun t q => (q.trans (by rw [show (passing ℓ).pass (lineAt a k) = true from e]; rfl) : y t (gate a k) = false)
  -- the reference stays while a ring's own line is worked, and so the bars do
  have ref : ∀ c : Fin n, (.inl c.succ : Simple.Step (n + 1) m) = ℓ → ∀ t b s, y t (ring 0 b s) = xor (side b (Q.ring 0)) s := fun c e t b s =>
    side_stays h 0 b _ (fun s => by rw [h0]; rfl) (fun t s q => absurd q (by
      rw [not_written (fun k => (id 0 k (by rw [← e]; cases k <;> simp [lineAt, (Fin.succ_ne_zero c).symm]) t).2 b s) fun c' q => absurd q (Fin.succ_ne_zero c')]; decide)) t s
  have br : ∀ c : Fin n, (.inl c.succ : Simple.Step (n + 1) m) = ℓ → ∀ t b, y t (bar c b) = !may Q c b := fun c e =>
    bar_stays h c Q.book (Q.ring 0) (ref c e) (fun t k => bs (c, k) t) (fun _ _ _ => by rw [h0]; rfl) fun _ => by rw [h0]; rfl
  have pf : ∀ (c : Fin n) (b : Bool), may Q c b = false → ∀ t s, y t (put c b s) = false := fun c b f => by
    by_cases e : (.inl c.succ : Simple.Step (n + 1) m) = ℓ
    · exact barred h c b (fun t => by rw [br c e, f]; rfl) (p0 c b)
    · exact fun t s => ip c e t b s
  have pt : ∀ (c : Fin n), only ℓ (.inl c.succ) = true → ∀ b s, ∀ᶠ t in atTop, y t (put c b s) = (may Q c b && xor (side b (Q.ring c.succ)) s) := fun c e b s =>
    h.comes _ _ ((gt c.succ none e).mono fun t q => by show Mark.cross [y t (gate c.succ none), _, _] = _; rw [q, md c e, br c (only_yes.1 e)]; exact put_is _ _ _)
  -- what the old hands write
  have wg : goes σ ℓ Q = true → ∀ a k, only ℓ (lineAt a k) = true → ∀ b s, ∀ᶠ t in atTop, y t (write a k b s) = !xor (side b (found σ Q.ring a k)) s := fun go a k e b s => by
    refine h.comes _ _ ((gt a k e).mono fun t q => ?_)
    show Mark.cross (y t (gate a k) :: y t (keep a k b s) :: _) = _
    have none : ((stops σ (lineAt a k)).map fun o => y t (book o)).any _root_.id = false := by
      rw [List.any_eq_false]; rintro v hv
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hv
      rw [(bs o t).1]; rw [only_yes.1 e] at ho; simp only [_root_.id, decide_eq_true_eq]
      exact fun q => (by simpa [goes] using go : ¬ Stopped σ Q.book (.hold ℓ : Line n m)) ⟨o, q, (mem_stops σ ℓ o).1 ho⟩
    rw [q, kp a k e]; simp only [Mark.cross, List.any_cons, none]; simp
  have wn : goes σ ℓ Q = false → ∀ a k t b s, y t (write a k b s) = false := fun st a k => by
    by_cases e : lineAt a k = ℓ
    · obtain ⟨o, ho, q⟩ : Stopped σ Q.book (.hold ℓ : Line n m) := by simpa [goes] using st
      exact held_back h a k o (by rw [e]; exact (mem_stops σ ℓ o).2 q) (fun t => (bs o t).1.trans (decide_eq_true ho)) (w0 a k)
    · exact fun t => (id a k e t).2
  have bk' := bk; rw [← hold_book σ ℓ Q] at bk'
  refine arrives h (Minimal.cross σ (.hold ℓ) Q) (only ℓ) _ _ false (goes σ ℓ Q) (may Q) (fun k e => ⟨e, e⟩) (fun a k e => ⟨by rw [h0]; simp [mid], w0 a k⟩) (fun a _ => p0 a) bk' (fun a b => ?_)
    (fun a k e => ⟨gt a k e, fun b s => ⟨look_shut h a k e b s, .of_forall fun t => kp a k e t b s, ?_⟩⟩) fun a e b s => ⟨half_shut h a e b s, .of_forall fun t => md a e b t s, pt a e b s⟩
  · cases go : goes σ ℓ Q
    · -- stopped
      have st : Stopped σ Q.book (.hold ℓ : Line n m) := by simpa [goes] using go
      rw [show Minimal.cross σ (.hold ℓ) Q = held (.hold ℓ) Q from if_pos st]
      by_cases q : ∃ c : Fin n, c.succ = a ∧ (.inl c.succ : Simple.Step (n + 1) m) = ℓ
      · obtain ⟨c, rfl, e⟩ := q
        have r : recs Q.book c ≠ (false, false) := (stopped_own (σ := σ) Q c).1 (e ▸ st)
        rw [held_own Q c e r]
        cases f : free (recs Q.book c) (Q.ring 0) b
        · rw [Bool.xor_false]
          exact fun s => .of_forall fun t => side_stays h _ b _ (fun s => by rw [h0]; rfl) (fun t s q => absurd q (by
            rw [not_written (fun k => wn go _ k t b s) fun c' hc => by rw [Fin.succ_injective _ hc]; exact pf c b f t s]; decide)) t s
        · rw [Bool.xor_true]
          refine side_comes h _ b _ fun s => (pt c (only_yes.2 e) b s).mono fun t q => ?_
          rw [show may Q c b = true from f, Bool.true_and] at q
          rw [not_side, Bool.not_not, ← q, Bool.eq_iff_iff, written_iff]
          exact ⟨by rintro (⟨k, w⟩ | ⟨c', hc, w⟩); exacts [absurd w (by rw [wn go]; decide), Fin.succ_injective _ hc ▸ w], fun w => .inr ⟨c, rfl, w⟩⟩
      · have q : ∀ c : Fin n, c.succ = a → (.inl c.succ : Simple.Step (n + 1) m) ≠ ℓ := fun c hc e => q ⟨c, hc, e⟩
        rw [held_else Q a q]
        exact fun s => .of_forall fun t => side_stays h a b _ (fun s => by rw [h0]; rfl) (fun t s w => absurd w (by rw [not_written (fun k => wn go a k t b s) fun c hc => ip c (q c hc) t b s]; decide)) t s
    · -- not stopped
      have st : ¬ Stopped σ Q.book (.hold ℓ : Line n m) := by simpa [goes] using go
      rw [show Minimal.cross σ (.hold ℓ) Q = { Q with ring := step σ ℓ Q.ring } from if_neg st]
      have np : ∀ (c : Fin n) t s, y t (put c b s) = false := fun c => by
        by_cases e : (.inl c.succ : Simple.Step (n + 1) m) = ℓ
        · have r : recs Q.book c = (false, false) := by by_contra r; exact st (e ▸ (stopped_own (σ := σ) Q c).2 r)
          exact pf c b (by rw [may, r]; exact none_free _ _)
        · exact fun t s => ip c e t b s
      by_cases q : ∃ k, lineAt a k = ℓ
      · obtain ⟨k, e⟩ := q
        show ∀ s, ∀ᶠ t in atTop, _ = xor (side b (step σ ℓ Q.ring a)) s
        rw [(step_is σ ℓ Q.ring a).1 k e]
        refine side_comes h a b _ fun s => (wg go a k (only_yes.2 e) b s).mono fun t q => ?_
        rw [← q, Bool.eq_iff_iff, written_iff]
        refine ⟨?_, fun w => .inl ⟨k, w⟩⟩
        rintro (⟨k', w⟩ | ⟨c, -, w⟩)
        · by_cases e' : lineAt a k' = ℓ
          · rwa [lineAt_inj a (e'.trans e.symm)] at w
          · exact absurd w (by rw [(id a k' e' t).2]; decide)
        · exact absurd w (by rw [np]; decide)
      · have q : ∀ k, lineAt a k ≠ ℓ := fun k e => q ⟨k, e⟩
        show ∀ s, ∀ᶠ t in atTop, _ = xor (side b (step σ ℓ Q.ring a)) s
        rw [(step_is σ ℓ Q.ring a).2 q]
        exact fun s => .of_forall fun t => side_stays h a b _ (fun s => by rw [h0]; rfl) (fun t s w => absurd w (by rw [not_written (fun k => (id a k (q k) t).2 b s) fun c _ => np c t s]; decide)) t s
  · cases go : goes σ ℓ Q
    · exact .of_forall fun t => by rw [wn go]; rfl
    · simpa using wg go a k e b s

/-- **stopped:** nothing more is written, and what is still written says what the rings say -/
theorem stage3 (Q : Page n) (c : Fin (n + 1) → Option (Fin m) → Place) (d : Bits n) (w : Bool) (u : Fin n → Bool → Bool) (hc : w = true → ∀ a k, lineAt a k = ℓ → Q.ring a = c a k) (hs : w = false → ∃ o ∈ Q.book, o ∈ stops σ ℓ)
    (hu : ∀ (a : Fin n) b, u a b = may Q a b) (hd : ∀ (a : Fin n) b, (.inl a.succ : Simple.Step (n + 1) m) = ℓ → u a b = true → side b (Q.ring a.succ) = !side b (d a)) :
    Settles (redrawn σ (shutting ℓ)) (mid σ Q (only ℓ) c d false w u) (mid σ Q (only ℓ) c d true false noSide) := fun y h h0 => by
  have bk : ∀ o, y 0 (gateOf o) = true ∧ y 0 (enter o) = false ∧ y 0 (book o) = decide (o ∈ Q.book) ∧ y 0 (book' o) = !decide (o ∈ Q.book) := fun o => by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩
  have bs : ∀ o t, y t (book o) = decide (o ∈ Q.book) ∧ y t (book' o) = !decide (o ∈ Q.book) := fun o => book_stays h o _ (fun t e => absurd e (by rw [(nothing_entered h o rfl (bk o).1 (bk o).2.1 t).2]; decide)) (bk o).2.2.1 (bk o).2.2.2
  have id := fun a k (e : lineAt a k ≠ ℓ) => idle h a k rfl (by rw [h0]; simp [mid, only_no.2 e]) fun b s => by rw [h0]; simp [mid, only_no.2 e]
  have ip := fun (a : Fin n) (e : (.inl a.succ : Simple.Step (n + 1) m) ≠ ℓ) => idle_put h a rfl (by rw [h0]; simp [mid, lineAt, only_no.2 e]) fun b s => by rw [h0]; simp [mid, only_no.2 e]
  have kp := fun a k (e : only ℓ (lineAt a k) = true) => keeps h a k e (c a k) (fun b s => by rw [h0]; simp [mid, e]) fun b s => by rw [h0]; simp [mid, e]
  have md := fun (a : Fin n) (e : only ℓ (.inl a.succ) = true) b => minds h a e b (!side b (d a)) (fun s => by rw [h0]; simp [mid, e]) fun s => by rw [h0]; simp [mid, e]
  have gt : ∀ a k, ∀ᶠ t in atTop, y t (gate a k) = true := fun a k => gate_comes h a k
  have wt : ∀ t a k b s, y t (write a k b s) = true → xor (side b (Q.ring a)) s = false := fun t a k b s e => by
    by_cases q : lineAt a k = ℓ
    · cases w
      · obtain ⟨o, ho, so⟩ := hs rfl
        exact absurd e (by rw [held_back h a k o (q ▸ so) (fun t => (bs o t).1.trans (decide_eq_true ho)) (fun b s => by rw [h0]; simp [mid]) t b s]; decide)
      · rw [hc rfl a k q]; exact writes_true h a k _ (kp a k (only_yes.2 q)) (fun b s => by rw [h0]; simp [mid, only_yes.2 q]) t b s e
    · exact absurd e (by rw [(id a k q t).2]; decide)
  have pw : ∀ t (a : Fin n) b s, y t (put a b s) = true → xor (side b (Q.ring a.succ)) s = false := fun t a b s e => by
    by_cases q : (.inl a.succ : Simple.Step (n + 1) m) = ℓ
    · have ref : ∀ t b s, y t (ring 0 b s) = xor (side b (Q.ring 0)) s := fun t b s =>
        side_stays h 0 b _ (fun s => by rw [h0]; rfl) (fun t s w => absurd w (by
          rw [not_written (fun k => (id 0 k (by rw [← q]; cases k <;> simp [lineAt, (Fin.succ_ne_zero a).symm]) t).2 b s) fun c' q => absurd q (Fin.succ_ne_zero c')]; decide)) t s
      have br := bar_stays h a Q.book (Q.ring 0) ref (fun t k => bs (a, k) t) (fun _ _ _ => by rw [h0]; rfl) fun _ => by rw [h0]; rfl
      cases f : u a b
      · have f' : free (recs Q.book a) (Q.ring 0) b = false := (hu a b).symm.trans f
        exact absurd e (by rw [barred h a b (fun t => by rw [br, f']; rfl) (fun s => by rw [h0]; simp [mid, f]) t s]; decide)
      · rw [hd a b q f]
        exact puts_true h a b _ (md a (only_yes.2 q) b) (fun s => by rw [h0]; simp [mid, only_yes.2 q, f]) t s e
    · exact absurd e (by rw [ip a q]; decide)
  refine arrives h Q (only ℓ) c d true false noSide (fun k e => ⟨e, rfl⟩) (fun a k e => ⟨by rw [h0]; simp [mid, e], fun b s => by rw [h0]; simp [mid, e]⟩) (fun a e b s => by rw [h0]; simp [mid, e]) bk
    (fun a b s => .of_forall fun t => side_stays h a b _ (fun s => by rw [h0]; rfl) (fun t s e => ?_) t s)
    (fun a k e => ⟨gt a k, fun b s => ⟨look_shut h a k e b s, .of_forall fun t => kp a k e t b s, ?_⟩⟩) fun a e b s => ⟨half_shut h a e b s, .of_forall fun t => md a e b t s, ?_⟩
  · rcases (written_iff _ a b s).1 e with ⟨k, q⟩ | ⟨c', rfl, q⟩
    · exact wt t a k b s q
    · exact pw t c' b s q
  · exact h.comes _ _ ((gt a k).mono fun t q => by show Mark.cross (y t (gate a k) :: _) = _; rw [q]; simp [Mark.cross])
  · exact h.comes _ _ ((gt a.succ none).mono fun t q => by show Mark.cross [y t (gate a.succ none), _, _] = _; rw [q]; simp [Mark.cross, noSide])

/-- **opened:** the hands follow again -/
theorem stage4 (Q : Page n) (c : Fin (n + 1) → Option (Fin m) → Place) (d : Bits n) : Settles (redrawn σ atRest) (mid σ Q (only ℓ) c d true false noSide) (rest σ Q) := fun y h h0 => by
  rw [← mid_none σ Q c d true false noSide]
  have g0 : ∀ a k, y 0 (gate a k) = true ∧ ∀ b s, y 0 (write a k b s) = false := fun a k => by rw [h0]; simp [mid]
  have p0 : ∀ (a : Fin n) b s, y 0 (put a b s) = false := fun a b s => by rw [h0]; simp [mid, noSide]
  have id := fun a k => idle h a k rfl (g0 a k).1 (g0 a k).2
  have ip := fun (a : Fin n) => idle_put h a rfl (g0 a.succ none).1 (p0 a)
  exact arrives h Q (fun _ => false) c d true false noSide (fun k e => ⟨rfl, rfl⟩) (fun a k _ => g0 a k) (fun a _ => p0 a) (fun o => by rw [h0]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun a b s => .of_forall fun t => side_stays h a b _ (fun s => by rw [h0]; rfl) (fun t s e => absurd e (by rw [not_written (fun k => (id a k t).2 b s) fun c _ => ip c t b s]; decide)) t s)
    (fun a k e => absurd e (by decide)) fun a e => absurd e (by decide)

/-! ## 7. The line of a record -/

variable (σ ℓ) in
def noting (o : Output n) : Lines n m := ⟨nowhere, nowhere, fun o' => decide (o' = o)⟩

/-- the page while an output is tried for a record: its gate is open, and what it shows is entered -/
def noted (Q : Page n) (o₀ : Output n) (e : Bool) : Mk n m → Bool
  | gateOf o => !decide (o = o₀)
  | enter o => decide (o = o₀) && e
  | μ => rest σ Q μ

/-- the marks that a record doesn't touch -/
def Far : Mk n m → Prop
  | gateOf _ => False
  | enter _ => False
  | book' _ => False
  | book _ => False
  | pick _ _ _ _ => False
  | bar _ _ => False
  | _ => True

/-- while no line of a ring or a mover is worked, rings and hands stand as they are, whatever is done at the records -/
theorem all_stand {L : Lines n m} (hL : L.shut = nowhere ∧ L.pass = nowhere) {y : ℕ → Mk n m → Bool} (h : Goes (redrawn σ L) y) (Q : Page n)
    (start : ∀ μ, Far μ → y 0 μ = rest σ Q μ) : ∀ t μ, Far μ → y t μ = rest σ Q μ :=
  h.stays (fun μ v => Far μ → v = rest σ Q μ) start fun t A μ hμ => by
    have rg : ∀ a b s, y t (ring a b s) = xor (side b (Q.ring a)) s := fun a b s => A (ring a b s) trivial
    cases μ with
    | ring a b s =>
      rw [ring_is, not_written (fun k => A (write a k b s) trivial) fun c _ => A (put c b s) trivial, rg]
      exact held_pair _ _ _ fun q => absurd q (by decide)
    | look a k b s => show Mark.cross [L.shut _, y t (seen σ a k b s)] = _; rw [seen_is σ Q.ring _ rg, hL.1]; simp [Mark.cross, nowhere, rest]
    | keep a k b s =>
      show Mark.cross [y t (keep a k b (!s)), y t (look a k b s)] = _
      rw [A (keep a k b (!s)) trivial, A (look a k b s) trivial]; exact held_pair _ _ _ (by simp [rest])
    | gate a k => show Mark.cross [L.pass _] = _; rw [hL.2]; rfl
    | write a k b s => show Mark.cross (y t (gate a k) :: _) = _; rw [A (gate a k) trivial]; rfl
    | half a b s => show Mark.cross [L.shut _, y t (ring a.succ b (!s))] = _; rw [rg, hL.1, other_side]; simp [Mark.cross, nowhere, rest]
    | mind a b s =>
      show Mark.cross [y t (mind a b (!s)), y t (half a b s)] = _
      rw [A (mind a b (!s)) trivial, A (half a b s) trivial]; exact held_pair _ _ _ (by simp [rest])
    | put a b s => show Mark.cross [y t (gate a.succ none), _, _] = _; rw [A (gate a.succ none) trivial]; rfl
    | tell o i j => show Mark.cross [_, _, _] = _; rw [rg, rg, rg, tell_is]; rfl
    | pick a c i j => exact hμ.elim
    | bar a b => exact hμ.elim
    | gateOf o => exact hμ.elim
    | enter o => exact hμ.elim
    | book' o => exact hμ.elim
    | book o => exact hμ.elim

/-- the page after an output is tried for a record -/
def tried (Q : Page n) (o : Output n) : Page n := if Q.shows o then { Q with book := insert o Q.book } else Q

theorem tried_ring (Q : Page n) (o : Output n) : (tried Q o).ring = Q.ring := by unfold tried; split_ifs <;> rfl
theorem tried_book (Q : Page n) (o₀ o : Output n) : decide (o ∈ (tried Q o₀).book) = (decide (o ∈ Q.book) || decide (o = o₀) && Q.shows o₀) := by
  unfold tried; split_ifs with d
  · simp [d, Bool.or_comm, Finset.mem_insert, Bool.decide_or]
  · simp [d]

theorem entered {L : Lines n m} {z : Mk n m → Bool} (Q : Page n) (st : ∀ μ, Far μ → z μ = rest σ Q μ) (o : Output n) : redrawn σ L z (enter o) = (!z (gateOf o) && Q.shows o) := by
  show Mark.cross [z (gateOf o), z (tell o false false), z (tell o true false), z (tell o true true), z (tell o false true)] = _
  rw [st (tell o false false) trivial, st (tell o true false) trivial, st (tell o true true) trivial, st (tell o false true) trivial]; exact enter_is _ _ _ _

/-- **tried** -/
theorem stageNote (Q : Page n) (o₀ : Output n) : Settles (redrawn σ (noting o₀)) (rest σ Q) (noted (σ := σ) (tried Q o₀) o₀ (Q.shows o₀)) := fun y h h0 => by
  have st := all_stand ⟨rfl, rfl⟩ h Q fun μ _ => by rw [h0]
  have en : ∀ o t, redrawn σ (noting o₀) (y t) (enter o) = (!y t (gateOf o) && Q.shows o) := fun o t => entered Q (st t) o
  suffices ∀ μ, ∀ᶠ t in atTop, y t μ = noted (σ := σ) (tried Q o₀) o₀ (Q.shows o₀) μ from (eventually_all.2 this).mono fun t q => funext q
  have same : ∀ μ : Mk n m, Far μ → noted (σ := σ) (tried Q o₀) o₀ (Q.shows o₀) μ = rest σ Q μ := fun μ hμ => by
    cases μ <;> first | (simp only [noted, rest, tried_ring]; done) | exact hμ.elim
  have recs' : ∀ o, (∀ᶠ t in atTop, y t (gateOf o) = !decide (o = o₀)) ∧ (∀ᶠ t in atTop, y t (enter o) = (decide (o = o₀) && Q.shows o₀)) ∧
      (∀ᶠ t in atTop, y t (book o) = decide (o ∈ (tried Q o₀).book)) ∧ ∀ᶠ t in atTop, y t (book' o) = !decide (o ∈ (tried Q o₀).book) := fun o => by
    have g := gateOf_comes h o
    have e : ∀ᶠ t in atTop, y t (enter o) = (decide (o = o₀) && Q.shows o₀) := h.comes _ _ (g.mono fun t q => by
      rw [en, q, Bool.not_not]; show (decide (o = o₀) && _) = _
      by_cases c : o = o₀
      · subst c; rfl
      · simp [c])
    refine ⟨g, e, ?_⟩
    rw [tried_book]
    by_cases c : o = o₀
    · subst c
      cases d : Q.shows o
      · have no : ∀ t, y t (enter o) = false := by
          have := h.stays (fun μ v => μ = enter o → v = false) (fun μ => by rintro rfl; rw [h0]; rfl) fun t A μ => by rintro rfl; rw [en, d, Bool.and_false]
          exact fun t => this t _ rfl
        have := book_stays h o _ (fun t e => absurd e (by rw [no]; decide)) (by rw [h0]; rfl : y 0 (book o) = decide (o ∈ Q.book)) (by rw [h0]; rfl)
        simp only [decide_true, Bool.true_and, Bool.or_false]
        exact ⟨.of_forall fun t => (this t).1, .of_forall fun t => (this t).2⟩
      · rw [d] at e
        have b' : ∀ᶠ t in atTop, y t (book' o) = false := h.comes _ _ (e.mono fun t q => by show Mark.cross [y t (book o), y t (enter o)] = _; rw [q]; simp [Mark.cross])
        have b : ∀ᶠ t in atTop, y t (book o) = true := h.comes _ _ (b'.mono fun t q => by show Mark.cross [y t (book' o)] = _; rw [q]; rfl)
        simp only [decide_true, Bool.true_and, Bool.or_true, Bool.not_true]; exact ⟨b, b'⟩
    · have nt : (noting o₀ : Lines n m).note o = false := by simp [noting, c]
      have no := nothing_entered h o nt (by rw [h0]; rfl) (by rw [h0]; rfl)
      have := book_stays h o _ (fun t e => absurd e (by rw [(no t).2]; decide)) (by rw [h0]; rfl : y 0 (book o) = decide (o ∈ Q.book)) (by rw [h0]; rfl)
      simp only [c, decide_false, Bool.false_and, Bool.or_false]
      exact ⟨.of_forall fun t => (this t).1, .of_forall fun t => (this t).2⟩
  have pk := fun a => picks_come h a (tried Q o₀).book (Q.ring 0) (fun b s => .of_forall fun t => st t (ring 0 b s) trivial) fun k => ⟨(recs' (a, k)).2.2.1, (recs' (a, k)).2.2.2⟩
  intro μ
  cases μ with
  | gateOf o => exact (recs' o).1
  | enter o => exact (recs' o).2.1
  | book' o => exact (recs' o).2.2.2
  | book o => exact (recs' o).2.2.1
  | pick a c i j => rw [show noted (σ := σ) (tried Q o₀) o₀ (Q.shows o₀) (pick a c i j) = picked (recs (tried Q o₀).book a) (Q.ring 0) c i j by simp only [noted, rest, tried_ring]]; exact (pk a).1 c i j
  | bar a b => rw [show noted (σ := σ) (tried Q o₀) o₀ (Q.shows o₀) (bar a b) = !free (recs (tried Q o₀).book a) (Q.ring 0) b by simp only [noted, rest, tried_ring]]; exact (pk a).2 b
  | ring a b s => exact .of_forall fun t => (st t (ring a b s) trivial).trans (same (ring a b s) trivial).symm
  | look a k b s => exact .of_forall fun t => (st t (look a k b s) trivial).trans (same (look a k b s) trivial).symm
  | keep a k b s => exact .of_forall fun t => (st t (keep a k b s) trivial).trans (same (keep a k b s) trivial).symm
  | gate a k => exact .of_forall fun t => (st t (gate a k) trivial).trans (same (gate a k) trivial).symm
  | write a k b s => exact .of_forall fun t => (st t (write a k b s) trivial).trans (same (write a k b s) trivial).symm
  | half a b s => exact .of_forall fun t => (st t (half a b s) trivial).trans (same (half a b s) trivial).symm
  | mind a b s => exact .of_forall fun t => (st t (mind a b s) trivial).trans (same (mind a b s) trivial).symm
  | put a b s => exact .of_forall fun t => (st t (put a b s) trivial).trans (same (put a b s) trivial).symm
  | tell o i j => exact .of_forall fun t => (st t (tell o i j) trivial).trans (same (tell o i j) trivial).symm

/-- **and closed again** -/
theorem stageClose (Q : Page n) (o₀ : Output n) (e₀ : Bool) (he : e₀ = true → o₀ ∈ Q.book) (hs : e₀ = Q.shows o₀) : Settles (redrawn σ atRest) (noted (σ := σ) Q o₀ e₀) (rest σ Q) := fun y h h0 => by
  have st := all_stand ⟨rfl, rfl⟩ h Q fun μ hμ => by
    rw [h0]; cases μ <;> first | rfl | exact hμ.elim
  have en : ∀ o t, redrawn σ atRest (y t) (enter o) = (!y t (gateOf o) && Q.shows o) := fun o t => entered Q (st t) o
  suffices ∀ μ, ∀ᶠ t in atTop, y t μ = rest σ Q μ from (eventually_all.2 this).mono fun t q => funext q
  -- what is entered is in the book already
  have true_ : ∀ o t, y t (enter o) = true → o ∈ Q.book := fun o => by
    by_cases c : o = o₀
    · subst c
      have := h.stays (fun μ v => μ = enter o → v = true → e₀ = true) (fun μ => by rintro rfl q; rw [h0] at q; simpa [noted] using q) fun t A μ => by
        rintro rfl q; rw [en, ← hs] at q; exact (Bool.and_eq_true_iff.1 q).2
      exact fun t q => he (this t _ rfl q)
    · have no := nothing_entered h o rfl (by rw [h0]; simp [noted, c]) (by rw [h0]; simp [noted, c])
      exact fun t q => absurd q (by rw [(no t).2]; decide)
  have bs := fun o => book_stays h o (decide (o ∈ Q.book)) (fun t q => decide_eq_true (true_ o t q)) (by rw [h0]; rfl) (by rw [h0]; rfl)
  have g := fun o => gateOf_comes h o
  have pk := fun a => picks_come h a Q.book (Q.ring 0) (fun b s => .of_forall fun t => st t (ring 0 b s) trivial) fun k => ⟨.of_forall fun t => (bs (a, k) t).1, .of_forall fun t => (bs (a, k) t).2⟩
  intro μ
  cases μ with
  | gateOf o => exact g o
  | enter o => exact h.comes _ _ ((g o).mono fun t q => by rw [en, q]; rfl)
  | book' o => exact .of_forall fun t => (bs o t).2
  | book o => exact .of_forall fun t => (bs o t).1
  | pick a c i j => exact (pk a).1 c i j
  | bar a b => exact (pk a).2 b
  | ring a b s => exact .of_forall fun t => st t (ring a b s) trivial
  | look a k b s => exact .of_forall fun t => st t (look a k b s) trivial
  | keep a k b s => exact .of_forall fun t => st t (keep a k b s) trivial
  | gate a k => exact .of_forall fun t => st t (gate a k) trivial
  | write a k b s => exact .of_forall fun t => st t (write a k b s) trivial
  | half a b s => exact .of_forall fun t => st t (half a b s) trivial
  | mind a b s => exact .of_forall fun t => st t (mind a b s) trivial
  | put a b s => exact .of_forall fun t => st t (put a b s) trivial
  | tell o i j => exact .of_forall fun t => st t (tell o i j) trivial

/-! ## 8. The page is drawn -/

variable (σ)

/-- **what is done to cross a line,** stage by stage, each waiting for rest: shut, pass, stop, and open; or, for a record, open and close -/
def stages : Line n m → List (Lines n m)
  | .hold s => [shutting s, passing s, shutting s, atRest]
  | .record o => [noting o, atRest]

/-- stage after stage, each settled in any order, from `z` to `z'` -/
def Through : List (Lines n m) → (Mk n m → Bool) → (Mk n m → Bool) → Prop
  | [], z, z' => z' = z
  | L :: Ls, z, z' => ∃ z₁, Settles (redrawn σ L) z z₁ ∧ Through Ls z₁ z'

/-- **1. Every line does in marks what it does in the model, whatever the order.** From the page at rest with any rings and any book, the marks come to the page at rest that the model says. A record there stops only the side it shows -/
theorem crossing (ℓ : Line n m) (P : Page n) : Through σ (stages ℓ) (rest σ P) (rest σ (Minimal.cross σ ℓ P)) := by
  cases ℓ with
  | record o =>
    have e : Minimal.cross σ (.record o) P = tried P o := if_neg fun h => h
    rw [e]
    refine ⟨_, stageNote P o, _, stageClose (tried P o) o (P.shows o) (fun d => ?_) ?_, rfl⟩
    · unfold tried; rw [if_pos d]; exact Finset.mem_insert_self _ _
    · unfold tried; split_ifs <;> rfl
  | hold s =>
    have bk : (Minimal.cross σ (.hold s) P).book = P.book := hold_book σ s P
    -- the reference is the same after, when some ring's own line is crossed
    have r0 : ∀ a : Fin n, (.inl a.succ : Simple.Step (n + 1) m) = s → (Minimal.cross σ (.hold s) P).ring 0 = P.ring 0 := fun a e => by
      subst e
      by_cases c : Stopped σ P.book (.hold (.inl a.succ) : Line n m)
      · rw [show Minimal.cross σ (.hold (.inl a.succ)) P = held (.hold (.inl a.succ)) P from if_pos c]; exact held_zero _ P
      · rw [show Minimal.cross σ (.hold (.inl a.succ)) P = { P with ring := step σ (.inl a.succ) P.ring } from if_neg c]
        exact step_apply σ (.inl a.succ) P.ring 0 (fun q : (0 : Fin (n + 1)) = a.succ => Fin.succ_ne_zero a q.symm)
    refine ⟨_, stage1 P, _, ?_, _, stage3 (Minimal.cross σ (.hold s) P) (found σ P.ring) (fun a => P.ring a.succ) (goes σ s P) (fun a b => may (Minimal.cross σ (.hold s) P) a b) ?_ ?_ (fun _ _ => rfl) ?_, _, stage4 _ _ _, rfl⟩
    · -- the bars may be told anew where nothing is written by them
      have e : (mid σ (Minimal.cross σ (.hold s) P) (only s) (found σ P.ring) (fun a => P.ring a.succ) false (goes σ s P) (may (Minimal.cross σ (.hold s) P)) : Mk n m → Bool) =
          mid σ (Minimal.cross σ (.hold s) P) (only s) (found σ P.ring) (fun a => P.ring a.succ) false (goes σ s P) (may P) := by
        funext μ; cases μ with
        | put a b x =>
          show (if only s (.inl a.succ) then _ else _) = if only s (.inl a.succ) then _ else _
          split_ifs with q
          · rw [may, may, bk, r0 a (only_yes.1 q)]
          · rfl
        | _ => rfl
      rw [e]; exact stage2 P
    · intro go a k e
      have c : ¬ Stopped σ P.book (.hold s : Line n m) := by simpa [goes] using go
      rw [show Minimal.cross σ (.hold s) P = { P with ring := step σ s P.ring } from if_neg c]
      exact (step_is σ s P.ring a).1 k e
    · intro go
      obtain ⟨o, ho, q⟩ : Stopped σ P.book (.hold s : Line n m) := by simpa [goes] using go
      exact ⟨o, by rw [bk]; exact ho, (mem_stops σ s o).2 q⟩
    · intro a b e f
      rw [may, bk, r0 a e] at f
      have r : recs P.book a ≠ (false, false) := fun r => by rw [r, none_free] at f; exact Bool.false_ne_true f
      rw [show Minimal.cross σ (.hold s) P = held (.hold s) P from if_pos (e ▸ (stopped_own (σ := σ) P a).2 r), held_own P a e r, f, Bool.xor_true]

theorem Through.one {Ls : List (Lines n m)} : ∀ {z z' z''}, Through σ Ls z z' → Through σ Ls z z'' → z' = z'' := by
  induction Ls with
  | nil => rintro z z' z'' rfl rfl; rfl
  | cons L Ls ih => rintro z z' z'' ⟨a, h1, h2⟩ ⟨b, h1', h2'⟩; obtain rfl := h1.one h1'; exact ih h2 h2'

theorem Through.after {Ls Ls' : List (Lines n m)} : ∀ {z z' z''}, Through σ Ls z z' → Through σ Ls' z' z'' → Through σ (Ls ++ Ls') z z'' := by
  induction Ls with
  | nil => rintro z z' z'' rfl h; exact h
  | cons L Ls ih => rintro z z' z'' ⟨a, h1, h2⟩ h; exact ⟨a, h1, ih h2 h⟩

/-- **2. And so does any run of lines,** and it comes to no other place -/
theorem any_run (w : List (Line n m)) : ∀ (P : Page n) (z : Mk n m → Bool), Through σ (w.flatMap stages) (rest σ P) z ↔ z = rest σ (run σ w P) := by
  have go : ∀ P : Page n, Through σ (w.flatMap stages) (rest σ P) (rest σ (run σ w P)) := by
    induction w with
    | nil => exact fun P => rfl
    | cons ℓ w ih => exact fun P => (crossing σ ℓ P).after σ (ih _)
  exact fun P z => ⟨fun h => h.one σ (go P), fun e => e ▸ go P⟩

/-- **3. The pages of the model are the ways that the marks can stand still.** With every line at rest, nothing would be redrawn otherwise exactly when the marks are the drawing of some rings and some book -/
theorem at_rest_exactly (z : Mk n m → Bool) : redrawn σ atRest z = z ↔ ∃ P : Page n, z = rest σ P := by
  constructor
  · intro e
    have at_ := fun μ => congrFun e μ
    let P : Page n := ⟨fun a => (z (ring a false false), z (ring a true false)), Finset.univ.filter fun o => z (book o) = true⟩
    refine ⟨P, ?_⟩
    have g : ∀ a k, z (gate a k) = true := fun a k => (at_ (gate a k)).symm
    have w : ∀ a k b s, z (write a k b s) = false := fun a k b s => by rw [← at_]; show Mark.cross (z (gate a k) :: _) = _; rw [g]; rfl
    have pt : ∀ a b s, z (put a b s) = false := fun a b s => by rw [← at_]; show Mark.cross [z (gate a.succ none), _, _] = _; rw [g]; rfl
    have r1 : ∀ a b, z (ring a b true) = !z (ring a b false) := fun a b => by
      conv_lhs => rw [← at_]
      rw [ring_is, not_written (fun k => w a k b true) fun c _ => pt c b true]; simp [Mark.cross]
    have rg : ∀ a b s, z (ring a b s) = xor (side b (P.ring a)) s := fun a b s => by
      cases s
      · cases b <;> simp [P, side]
      · rw [r1]; cases b <;> simp [P, side]
    have two := (by decide : ∀ f : Bool → Bool, ∀ v : Bool, (∀ s, f s = Mark.cross [f (!s), !xor v s]) → ∀ s, f s = xor v s)
    have lk : ∀ a k b s, z (look a k b s) = !xor (side b (found σ P.ring a k)) s := fun a k b s => by
      rw [← at_]; show Mark.cross [false, z (seen σ a k b s)] = _; rw [seen_is σ P.ring z rg]; simp [Mark.cross]
    have kp : ∀ a k b s, z (keep a k b s) = xor (side b (found σ P.ring a k)) s := fun a k b =>
      two (fun s => z (keep a k b s)) _ fun s => by rw [← lk]; exact (at_ (keep a k b s)).symm
    have hf : ∀ a b s, z (half a b s) = xor (side b (P.ring a.succ)) s := fun a b s => by
      rw [← at_]; show Mark.cross [false, z (ring a.succ b (!s))] = _; rw [rg, other_side]; simp [Mark.cross]
    have mi : ∀ a b s, z (mind a b s) = xor (!side b (P.ring a.succ)) s := fun a b =>
      two (fun s => z (mind a b s)) _ fun s => by rw [not_side, Bool.not_not, ← hf]; exact (at_ (mind a b s)).symm
    have tl : ∀ o i j, z (tell o i j) = rest σ P (tell o i j) := fun o i j => by rw [← at_]; show Mark.cross [_, _, _] = _; rw [rg, rg, rg, tell_is]; rfl
    have go : ∀ o, z (gateOf o) = true := fun o => (at_ (gateOf o)).symm
    have eo : ∀ o, z (enter o) = false := fun o => by rw [← at_]; show Mark.cross (z (gateOf o) :: _) = _; rw [go]; rfl
    have bk : ∀ o, z (book o) = decide (o ∈ P.book) := fun o => by simp [P]
    have bk' : ∀ o, z (book' o) = !decide (o ∈ P.book) := fun o => by rw [← bk, ← at_]; show Mark.cross [z (book o), z (enter o)] = _; rw [eo]; simp [Mark.cross]
    have pk : ∀ a c i j, z (pick a c i j) = picked (recs P.book a) (P.ring 0) c i j := fun a c i j => by
      rw [← at_]; show Mark.cross [_, _, _, _] = _; rw [bk', bk, rg, rg, ← recs_side, ← recs_side, pick_is]
    funext μ
    cases μ with
    | ring a b s => exact rg a b s
    | look a k b s => exact lk a k b s
    | keep a k b s => exact kp a k b s
    | gate a k => exact g a k
    | write a k b s => exact w a k b s
    | half a b s => exact hf a b s
    | mind a b s => exact mi a b s
    | put a b s => exact pt a b s
    | pick a c i j => exact pk a c i j
    | bar a b => rw [← at_]; show Mark.cross ((picks b).map _) = _; simp only [pk]; exact bar_is _ _ _
    | tell o i j => exact tl o i j
    | gateOf o => exact go o
    | enter o => exact eo o
    | book' o => exact bk' o
    | book o => exact bk o
  · rintro ⟨P, rfl⟩
    have st := all_stand (σ := σ) (L := atRest) ⟨rfl, rfl⟩ (all_together _ (rest σ P)) P (fun _ _ => rfl) 1
    funext μ
    cases μ with
    | gateOf o => rfl
    | enter o => rfl
    | book' o => show Mark.cross [decide (o ∈ P.book), false] = _; simp [Mark.cross, rest]
    | book o => show Mark.cross [!decide (o ∈ P.book)] = _; simp [Mark.cross, rest]
    | pick a c i j => show Mark.cross [!decide _, decide _, xor _ i, xor _ j] = _; rw [← recs_side, ← recs_side, pick_is]; rfl
    | bar a b => exact bar_is _ _ _
    | ring a b s => exact st (ring a b s) trivial
    | look a k b s => exact st (look a k b s) trivial
    | keep a k b s => exact st (keep a k b s) trivial
    | gate a k => exact st (gate a k) trivial
    | write a k b s => exact st (write a k b s) trivial
    | half a b s => exact st (half a b s) trivial
    | mind a b s => exact st (mind a b s) trivial
    | put a b s => exact st (put a b s) trivial
    | tell o i j => exact st (tell o i j) trivial

/-- **4. No two pages of the model are drawn alike,** and the records that stand are the marks `book` that stand -/
theorem told_by_its_marks (P Q : Page n) (h : (rest σ P : Mk n m → Bool) = rest σ Q) : P = Q := by
  refine Page.ext (funext fun a => Prod.ext ?_ ?_) (Finset.ext fun o => ?_)
  · simpa [rest, side] using congrFun h (ring a false false)
  · simpa [rest, side] using congrFun h (ring a true false)
  · simpa [rest] using congrFun h (book o)

theorem the_bill (P : Page n) : (Finset.univ.filter fun o => (rest σ P : Mk n m → Bool) (book o) = true).card = P.book.card := by
  congr 1; ext o; simp [rest]

/-- **5. With one record the ring goes to and fro.** Say that just one of its outputs is recorded, `k`. Cross its own line once, and in marks it comes to another page, where output `k` shows what it showed and the other output is turned over. Cross it once more, and the marks are as they were -/
theorem to_and_fro (P : Page n) (a : Fin n) (k : Bool) (h1 : (a, k) ∈ P.book) (h2 : (a, !k) ∉ P.book) :
    ∃ Q : Page n, Q.book = P.book ∧ Q.shows (a, k) = P.shows (a, k) ∧ Q.shows (a, !k) = !P.shows (a, !k) ∧ (∀ b, b ≠ a → Q.reads b = P.reads b) ∧
      Through σ (stages (.hold (.inl a.succ))) (rest σ P) (rest σ Q) ∧ Through σ (stages (.hold (.inl a.succ))) (rest σ Q) (rest σ P) := by
  have r : recs P.book a ≠ (false, false) := fun r => by have := recs_side P.book a k; rw [r] at this; cases k <;> simp_all [side]
  have st := (stopped_own (σ := σ) P a).2 r
  have o1 := own_line σ a P
  have sh : ∀ b, (Minimal.cross σ (.hold (.inl a.succ)) P).shows (a, b) = side b (ownStep (recs P.book a) (P.reads a)) := fun b => by
    show side b ((Minimal.cross σ (.hold (.inl a.succ)) P).reads a) = _; rw [o1.2, Function.update_self]
  have rr : recs P.book a = (!k, k) := by cases k <;> simp_all [recs]
  refine ⟨Minimal.cross σ (.hold (.inl a.succ)) P, o1.1, ?_, ?_, fun b hb => by rw [o1.2, Function.update_of_ne hb], crossing σ _ P, ?_⟩
  · rw [sh, rr]; cases k <;> rfl
  · rw [sh, rr]; cases k <;> rfl
  · have back : Minimal.cross σ (.hold (.inl a.succ)) (Minimal.cross σ (.hold (.inl a.succ)) P) = P := by
      rw [show Minimal.cross σ (.hold (.inl a.succ)) P = held (.hold (.inl a.succ)) P from if_pos st,
        show Minimal.cross σ (.hold (.inl a.succ)) (held (.hold (.inl a.succ)) P) = held (.hold (.inl a.succ)) (held (.hold (.inl a.succ)) P) from if_pos (by rw [held_book]; exact st), held_twice]
    have := crossing σ (.hold (.inl a.succ)) (Minimal.cross σ (.hold (.inl a.succ)) P); rwa [back] at this

end Minimal.Marks
#print axioms Minimal.Marks.crossing
#print axioms Minimal.Marks.any_run
#print axioms Minimal.Marks.at_rest_exactly
#print axioms Minimal.Marks.told_by_its_marks
#print axioms Minimal.Marks.the_bill
#print axioms Minimal.Marks.to_and_fro
