/-
name: APFSib_for_any_number_of_rings_each_what_two_hold_leaves_no_ring_a_side_exactly_when_it_is_every_sum_of_their_turns_or_every_difference_and_any_of_five_says_the_sum
title: For any number of rings each, what two hold leaves no ring a side exactly when it is every sum of their turns or every difference, and any of five says the sum
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 from the word "joint", attacked and made firm, Closet 4c5bd80aa, 23 December 2026, on the author's word to him of 08:25, "can we strengthen sibs argument? this needs to be
 bulletproof"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 What is held is the whole profile of a reading of any kind: what it gives after every run of the two (`held`). Nothing is asked to add.
 1. every_step_goes_with_it: so what a step does to what is held is fixed by what is held.
 2. it_is_B06s_joint: a reading that meets `IsJoint` is joint in the form `JointByTheTie`, with every yes or no about how far any one ring has turned as a member.
 3. the_fork, joint_exactly_when: it meets `IsJoint` exactly when it is every sum of a turn of the one and a turn of the other, or every difference, with one answer for all pairs of rings.
 4. any_one_decides, changing_over_decides, two_and_not_the_rings_of_one: it is the sum exactly when it does not stand still after both have stepped; when what changes on one run changes on every run; when it has
    one own step; when changing the two over is a hold of it; and when it is not read as the rings of one occupant side by side.
 5. it_is_the_one_context, P10_for_any_rings: then two pairs are held alike exactly when they are one reading of the one context of all their pairs of rings, and a turn of either leaves the two holding the same.
 6. the_sum_exactly_when: of turned rings, the premises ask what P10 asks, no less and no more.
 7. Controls: one_yes_or_no_is_not_enough, the_difference_is_the_sum_in_the_mirror, three_cannot_all_be_differences, they_can_be_met.
note: That two occupants at one place hold what is joint in B06's sense, that what they hold is an object in B01's sense, that each keeps how its own rings stand to one another, that a ring turned right over is told,
 and any one of the five are premises. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoOccupantsWithAnyNumberOfRingsHoldAsTheWholeProfileOfAReading
import Theorems.Thm_APFSib_the_four_rings_of_one_context_held_as_pairs_of_its_two_members_read_pairOf_and_a_step_of_either_is_the_one_quarter_turn_of_whatever_joint_it_reads
import Theorems.Thm_APFSib_what_the_fold_leaves_out_of_a_raw_joint_is_what_is_as_it_was_after_both_step_and_if_what_two_hold_re_enters_then_a_turn_of_either_is_the_same
import Definitions.Def_APFSib_AFamilyOfReadingsOfTwoRingsReadAsANumberAndOneOfFourRingsReadAsAJointOfTwo
import Definitions.Def_APFSib_BothOfTwoStepRawJointsSideBySideAndAReadingThatReEntersWhenBothStep

set_option autoImplicit false

namespace APFSib.TheForkOnAnyRings

open APFPaper1.RecordOccupant

variable {m n : ℕ} {X : Type*}

/-- So what a step does to what is held is fixed by what is held. This was line 2 of Sib 666. Here it is a theorem. -/
theorem every_step_goes_with_it (r : Turns m n → X) {x y : Turns m n} (h : held r x = held r y) (z : Turns m n) :
    held r (x + z) = held r (y + z) := by
  funext w
  have := congrFun h (z + w)
  simpa [held, add_assoc] using this

/-- **1. The typing is the tree's.** Every distinction of a ring by itself has no side exactly when every turn of that ring is
open. -/
theorem no_side_is_every_turn_open (r : Turns m n → X) (x : Turns m n) (i : Fin m) :
    (∀ d : ZMod 4 → Bool, (∃ s t, d s ≠ d t) → NoSide (ofRing (n := n) i) (fun w y => heldAs w r y) {held r x} d) ↔
      ∀ t, ∃ y : Turns m n, held r y = held r x ∧ y.1 i = t := by
  constructor
  · intro h t
    obtain ⟨⟨y, hy, e⟩, _⟩ := h (fun s => decide (s = t)) ⟨t, t + 1, by revert t; decide⟩
    exact ⟨y, hy _ (Finset.mem_singleton_self _), by simpa [ofRing] using e⟩
  · rintro h d ⟨s, t, e⟩
    have go : ∀ s, ∃ y ∈ allowed (fun w y => heldAs w r y) {held r x}, ofRing (n := n) i d y = d s := by
      intro s
      obtain ⟨y, hy, q⟩ := h s
      exact ⟨y, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact hy, by rw [ofRing, q]⟩
    obtain ⟨y, hy, ey⟩ := go s
    obtain ⟨z, hz, ez⟩ := go t
    cases hs : d s <;> cases ht : d t
    · exact absurd (hs.trans ht.symm) e
    · exact ⟨⟨z, hz, ez.trans ht⟩, ⟨y, hy, ey.trans hs⟩⟩
    · exact ⟨⟨y, hy, ey.trans hs⟩, ⟨z, hz, ez.trans ht⟩⟩
    · exact absurd (hs.trans ht.symm) e

section

variable (r : Turns m n → X)

theorem shift {x y : Turns m n} : held r x = held r y ↔ held r (x - y) = held r 0 := by
  constructor
  · intro h; simpa [sub_eq_add_neg] using every_step_goes_with_it r h (-y)
  · intro h; simpa using every_step_goes_with_it r h y

theorem add0 {x y : Turns m n} (hx : held r x = held r 0) (hy : held r y = held r 0) : held r (x + y) = held r 0 := by
  have := every_step_goes_with_it r hx y; rw [zero_add] at this; exact this.trans hy

theorem neg0 {x : Turns m n} (hx : held r x = held r 0) : held r (-x) = held r 0 := by
  have := every_step_goes_with_it r hx (-x); rw [add_neg_cancel, zero_add] at this; exact this.symm

theorem told0 (h : IsJoint r) : held r ((one₁ : Turns m n) + one₁) ≠ held r 0 := by
  intro e
  obtain ⟨x, hx⟩ := h.told
  refine hx ?_
  have := every_step_goes_with_it r e x
  rwa [zero_add, add_comm] at this

end

theorem four (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

/-- **2. The fork, for any number of rings each.** What two occupants hold together is every sum of a turn of the one and a turn of
the other, or every difference. One answer serves for all the pairs of rings, and nothing else is held. -/
theorem the_fork [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) : IsSum r ∨ IsDifference r := by
  have i₀ : Fin m := 0
  have j₀ : Fin n := 0
  -- what goes with one step of the first
  obtain ⟨y, hy, y1⟩ := (no_side_is_every_turn_open r 0 i₀).1 (fun d hd => h.noSide 0 i₀ d hd) 1
  have a1 : ∀ i, y.1 i = 1 := fun i => by
    have := h.keeps₁ _ _ hy i i₀; rw [y1] at this; simpa [sub_eq_zero] using this
  have a2 : ∀ j, y.2 j = y.2 j₀ := fun j => by
    have := h.keeps₂ _ _ hy j j₀; simpa [sub_eq_zero] using this
  set s := y.2 j₀ with hs
  have ey : y = (fun _ => 1, fun _ => s) := Prod.ext (funext a1) (funext a2)
  have t0 := told0 r h
  have y2 := add0 r hy hy
  have s13 : s = 1 ∨ s = 3 := by
    rcases four s with q | q | q | q
    · exact absurd (by rw [ey, q] at y2; exact y2) t0
    · exact Or.inl q
    · refine absurd ?_ t0
      have : y + y = (one₁ : Turns m n) + one₁ := by
        rw [ey, q]; exact Prod.ext rfl (funext fun _ => by show (2 : ZMod 4) + 2 = 0 + 0; decide)
      rwa [this] at y2
    · exact Or.inr q
  have ss : s + s = 2 := by rcases s13 with q | q <;> rw [q] <;> decide
  -- nothing of the second alone is hidden
  have alone : ∀ q : ZMod 4, held r ((0, fun _ => q) : Turns m n) = held r 0 → q = 0 := by
    intro q hq
    by_contra ne
    have two : held r ((0, fun _ => 2) : Turns m n) = held r 0 := by
      rcases four q with e | e | e | e
      · exact absurd e ne
      · have := add0 r hq hq
        rw [e] at this; exact this
      · rw [e] at hq; exact hq
      · have := add0 r hq hq
        rw [e] at this; exact this
    refine t0 ?_
    have := add0 r y2 two
    have e : y + y + ((0, fun _ => 2) : Turns m n) = one₁ + one₁ := by
      rw [ey]
      refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
      · show (1 : ZMod 4) + 1 + 0 = 1 + 1; decide
      · show s + s + 2 = 0 + 0; rw [ss]; decide
    rwa [e] at this
  -- every run of `y`
  have many : ∀ t : ZMod 4, held r ((fun _ => t, fun _ => t * s) : Turns m n) = held r 0 := by
    intro t
    have y3 := add0 r y2 hy
    rcases four t with e | e | e | e <;> rw [e]
    · have : ((fun _ => 0, fun _ => 0 * s) : Turns m n) = 0 := Prod.ext rfl (funext fun _ => zero_mul s)
      rw [this]
    · have : ((fun _ => 1, fun _ => 1 * s) : Turns m n) = y := by rw [ey]; exact Prod.ext rfl (funext fun _ => one_mul s)
      rw [this]; exact hy
    · have : ((fun _ => 2, fun _ => 2 * s) : Turns m n) = y + y := by
        rw [ey]; exact Prod.ext rfl (funext fun _ => two_mul s)
      rw [this]; exact y2
    · have : ((fun _ => 3, fun _ => 3 * s) : Turns m n) = y + y + y := by
        rw [ey]; refine Prod.ext rfl (funext fun _ => ?_)
        show 3 * s = s + s + s; ring
      rw [this]; exact y3
  have key : ∀ x y : Turns m n, held r x = held r y ↔ ∀ i j, (x.2 j - y.2 j) = (x.1 i - y.1 i) * s := by
    intro x y
    rw [shift r]
    constructor
    · intro e i j
      set t := x.1 i - y.1 i with ht
      have c1 : ∀ i', (x - y).1 i' = t := fun i' => by
        have := h.keeps₁ _ _ e i' i
        simpa [sub_eq_zero, ht] using this
      have c2 : ∀ j', (x - y).2 j' = x.2 j - y.2 j := fun j' => by
        have := h.keeps₂ _ _ e j' j
        simpa [sub_eq_zero] using this
      have z := add0 r e (neg0 r (many t))
      have e2 : x - y + -((fun _ => t, fun _ => t * s) : Turns m n) = (0, fun _ => x.2 j - y.2 j - t * s) := by
        refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
        · show (x - y).1 i' + -t = 0; rw [c1]; ring
        · show (x - y).2 j' + -(t * s) = _; rw [c2]; ring
      rw [e2] at z
      exact sub_eq_zero.1 (alone _ z)
    · intro e
      have : x - y = ((fun _ => x.1 i₀ - y.1 i₀, fun _ => (x.1 i₀ - y.1 i₀) * s) : Turns m n) := by
        refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
        · show x.1 i' - y.1 i' = x.1 i₀ - y.1 i₀
          have p := e i' j₀
          have q := e i₀ j₀
          have u : (x.1 i' - y.1 i') * s = (x.1 i₀ - y.1 i₀) * s := p.symm.trans q
          have ssq : s * s = 1 := by rcases s13 with w | w <;> rw [w] <;> decide
          calc _ = (x.1 i' - y.1 i') * s * s := by rw [mul_assoc, ssq, mul_one]
            _ = (x.1 i₀ - y.1 i₀) * s * s := by rw [u]
            _ = _ := by rw [mul_assoc, ssq, mul_one]
        · exact e i₀ j'
      rw [this]; exact many _
  rcases s13 with q | q
  · right
    intro x y
    rw [key x y]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    rw [q, mul_one]
    constructor <;> intro e
    · linear_combination -e
    · linear_combination -e
  · left
    intro x y
    rw [key x y]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have three : (3 : ZMod 4) = -1 := by decide
    rw [q, three]
    constructor <;> intro e
    · linear_combination e
    · linear_combination e

theorem not_both [NeZero m] [NeZero n] (r : Turns m n → X) (s : IsSum r) (d : IsDifference r) : False := by
  have e : held r ((one₁ : Turns m n) + one₂) = held r 0 := (d _ _).2 fun i j => by
    show (1 : ZMod 4) + 0 - (0 + 1) = 0 - 0; decide
  have := (s _ _).1 e 0 0
  revert this; show ¬ (1 : ZMod 4) + 0 + (0 + 1) = 0 + 0; decide

/-- **3. The difference is exactly what stands still when both have stepped.** It is what a record reads, for a record does not see
the common knock (row 4044). -/
theorem the_difference_stands_still [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    IsDifference r ↔ StandsStill r := by
  constructor
  · intro d x
    refine (d _ _).2 fun i j => ?_
    show x.1 i + 1 + 0 - (x.2 j + 0 + 1) = _; ring
  · intro q
    refine (the_fork r h).resolve_left fun s => ?_
    have := (s _ _).1 (q 0) 0 0
    revert this; show ¬ (0 : ZMod 4) + 1 + 0 + (0 + 0 + 1) = 0 + 0; decide

/-- **4. Any one of these decides for the sum, and the difference fails them all.** A fourth, changing over, is next. -/
theorem any_one_decides [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    (IsSum r ↔ ¬ StandsStill r) ∧ (IsSum r ↔ ChangesOnEveryRun r) ∧ (IsSum r ↔ OneOwnStep r) := by
  have two := told0 r h
  refine ⟨⟨fun s q => not_both r s ((the_difference_stands_still r h).2 q),
    fun q => (the_fork r h).resolve_right fun d => q ((the_difference_stands_still r h).1 d)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro s d told ⟨w', k, hk⟩ w _ _
    refine ⟨k, fun e => hk ?_⟩
    rw [← e]
    refine told _ _ ((s _ _).2 fun i j => ?_)
    have : ∀ (w : ℕ → Bool) k, (after w k : Turns m n).1 i + (after w k : Turns m n).2 j = k := by
      intro w k
      induction k with
      | zero => show (0 : ZMod 4) + 0 = _; simp
      | succ k ih =>
          show ((after w k + if w k then one₁ else one₂ : Turns m n)).1 i + ((after w k + if w k then one₁ else one₂ : Turns m n)).2 j = _
          push_cast; rw [← ih]
          cases w k
          · show (after w k : Turns m n).1 i + 0 + ((after w k : Turns m n).2 j + 1) = _; ring
          · show (after w k : Turns m n).1 i + 1 + ((after w k : Turns m n).2 j + 0) = _; ring
    rw [this, this]
  · intro c
    refine (the_fork r h).resolve_right fun d => ?_
    let w : ℕ → Bool := fun k => k % 2 == 0
    have walk : ∀ k, (∀ i j, (after w k : Turns m n).1 i - (after w k : Turns m n).2 j = if k % 2 = 0 then 0 else 1) := by
      intro k
      induction k with
      | zero => intro i j; show (0 : ZMod 4) - 0 = _; simp
      | succ k ih =>
          intro i j
          have q := ih i j
          rcases Nat.mod_two_eq_zero_or_one k with e | e
          · have e' : (k + 1) % 2 = 1 := by omega
            have hw : w k = true := by simp [w, e]
            rw [e'] ; rw [e] at q
            show ((after w k + if w k then one₁ else one₂ : Turns m n)).1 i - ((after w k + if w k then one₁ else one₂ : Turns m n)).2 j = _
            rw [hw]
            show (after w k : Turns m n).1 i + 1 - ((after w k : Turns m n).2 j + 0) = _
            simp at q ⊢; linear_combination q
          · have e' : (k + 1) % 2 = 0 := by omega
            have hw : w k = false := by simp [w, e]
            rw [e'] ; rw [e] at q
            show ((after w k + if w k then one₁ else one₂ : Turns m n)).1 i - ((after w k + if w k then one₁ else one₂ : Turns m n)).2 j = _
            rw [hw]
            show (after w k : Turns m n).1 i + 0 - ((after w k : Turns m n).2 j + 1) = _
            simp at q ⊢; linear_combination q
    -- one of its two outputs
    let q : ZMod 4 → Bool := fun a => decide (a = 2 ∨ a = 3)
    obtain ⟨k, hk⟩ := c (fun x => q (x.1 0 - x.2 0)) (fun x y e => by show q _ = q _; rw [(d _ _).1 e 0 0])
      ⟨fun _ => true, 2, by show q (0 + 1 + 1 - (0 + 0 + 0)) ≠ q (0 - 0); decide⟩
      w (fun N => ⟨2 * N, by omega, by simp [w]⟩) (fun N => ⟨2 * N + 1, by omega, by simp [w]⟩)
    refine hk ?_
    show q _ = q (0 - 0)
    rw [walk k]
    split <;> decide
  · intro s
    classical
    refine ⟨fun f => if e : ∃ x, held r x = f then held r (e.choose + one₁) else f, Or.inl fun x => ?_, Or.inl fun x => ?_⟩
    · have e : ∃ y, held r y = held r x := ⟨x, rfl⟩
      beta_reduce; rw [dif_pos e]; exact (every_step_goes_with_it r e.choose_spec one₁).symm
    · have e : ∃ y, held r y = held r x := ⟨x, rfl⟩
      beta_reduce; rw [dif_pos e, every_step_goes_with_it r e.choose_spec one₁]
      refine (s _ _).2 fun i j => ?_
      show x.1 i + 0 + (x.2 j + 1) = x.1 i + 1 + (x.2 j + 0); ring
  · rintro ⟨K, a, b⟩
    refine (the_fork r h).resolve_right fun d => ?_
    have na : ¬ ∀ x, held r (x + one₁) = held r x := fun e => two (by rw [e, ← zero_add one₁, e])
    have nb : ¬ ∀ x, held r (x + one₂) = held r x := fun e => by
      have := (d _ _).1 (e 0) 0 0
      revert this; show ¬ (0 : ZMod 4) + 0 - (0 + 1) = 0 - 0; decide
    have := (d _ _).1 (((a.resolve_right na) 0).trans ((b.resolve_right nb) 0).symm) 0 0
    revert this; show ¬ (0 : ZMod 4) + 1 - (0 + 0) = 0 + 0 - (0 + 1); decide

theorem changing_over_decides [NeZero m] (r : Turns m m → X) (h : IsJoint r) : IsSum r ↔ OverIsAHold r := by
  constructor
  · intro s
    classical
    -- changed over, two states held alike are held alike
    have swap : ∀ {x y : Turns m m}, held r x = held r y → held r (x.2, x.1) = held r (y.2, y.1) := fun {x y} e =>
      (s _ _).2 fun i j => by
        have := (s _ _).1 e j i
        show x.2 i + x.1 j = y.2 i + y.1 j; rw [add_comm, this, add_comm]
    let P : (Turns m m → X) → (Turns m m → X) := fun f => if e : ∃ x, held r x = f then held r (e.choose.2, e.choose.1) else f
    have hP : ∀ x, P (held r x) = held r (x.2, x.1) := fun x => by
      have e : ∃ y, held r y = held r x := ⟨x, rfl⟩
      show (if e : ∃ y, held r y = held r x then held r (e.choose.2, e.choose.1) else held r x) = _
      rw [dif_pos e]; exact swap e.choose_spec
    refine ⟨P, fun x y e => ?_, fun x => (hP x).symm⟩
    rw [hP] at e ⊢
    rw [← every_step_goes_with_it r e one₁]
    refine (s _ _).2 fun i j => ?_
    show x.2 i + 0 + (x.1 j + 1) = x.2 i + 1 + (x.1 j + 0); ring
  · rintro ⟨P, goes, hP⟩
    refine (the_fork r h).resolve_right fun d => ?_
    have a1 : P (held r 0) = held r 0 := (hP 0).symm
    have a2 := goes _ _ a1
    rw [zero_add, ← hP] at a2
    have := (d _ _).1 a2 0 0
    revert this; show ¬ (0 : ZMod 4) - 1 = 1 - 0; decide

/-- **5. And three cannot all be differences.** Let what three hold be left alone by the step of any two of them together, the third
resting. Then no one of them turned right over is told. -/
theorem three_cannot_all_be_differences (r : ZMod 4 × ZMod 4 × ZMod 4 → X)
    (h12 : ∀ x, (fun z => r (x + (1, 1, 0) + z)) = fun z => r (x + z)) (h23 : ∀ x, (fun z => r (x + (0, 1, 1) + z)) = fun z => r (x + z))
    (h13 : ∀ x, (fun z => r (x + (1, 0, 1) + z)) = fun z => r (x + z)) (x : ZMod 4 × ZMod 4 × ZMod 4) :
    (fun z => r (x + (0, 2, 0) + z)) = fun z => r (x + z) := by
  have a := h12 x
  have b := h23 (x + (1, 1, 0))
  have c := h13 (x + (0, 2, 0))
  have e : x + (0, 2, 0) + (1, 0, 1) = x + (1, 1, 0) + (0, 1, 1) := by
    rw [add_assoc, add_assoc]; congr 1
  rw [e] at c
  exact c.symm.trans (b.trans a)

section

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K4OnTheOccupant APFSib.OneContextIsP10

open APFPaper6.TurnRule3 (Num4)

open APFPaper6.TwoWays (Joint2 pairOf cmul jquarter quarter)

theorem alike_iff (a a' b b' c c' d d' : Bool) :
    ph a a' * ph b b' = ph c c' * ph d d' ↔ turnOf a a' + turnOf b b' = turnOf c c' + turnOf d d' := by
  have one : (1 : ℂ) ≠ Complex.I := fun e => by have := congrArg Complex.re e; simp at this
  have neg : (1 : ℂ) ≠ -Complex.I := fun e => by have := congrArg Complex.re e; simp at this
  have two : (1 : ℂ) ≠ -1 := by norm_num
  have ii : Complex.I ≠ -Complex.I := fun e => by have := congrArg Complex.im e; simp at this; norm_num at this
  have m1 : (-1 : ℂ) ≠ Complex.I := fun e => by have := congrArg Complex.re e; simp at this
  have m2 : (-1 : ℂ) ≠ -Complex.I := fun e => by have := congrArg Complex.re e; simp at this
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> cases d <;> cases d' <;>
    simp [ph, turnOf, one, neg, two, ii, m1, m2, one.symm, neg.symm, two.symm, ii.symm, m1.symm, m2.symm] <;> decide

/-- **6. Two pairs are held alike exactly when they are one reading of the one context** whose rings are the pairs of rings, one from
each (row 4273). So the four rings of a pair of two are a result, and not a premise. -/
theorem it_is_the_one_context (r : Turns m n → X) (s : IsSum r) (a a' : Outs m) (b b' : Outs n) :
    held r (turnsOf a, turnsOf b) = held r (turnsOf a', turnsOf b') ↔ across a b = across a' b' := by
  rw [s]
  constructor
  · intro h
    refine alike_ring_by_ring fun i j => ?_
    rw [a_pair_reads_the_product, a_pair_reads_the_product]
    exact (alike_iff _ _ _ _ _ _ _ _).2 (h i j)
  · intro h i j
    have := congrArg (fun q => phases q (ringAt (i, j))) h
    simp only [a_pair_reads_the_product] at this
    exact (alike_iff _ _ _ _ _ _ _ _).1 this

/-- a family of pairs side by side reads, on each ring of that context, the sum of its members' products. Each pair is drawn once. -/
theorem families_add (L : List (Outs m × Outs n)) (i : Fin m) (j : Fin n) :
    famNum (L.map fun p => across p.1 p.2) (ringAt (i, j)) = (L.map fun p => phases p.1 i * phases p.2 j).sum := by
  induction L with
  | nil => simp [famNum]
  | cons p L ih => rw [List.map_cons, famNum_cons, Pi.add_apply, a_pair_reads_the_product, ih, List.map_cons, List.sum_cons]

/-- **7. P10, from B01, B06's "joint", and any one of the three.** Two occupants with any number of rings each:
* two pairs are held alike exactly when they are one reading of the one context of all their pairs of rings;
* a turn of all that is the one's, and a turn of all that is the other's, leave them holding the same;
* in that context either is the one knock of every ring;
* with two rings each it reads `pairOf` of their two numbers, and a turn of either is its one quarter turn.
The first two lines use the premises. The other three are facts of the one context, on the tree since the 22nd, and need none of them. -/
theorem P10_for_any_rings [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r)
    (d : ¬ StandsStill r ∨ ChangesOnEveryRun r ∨ OneOwnStep r) :
    (∀ (a a' : Outs m) (b b' : Outs n),
      held r (turnsOf a, turnsOf b) = held r (turnsOf a', turnsOf b') ↔ across a b = across a' b') ∧
    (∀ x, held r (x + one₁) = held r (x + one₂)) ∧
    (firsts n (everyRing m) = everyRing (m * n) ∧ seconds m (everyRing n) = everyRing (m * n)) ∧
    (∀ (F G : List (Outs 2)) (x y : Num4), Reads F x → Reads G y → ReadsJoint (pairs F G) (pairOf x y)) ∧
    (∀ (Q : List (Outs (2 * 2))) (J : Joint2), ReadsJoint Q J →
      ReadsJoint (done (firsts 2 (everyRing 2)) Q) (jquarter J) ∧ ReadsJoint (done (seconds 2 (everyRing 2)) Q) (jquarter J)) := by
  obtain ⟨p, q, o⟩ := any_one_decides r h
  have s : IsSum r := by rcases d with e | e | e; exacts [p.2 e, q.2 e, o.2 e]
  refine ⟨it_is_the_one_context r s, fun x => (s _ _).2 fun i j => ?_, one_knock_of_either_is_one_knock_of_the_context,
    the_context_reads_pairOf, fun Q J e => (a_step_of_either_is_the_one_step Q J e).2⟩
  show x.1 i + 1 + (x.2 j + 0) = x.1 i + 0 + (x.2 j + 1); ring

end

/-- The sum and the difference both meet every premise. -/
theorem of_sum [NeZero m] [NeZero n] (r : Turns m n → X) (s : IsSum r) : IsJoint r := by
  refine ⟨fun x y e i i' => ?_, fun x y e j j' => ?_, fun x i d hd => ?_, 0, fun e => ?_⟩
  · have := (s _ _).1 e; linear_combination this i 0 - this i' 0
  · have := (s _ _).1 e; linear_combination this 0 j - this 0 j'
  · refine (no_side_is_every_turn_open _ x i).2 (fun t => ?_) d hd
    refine ⟨(fun i' => x.1 i' + (t - x.1 i), fun j => x.2 j - (t - x.1 i)), (s _ _).2 fun i' j => ?_, ?_⟩
    · show x.1 i' + (t - x.1 i) + (x.2 j - (t - x.1 i)) = _; ring
    · show x.1 i + (t - x.1 i) = t; ring
  · have := (s _ _).1 e 0 0
    revert this; show ¬ (0 : ZMod 4) + (1 + 1) + (0 + (0 + 0)) = 0 + 0; decide

theorem of_difference [NeZero m] [NeZero n] (r : Turns m n → X) (s : IsDifference r) : IsJoint r := by
  refine ⟨fun x y e i i' => ?_, fun x y e j j' => ?_, fun x i d hd => ?_, 0, fun e => ?_⟩
  · have := (s _ _).1 e; linear_combination this i 0 - this i' 0
  · have := (s _ _).1 e; linear_combination this 0 j' - this 0 j
  · refine (no_side_is_every_turn_open _ x i).2 (fun t => ?_) d hd
    refine ⟨(fun i' => x.1 i' + (t - x.1 i), fun j => x.2 j + (t - x.1 i)), (s _ _).2 fun i' j => ?_, ?_⟩
    · show x.1 i' + (t - x.1 i) - (x.2 j + (t - x.1 i)) = _; ring
    · show x.1 i + (t - x.1 i) = t; ring
  · have := (s _ _).1 e 0 0
    revert this; show ¬ (0 : ZMod 4) + (1 + 1) - (0 + (0 + 0)) = 0 - 0; decide

/-- **8. Exactly.** What two hold together is joint exactly when it is the sum or the difference. So no other reading, of any kind,
meets the premises, and nothing the two do hold is left out by them. -/
theorem joint_exactly_when [NeZero m] [NeZero n] (r : Turns m n → X) : IsJoint r ↔ IsSum r ∨ IsDifference r :=
  ⟨the_fork r, fun h => h.elim (of_sum r) (of_difference r)⟩

/-- **9. And the sum is exactly what is joint and does not stand still.** So of turned rings the premises
together ask what P10 asks, no less and no more. -/
theorem the_sum_exactly_when [NeZero m] [NeZero n] (r : Turns m n → X) : IsSum r ↔ IsJoint r ∧ ¬ StandsStill r :=
  ⟨fun s => ⟨of_sum r s, (any_one_decides r (of_sum r s)).1.1 s⟩, fun h => (any_one_decides r h.1).1.2 h.2⟩

/-- **10. It was asked of the first alone, and it is so of the second.** Every turn of every ring of the second is open too. -/
theorem so_of_the_second [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) (x : Turns m n) (j : Fin n) (t : ZMod 4) :
    ∃ y : Turns m n, held r y = held r x ∧ y.2 j = t := by
  rcases the_fork r h with s | s
  · refine ⟨(fun i => x.1 i - (t - x.2 j), fun j' => x.2 j' + (t - x.2 j)), (s _ _).2 fun i j' => ?_, ?_⟩
    · show x.1 i - (t - x.2 j) + (x.2 j' + (t - x.2 j)) = _; ring
    · show x.2 j + (t - x.2 j) = t; ring
  · refine ⟨(fun i => x.1 i + (t - x.2 j), fun j' => x.2 j' + (t - x.2 j)), (s _ _).2 fun i j' => ?_, ?_⟩
    · show x.1 i + (t - x.2 j) - (x.2 j' + (t - x.2 j)) = _; ring
    · show x.2 j + (t - x.2 j) = t; ring

theorem justSo_splits (a : ZMod 4) : ∃ s t, justSo a s ≠ justSo a t := ⟨a, a + 1, by revert a; decide⟩

theorem justSo_is {a b : ZMod 4} (h : justSo a b = justSo a a) : b = a := by revert a b; decide

open Classical in
/-- **11. It is the file's own "irreducibly joint".** B06's reading of 27 November names `JointByTheTie` as its form. Take as members
every yes or no about how far any one ring of the two has turned, none left out. Then what the two hold is joint in that form: the
relation is held, and no member has a side. -/
theorem it_is_B06s_joint [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) (x : Turns m n) :
    APFB06.ByTheTie.JointByTheTie member (fun w y => heldAs w r y) {held r x}
      (Finset.univ.filter fun e : (Fin m ⊕ Fin n) × (ZMod 4 → Bool) => ∃ s t, e.2 s ≠ e.2 t)
      (fun y => decide (held r y = held r x)) := by
  have mem : ∀ y, y ∈ allowed (fun w y => heldAs w r y) {held r x} ↔ held r y = held r x := fun y =>
    ⟨fun hy => hy _ (Finset.mem_singleton_self _), fun hy w hw => by rw [Finset.mem_singleton.1 hw]; exact hy⟩
  refine ⟨fun y z e => ?_, ?_, ⟨true, ⟨x, (mem x).2 rfl⟩, fun y hy => decide_eq_true ((mem y).1 hy)⟩, ?_⟩
  · have : y = z := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · exact justSo_is (e (Sum.inl i, justSo (z.1 i)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, justSo_splits _⟩))
      · exact justSo_is (e (Sum.inr j, justSo (z.2 j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, justSo_splits _⟩))
    rw [this]
  · refine ⟨x + (one₁ + one₁), x, ?_⟩
    have : held r (x + (one₁ + one₁)) ≠ held r x := fun e => told0 r h (by
      have := (shift r).1 e; rwa [add_sub_cancel_left] at this)
    simp [this]
  · rintro ⟨i | j, d⟩ he
    · exact h.noSide x i d (Finset.mem_filter.1 he).2
    · obtain ⟨s, t, e⟩ := (Finset.mem_filter.1 he).2
      obtain ⟨y, hy, ys⟩ := so_of_the_second r h x j s
      obtain ⟨z, hz, zt⟩ := so_of_the_second r h x j t
      have ey : member (Sum.inr j, d) y = d s := by show d (y.2 j) = _; rw [ys]
      have ez : member (Sum.inr j, d) z = d t := by show d (z.2 j) = _; rw [zt]
      have e' : d s ≠ d t := e
      cases hs : d s <;> cases ht : d t
      · exact absurd (hs.trans ht.symm) e'
      · exact ⟨⟨z, (mem z).2 hz, ez.trans ht⟩, ⟨y, (mem y).2 hy, ey.trans hs⟩⟩
      · exact ⟨⟨y, (mem y).2 hy, ey.trans hs⟩, ⟨z, (mem z).2 hz, ez.trans ht⟩⟩
      · exact absurd (hs.trans ht.symm) e'

/-- **12. A control, against this seat's own second answer.** One yes or no is not enough to decide. Whether the two together have
taken an even number of steps is told by the sum and by the difference alike, and on every run it re-enters in the tree's own sense. So
the re-entry has to be asked of every yes or no of what they hold. -/
theorem one_yes_or_no_is_not_enough [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    ∃ d : Turns m n → Bool, (∀ x y, held r x = held r y → d x = d y) ∧
      ∀ w, APFSib.Basement.ReEnters (fun k => d (after w k)) := by
  let par : ZMod 4 → Bool := fun a => decide (a = 1 ∨ a = 3)
  have up : ∀ a : ZMod 4, par (a + 1) = !par a := by decide
  have pm : ∀ a b : ZMod 4, par (a + b) = par (a - b) := by decide
  refine ⟨fun x => par (x.1 0 + x.2 0), fun x y e => ?_, fun w k => ?_⟩
  · rcases the_fork r h with s | s
    · show par _ = par _; rw [(s _ _).1 e 0 0]
    · show par _ = par _; rw [pm, pm, (s _ _).1 e 0 0]
  · have cr : ∀ b : Bool, LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal b)) = !b := by decide
    show par _ = LawsOfForm.value (LawsOfForm.Form.cross (LawsOfForm.normal (par _)))
    rw [cr, ← up]
    congr 1
    cases hw : w k
    · show ((after w k + if w k then one₁ else one₂ : Turns m n)).1 0 + ((after w k + if w k then one₁ else one₂ : Turns m n)).2 0 = _
      rw [hw]; show (after w k : Turns m n).1 0 + 0 + ((after w k : Turns m n).2 0 + 1) = _; ring
    · show ((after w k + if w k then one₁ else one₂ : Turns m n)).1 0 + ((after w k + if w k then one₁ else one₂ : Turns m n)).2 0 = _
      rw [hw]; show (after w k : Turns m n).1 0 + 1 + ((after w k : Turns m n).2 0 + 0) = _; ring

/-- **13. The difference is the sum with one of the two in the mirror.** -/
theorem the_difference_is_the_sum_in_the_mirror (r : Turns m n → X) : IsDifference r ↔ IsSum (mirrored r) := by
  have hm : ∀ x y : Turns m n, held (mirrored r) x = held (mirrored r) y ↔ held r (x.1, -x.2) = held r (y.1, -y.2) := by
    intro x y
    have e : ∀ (x z : Turns m n), held (mirrored r) x z = held r (x.1, -x.2) (z.1, -z.2) := fun x z => by
      show r ((x + z).1, -(x + z).2) = r ((x.1, -x.2) + (z.1, -z.2))
      congr 1
      exact Prod.ext rfl (neg_add _ _)
    constructor
    · intro h
      funext z
      have := congrFun h (z.1, -z.2)
      rw [e, e] at this
      simpa using this
    · intro h
      funext z
      rw [e, e, h]
  constructor
  · intro d x y
    rw [hm, d]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    show x.1 i - -x.2 j = y.1 i - -y.2 j ↔ _
    rw [sub_neg_eq_add, sub_neg_eq_add]
  · intro s x y
    have := (hm (x.1, -x.2) (y.1, -y.2)).symm.trans (s _ _)
    simp only [neg_neg] at this
    rw [show held r x = held r y ↔ _ from this]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    show x.1 i + -x.2 j = y.1 i + -y.2 j ↔ _
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]

/-- **14. The difference is what the rings of one occupant have.** So the case of row 4044, two rings of one context read against each
other, is the case of one occupant with both rings, `m + n` of them. With the sum the two make one context as well, and it has `m * n`. -/
theorem the_difference_is_one_occupants_rings [NeZero m] [NeZero n] (r : Turns m n → X) :
    IsDifference r ↔ AsOneOccupantsRings r := by
  have k : ∀ x y : Turns m n, (∀ i j, x.1 i - x.2 j = y.1 i - y.2 j) ↔
      ∀ e e', sideBySide x e - sideBySide x e' = sideBySide y e - sideBySide y e' := by
    intro x y
    constructor
    · rintro h (i | j) (i' | j')
      · show x.1 i - x.1 i' = y.1 i - y.1 i'; linear_combination h i 0 - h i' 0
      · exact h i j'
      · show x.2 j - x.1 i' = y.2 j - y.1 i'; linear_combination -h i' j
      · show x.2 j - x.2 j' = y.2 j - y.2 j'; linear_combination h 0 j' - h 0 j
    · exact fun h i j => h (Sum.inl i) (Sum.inr j)
  exact forall_congr' fun x => forall_congr' fun y => by rw [k x y]

/-- **15. So a fifth decides.** What two hold together is joint, and they are not read as the rings of one: then it is the sum. -/
theorem two_and_not_the_rings_of_one [NeZero m] [NeZero n] (r : Turns m n → X) (h : IsJoint r) :
    IsSum r ↔ ¬ AsOneOccupantsRings r := by
  rw [← the_difference_is_one_occupants_rings]
  exact ⟨fun s d => not_both r s d, fun q => (the_fork r h).resolve_right q⟩

/-- The premises can be met: read every sum of a turn of the one and a turn of the other. -/
theorem they_can_be_met [NeZero m] [NeZero n] : IsJoint (fun x : Turns m n => fun (p : Fin m × Fin n) => x.1 p.1 + x.2 p.2) ∧
    IsSum (fun x : Turns m n => fun (p : Fin m × Fin n) => x.1 p.1 + x.2 p.2) := by
  have s : IsSum (fun x : Turns m n => fun (p : Fin m × Fin n) => x.1 p.1 + x.2 p.2) := by
    intro x y
    constructor
    · intro h i j
      have := congrFun (congrFun h 0) (i, j)
      simpa [held] using this
    · intro h
      funext z p
      show x.1 p.1 + z.1 p.1 + (x.2 p.2 + z.2 p.2) = y.1 p.1 + z.1 p.1 + (y.2 p.2 + z.2 p.2)
      linear_combination h p.1 p.2
  exact ⟨of_sum _ s, s⟩

end APFSib.TheForkOnAnyRings
