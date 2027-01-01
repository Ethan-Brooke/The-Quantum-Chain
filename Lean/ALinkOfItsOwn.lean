/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import TheyCan

/-!
# Links between places: a lattice gauge theory for quarter turns

Places, and links between some of them. Each link is a system of its own with four places, 0, 1, 2 and 3. Some things are at places, and thing `t` has a number `q t`, its charge. All together are one system, with a place for each way that the things and the links can be. That is assumed here, as in `WhatIsDoneToOne`.

A *change of frame* starts the count at place `v` later by `g v` quarters. Each thing there makes `q t` steps for each quarter, and each link moves on by the change at its end less the change at its beginning.

1. *Crossing.* When a thing crosses a link that is at `n`, it makes `q t * n` steps. This is a move of the page, loses nothing, and leaves the reference alone (`on_the_page`). It goes with every change of frame (`a_crossing_goes_with_every_frame`), and among all turns that go by where the link is, only this one does, but for a fixed turn (`only_so`). A hop that asks no link doesn't (`no_hop_without_a_link`).
2. *Loops.* What can be told of the links, whatever the frames, is the turn round closed ways and no more (`the_loop_stays`, `only_the_loops`). A turn that goes by the links alone goes with every frame if and only if it goes by the loops (`what_the_links_may_do`).
3. *Gauss's law.* A link has a second number, how much it carries: how its amplitude turns from each of its places to the next. If nothing tells where any place starts its count, what the links carry away from a place, less what they bring, is the sum of the numbers of the things there, but for a fixed number (`what_leaves_is_what_is_there`). So it is for a region, told at its edge (`told_at_the_edge`). Between two that are apart something is then held (`something_is_held_between`).
4. *A crossing changes what that link carries* by the thing's number, and nothing else (`a_crossing_changes_what_the_link_carries`). So the links keep a note of the way that was taken (`the_links_keep_a_note`).

How the links change by themselves, and how strongly, is not treated. The group is that of the four quarter turns.

*References.* F. J. Wegner, J. Math. Phys. 12 (1971) 2259. K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10 (1974) 2445. J. Kogut and L. Susskind, *Hamiltonian formulation of Wilson's lattice gauge theories*, Phys. Rev. D 11 (1975) 395. D. Horn, M. Weinstein, S. Yankielowicz, *Hamiltonian approach to Z(N) lattice gauge theories*, Phys. Rev. D 19 (1979) 3715.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own.Two.Share.Links

/-! ## 0. Quarter turns and moves -/

/-- so many quarter turns -/
noncomputable def q4 (a : ZMod 4) : ℂ := I ^ a.val
theorem q4_nat (m : ℕ) : q4 (m : ZMod 4) = I ^ m := by unfold q4; rw [ZMod.val_natCast]; exact (steps_alike _ _).2 (Nat.mod_mod _ _)
theorem q4_add (a b : ZMod 4) : q4 (a + b) = q4 a * q4 b := by
  have h : a + b = ((a.val + b.val : ℕ) : ZMod 4) := by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [h, q4_nat, pow_add]; rfl
theorem q4_zero : q4 0 = 1 := by simp [q4]
theorem q4_ne (a : ZMod 4) : q4 a ≠ 0 := pow_ne_zero _ I_ne_zero
theorem q4_inj {a b : ZMod 4} (h : q4 a = q4 b) : a = b := by
  have := (steps_alike _ _).1 h
  rw [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at this
  exact ZMod.val_injective 4 this

/-- **a move of the page:** each strip takes over from one strip, and makes some steps -/
structure Move (C : Type) where
  src : Equiv.Perm C
  turn : C → ZMod 4
variable {C : Type}
noncomputable def Move.act (M : Move C) (z : C → ℂ) : C → ℂ := fun c => q4 (M.turn c) * z (M.src c)
/-- with a strip for each `c`, it is one thing done to the strips, as in `WhatIsDoneElsewhere` -/
def Move.toDoing {N : ℕ} (e : C ≃ Fin N) (M : Move C) : Doing N := ⟨(e.symm.trans M.src).trans e, fun s => (M.turn (e.symm s)).val⟩
/-- **It is on the page, and nothing is lost in it** -/
theorem on_the_page {N : ℕ} (e : C ≃ Fin N) (M : Move C) : (∀ z : C → ℂ, sums [M.toDoing e] (z ∘ e.symm) = M.act z ∘ e.symm) ∧ NothingLost [M.toDoing e] := by
  refine ⟨fun z => by funext s; simp [sums, Move.toDoing, Move.act, q4], nothing_lost one_pos fun z => ?_⟩
  funext s
  simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Doing.back, add_zero, Equiv.apply_symm_apply, Nat.cast_one, one_mul]
  rw [← mul_assoc, four_steps, one_mul]

/-! ## 1. Things, links and frames -/

variable {V E T : Type} [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T] (src dst : E → V) (q : T → ZMod 4)

/-- where the things are, and where the links are -/
abbrev Whole (V E T : Type) := (T → V) × (E → ZMod 4)
/-- how a change of frame moves the links -/
def moved (g : V → ZMod 4) : E → ZMod 4 := fun e => g (dst e) - g (src e)
/-- **a change of frame** -/
def frame (g : V → ZMod 4) : Move (Whole V E T) where
  src := ⟨fun c => (c.1, c.2 - moved src dst g), fun c => (c.1, c.2 + moved src dst g), fun c => by simp, fun c => by simp⟩
  turn := fun c => ∑ t, q t * g (c.1 t)
/-- **a crossing:** thing `t` goes over link `e`, from either end to the other. If the link is at `n` it makes `k n` steps on the way there, and takes them back on the way back -/
def crossBy (t : T) (e : E) (k : ZMod 4 → ZMod 4) : Move (Whole V E T) where
  src := ⟨fun c => (Function.update c.1 t (Equiv.swap (src e) (dst e) (c.1 t)), c.2), fun c => (Function.update c.1 t (Equiv.swap (src e) (dst e) (c.1 t)), c.2), fun c => by simp, fun c => by simp⟩
  turn := fun c => if c.1 t = dst e then k (c.2 e) else if c.1 t = src e then -k (c.2 e) else 0
/-- the crossing: `q t` steps for each place that the link is on -/
def cross (t : T) (e : E) : Move (Whole V E T) := crossBy src dst t e fun n => q t * n

omit [DecidableEq V] in
theorem sum_moved (t : T) (p : T → V) (v : V) (g : V → ZMod 4) : ∑ s, q s * g (Function.update p t v s) = ∑ s, q s * g (p s) + q t * (g v - g (p t)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), ← Finset.add_sum_erase _ (fun s => q s * g (p s)) (Finset.mem_univ t), Function.update_self,
    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]]
  ring

omit [Fintype E] [DecidableEq E] in
/-- what it takes for a crossing to go with a frame, place by place -/
theorem goes_with (t : T) (e : E) (k : ZMod 4 → ZMod 4) (g : V → ZMod 4) :
    (∀ z : Whole V E T → ℂ, (crossBy src dst t e k).act ((frame src dst q g).act z) = (frame src dst q g).act ((crossBy src dst t e k).act z)) ↔ ∀ (_ : T → V) (n : ZMod 4), k n = k (n - (g (dst e) - g (src e))) + q t * (g (dst e) - g (src e)) := by
  constructor
  · intro h p n
    have a := congrFun (h fun _ => 1) (Function.update p t (dst e), fun _ => n)
    simp only [Move.act, crossBy, frame, moved, Equiv.coe_fn_mk, Function.update_self, if_true, mul_one, Function.update_idem, Equiv.swap_apply_right, Pi.sub_apply, ← q4_add] at a
    have a := q4_inj a
    rw [sum_moved, sum_moved] at a; linear_combination a
  · intro h z; funext c
    simp only [Move.act, crossBy, frame, moved, Equiv.coe_fn_mk, Pi.sub_apply, ← mul_assoc, ← q4_add]
    congr 2; rw [sum_moved]
    by_cases h1 : c.1 t = dst e
    · rw [if_pos h1, if_pos h1, h1, Equiv.swap_apply_right]; linear_combination h c.1 (c.2 e)
    · by_cases h2 : c.1 t = src e
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2, h2, Equiv.swap_apply_left]; linear_combination -h c.1 (c.2 e)
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, Equiv.swap_apply_of_ne_of_ne h2 h1]; ring
omit [Fintype E] [DecidableEq E] in
/-- **A crossing goes with every change of frame** -/
theorem a_crossing_goes_with_every_frame (t : T) (e : E) (g : V → ZMod 4) (z : Whole V E T → ℂ) : (cross src dst q t e).act ((frame src dst q g).act z) = (frame src dst q g).act ((cross src dst q t e).act z) :=
  (goes_with src dst q t e _ g).2 (fun _ n => by ring) z
omit [Fintype E] [DecidableEq E] in
/-- **Only so.** Of all turns that go by where the link is, those that go with every frame are this one, but for a fixed turn -/
theorem only_so [Nonempty V] (t : T) (e : E) (ne : src e ≠ dst e) (k : ZMod 4 → ZMod 4) :
    (∀ (g : V → ZMod 4) (z : Whole V E T → ℂ), (crossBy src dst t e k).act ((frame src dst q g).act z) = (frame src dst q g).act ((crossBy src dst t e k).act z)) ↔ ∀ n, k n = q t * n + k 0 := by
  constructor
  · intro h n
    have := (goes_with src dst q t e k (fun v => if v = dst e then n else 0)).1 (h _) (fun _ => Classical.arbitrary V) n
    simp only [if_true, if_neg ne, sub_zero, sub_self] at this; rw [this]; ring
  · intro h g; exact (goes_with src dst q t e k g).2 fun _ n => by rw [h n, h (n - _)]; ring
omit [Fintype E] [DecidableEq E] in
/-- a hop that asks no link, by a thing with a number, does not go with every frame -/
theorem no_hop_without_a_link [Nonempty V] (t : T) (e : E) (ne : src e ≠ dst e) (ht : q t ≠ 0) (c : ZMod 4) :
    ¬ ∀ (g : V → ZMod 4) (z : Whole V E T → ℂ), (crossBy src dst t e fun _ => c).act ((frame src dst q g).act z) = (frame src dst q g).act ((crossBy src dst t e fun _ => c).act z) := fun h =>
  ht (by have := (only_so src dst q t e ne _).1 h 1; simpa using this)

/-! ## 2. Loops -/

/-- a way over links, forward or back -/
inductive Way : V → V → Type
  | home (x : V) : Way x x
  | on {x : V} (e : E) : Way x (src e) → Way x (dst e)
  | back {x : V} (e : E) : Way x (dst e) → Way x (src e)
variable {src dst}
/-- the turn along a way -/
def Way.count (n : E → ZMod 4) : {x y : V} → Way src dst x y → ZMod 4
  | _, _, .home _ => 0
  | _, _, .on e w => w.count n + n e
  | _, _, .back e w => w.count n - n e
def Way.andThen {x : V} : {y z : V} → Way src dst x y → Way src dst y z → Way src dst x z
  | _, _, w, .home _ => w
  | _, _, w, .on e u => .on e (w.andThen u)
  | _, _, w, .back e u => .back e (w.andThen u)
def Way.rev : {x y : V} → Way src dst x y → Way src dst y x
  | _, _, .home x => .home x
  | _, _, .on e w => (Way.back e (.home (dst e))).andThen w.rev
  | _, _, .back e w => (Way.on e (.home (src e))).andThen w.rev
omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem count_andThen (n : E → ZMod 4) {x y z : V} (w : Way src dst x y) (u : Way src dst y z) : (w.andThen u).count n = w.count n + u.count n := by
  induction u with
  | home => simp [Way.andThen, Way.count]
  | on e u ih => simp only [Way.andThen, Way.count, ih]; ring
  | back e u ih => simp only [Way.andThen, Way.count, ih]; ring
omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem count_rev (n : E → ZMod 4) {x y : V} (w : Way src dst x y) : w.rev.count n = -w.count n := by
  induction w with
  | home => simp [Way.rev, Way.count]
  | on e w ih => simp only [Way.rev, count_andThen, Way.count, ih]; ring
  | back e w ih => simp only [Way.rev, count_andThen, Way.count, ih]; ring
omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- if the references are changed, the count along a way changes by the difference of the changes at its two ends -/
theorem count_moved (n : E → ZMod 4) (g : V → ZMod 4) {x y : V} (w : Way src dst x y) : w.count (n + moved src dst g) = w.count n + (g y - g x) := by
  induction w with
  | home => simp [Way.count]
  | on e w ih => simp only [Way.count, ih, Pi.add_apply, moved]; ring
  | back e w ih => simp only [Way.count, ih, Pi.add_apply, moved]; ring
omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The turn round a closed way stays,** whatever the frames -/
theorem the_loop_stays (n : E → ZMod 4) (g : V → ZMod 4) {x : V} (w : Way src dst x x) : w.count (n + moved src dst g) = w.count n := by rw [count_moved]; ring
omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **And nothing else does.** Where every place can be reached, two sets of links differ by a change of frame if and only if every closed way turns alike by both -/
theorem only_the_loops (r : V) (joined : ∀ v, Nonempty (Way src dst r v)) (n n' : E → ZMod 4) : (∃ g, n' = n + moved src dst g) ↔ ∀ (x : V) (w : Way src dst x x), w.count n' = w.count n := by
  constructor
  · rintro ⟨g, rfl⟩ x w; exact the_loop_stays n g w
  · intro h
    let p : ∀ v, Way src dst r v := fun v => (joined v).some
    refine ⟨fun v => (p v).count n' - (p v).count n, funext fun e => ?_⟩
    have := h r ((Way.on e (p (src e))).andThen (p (dst e)).rev)
    simp only [count_andThen, count_rev, Way.count] at this
    simp only [Pi.add_apply, moved]; linear_combination this

/-- a turn that goes by the links alone -/
def linksTurn (u : (E → ZMod 4) → ZMod 4) : Move (Whole V E T) := ⟨Equiv.refl _, fun c => u c.2⟩
omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq T] in
/-- **What the links may do.** A turn that goes by the links alone goes with every change of frame if and only if it is the same for any two sets of links whose loops are alike -/
theorem what_the_links_may_do [Nonempty V] (r : V) (joined : ∀ v, Nonempty (Way src dst r v)) (u : (E → ZMod 4) → ZMod 4) :
    (∀ (g : V → ZMod 4) (z : Whole V E T → ℂ), (linksTurn u).act ((frame src dst q g).act z) = (frame src dst q g).act ((linksTurn u).act z)) ↔ ∀ n n', (∀ (x : V) (w : Way src dst x x), w.count n' = w.count n) → u n' = u n := by
  constructor
  · intro h n n' l
    obtain ⟨g, rfl⟩ := (only_the_loops r joined n n').2 l
    have a := congrFun (h g fun _ => 1) (fun _ => Classical.arbitrary V, n + moved src dst g)
    simp only [Move.act, linksTurn, frame, Equiv.coe_fn_mk, Equiv.refl_apply, mul_one, ← q4_add, add_sub_cancel_right] at a
    have := q4_inj a; linear_combination this
  · intro h g z; funext c
    simp only [Move.act, linksTurn, frame, Equiv.coe_fn_mk, Equiv.refl_apply, ← mul_assoc, ← q4_add]
    rw [h (c.2 - moved src dst g) c.2 fun x w => by have := the_loop_stays (c.2 - moved src dst g) g w; rwa [sub_add_cancel] at this, add_comm]

/-! ## 3. What leaves a place is what is there -/

/-- **how much the links carry:** from each of its places to the next, the number of link `e` turns back by `m e` quarters -/
def Carries (m : E → ZMod 4) (φ : (E → ZMod 4) → ℂ) : Prop := ∀ n d, φ (n + d) = q4 (-∑ e, m e * d e) * φ n
/-- the things are at `p`, and the links are as `φ` says -/
def at_ (p : T → V) (φ : (E → ZMod 4) → ℂ) : Whole V E T → ℂ := fun c => if c.1 = p then φ c.2 else 0
omit [Fintype E] [DecidableEq E] [DecidableEq T] in
theorem at_same {p : T → V} {φ : (E → ZMod 4) → ℂ} {c : Whole V E T} (h : c.1 = p) : at_ p φ c = φ c.2 := if_pos h
omit [Fintype E] [DecidableEq E] [DecidableEq T] in
theorem at_other {p : T → V} {φ : (E → ZMod 4) → ℂ} {c : Whole V E T} (h : c.1 ≠ p) : at_ p φ c = 0 := if_neg h
variable (src dst)
/-- what the links carry away from a place -/
def away (m : E → ZMod 4) (x : V) : ZMod 4 := ∑ e, if src e = x then m e else 0
/-- and what they bring there -/
def brought (m : E → ZMod 4) (x : V) : ZMod 4 := ∑ e, if dst e = x then m e else 0
/-- the numbers of the things at a place, added -/
def here (p : T → V) (x : V) : ZMod 4 := ∑ t, if p t = x then q t else 0

omit [DecidableEq E] [DecidableEq T] in
/-- a change of the references multiplies the state of systems at given places, with links that carry given charges, by one power of `I` -/
theorem frame_does (g : V → ZMod 4) {m : E → ZMod 4} {φ : (E → ZMod 4) → ℂ} (c : Carries m φ) (p : T → V) :
    (frame src dst q g).act (at_ p φ) = q4 (∑ t, q t * g (p t) + ∑ e, m e * moved src dst g e) • at_ p φ := by
  funext s; show q4 (∑ t, q t * g (s.1 t)) * at_ p φ (s.1, s.2 - moved src dst g) = q4 _ * at_ p φ s
  by_cases h : s.1 = p
  · rw [at_same (c := (s.1, s.2 - moved src dst g)) h, at_same h, sub_eq_add_neg, c, h, ← mul_assoc, ← q4_add]; congr 2
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
  · rw [at_other (c := (s.1, s.2 - moved src dst g)) h, at_other h, mul_zero, mul_zero]
omit [DecidableEq E] [DecidableEq T] in
/-- **What leaves a place is what is there.** Starting the count at any one place a quarter later shows as nothing but a fixed turn `b x` of the whole, if and only if at each place what the links carry away, less what they bring, is the sum of the numbers of the things there, less `b x` -/
theorem what_leaves_is_what_is_there {m : E → ZMod 4} {φ : (E → ZMod 4) → ℂ} (c : Carries m φ) (φ0 : φ ≠ 0) (p : T → V) (b : V → ZMod 4) :
    (∀ x, (frame src dst q (Pi.single x 1)).act (at_ p φ) = q4 (b x) • at_ p φ) ↔ ∀ x, away src m x - brought dst m x = here q p x - b x := by
  have nz : at_ p φ ≠ 0 := fun h => φ0 (funext fun n => by have := congrFun h (p, n); simpa [at_] using this)
  refine forall_congr' fun x => ?_
  rw [frame_does src dst q _ c]
  have e1 : ∑ t, q t * (Pi.single x 1 : V → ZMod 4) (p t) = here q p x := Finset.sum_congr rfl fun t _ => by simp [Pi.single_apply]
  have e2 : ∑ e, m e * moved src dst (Pi.single x 1) e = brought dst m x - away src m x := by
    unfold brought away moved; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by simp only [Pi.single_apply, mul_sub]; split_ifs <;> ring
  rw [e1, e2]
  constructor
  · intro h
    have := q4_inj (smul_left_injective ℂ nz h); linear_combination -this
  · intro h; congr 2; linear_combination -h
omit [DecidableEq E] [DecidableEq T] in
/-- **Told at the edge.** Then what is inside any region shows at its edge: what the links that cross the edge carry out, less what they carry in, is the sum of the numbers of the things inside, less the fixed numbers -/
theorem told_at_the_edge {m : E → ZMod 4} (p : T → V) (b : V → ZMod 4) (law : ∀ x, away src m x - brought dst m x = here q p x - b x) (S : Finset V) :
    (∑ e, if src e ∈ S ∧ dst e ∉ S then m e else 0) - (∑ e, if dst e ∈ S ∧ src e ∉ S then m e else 0) = (∑ t, if p t ∈ S then q t else 0) - ∑ x ∈ S, b x := by
  have k := Finset.sum_congr (rfl : S = S) fun x _ => law x
  simp only [Finset.sum_sub_distrib, away, brought, here] at k
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x e => if dst e = x then m e else 0), Finset.sum_comm (f := fun x t => if p t = x then q t else 0)] at k
  simp only [Finset.sum_ite_eq] at k
  rw [← k, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by by_cases h1 : src e ∈ S <;> by_cases h2 : dst e ∈ S <;> simp [h1, h2]

omit [DecidableEq E] [DecidableEq T] in
/-- **Something is held in between.** If the things in a region don't add up to its fixed numbers, some link across its edge carries something -/
theorem something_is_held_between {m : E → ZMod 4} (p : T → V) (b : V → ZMod 4) (law : ∀ x, away src m x - brought dst m x = here q p x - b x) (S : Finset V)
    (h : (∑ t, if p t ∈ S then q t else 0) ≠ ∑ x ∈ S, b x) : ∃ e, m e ≠ 0 ∧ (src e ∈ S ∧ dst e ∉ S ∨ dst e ∈ S ∧ src e ∉ S) := by
  by_contra no; push Not at no
  have k := told_at_the_edge src dst q p b law S
  rw [Finset.sum_eq_zero fun e _ => ?_, Finset.sum_eq_zero fun e _ => ?_, sub_zero] at k
  · exact h (sub_eq_zero.1 k.symm)
  · split_ifs with c
    · by_contra m0; exact c.2 ((no e m0).2 c.1)
    · rfl
  · split_ifs with c
    · by_contra m0; exact c.2 ((no e m0).1 c.1)
    · rfl

/-! ## 4. A crossing changes what the link carries -/

/-- **A crossing changes what that link carries by the thing's number, and nothing else.** From its beginning to its end the link carries so much less after. From its end to its beginning, so much more -/
theorem a_crossing_changes_what_the_link_carries (t : T) (e : E) (ne : src e ≠ dst e) {m : E → ZMod 4} {φ : (E → ZMod 4) → ℂ} (c : Carries m φ) (p : T → V) :
    (p t = src e → ∃ φ', Carries (m - Pi.single e (q t)) φ' ∧ (cross src dst q t e).act (at_ p φ) = at_ (Function.update p t (dst e)) φ') ∧
    (p t = dst e → ∃ φ', Carries (m + Pi.single e (q t)) φ' ∧ (cross src dst q t e).act (at_ p φ) = at_ (Function.update p t (src e)) φ') := by
  have one : ∀ (a : ZMod 4) (d : E → ZMod 4), ∑ e', (Pi.single e a : E → ZMod 4) e' * d e' = a * d e := fun a d => by simp [Pi.single_apply]
  have key : ∀ (v v' : V), Equiv.swap (src e) (dst e) v' = v → p t = v → ∀ c' : T → V, (Function.update c' t (Equiv.swap (src e) (dst e) (c' t)) = p ↔ c' = Function.update p t v') := fun v v' hv hp c' => by
    constructor
    · intro h; funext s
      by_cases st : s = t
      · subst st; have := congrFun h s; rw [Function.update_self] at this
        rw [Function.update_self]; exact (Equiv.swap (src e) (dst e)).injective (by rw [this, hp, hv])
      · have := congrFun h s; rw [Function.update_of_ne st] at this; rw [Function.update_of_ne st]; exact this
    · intro h; subst h; rw [Function.update_self, hv, Function.update_idem, ← hp, Function.update_eq_self]
  constructor
  · intro hp
    refine ⟨fun n => q4 (q t * n e) * φ n, fun n d => ?_, funext fun s => ?_⟩
    · dsimp only; rw [c, ← mul_assoc, ← mul_assoc, ← q4_add, ← q4_add]; congr 2
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, one, Pi.add_apply]; ring
    · simp only [Move.act, cross, crossBy, at_, Equiv.coe_fn_mk, key _ (dst e) (Equiv.swap_apply_right _ _) hp]
      by_cases h : s.1 = Function.update p t (dst e)
      · rw [if_pos h, if_pos h, h, Function.update_self, if_pos rfl]
      · rw [if_neg h, if_neg h, mul_zero]
  · intro hp
    refine ⟨fun n => q4 (-(q t * n e)) * φ n, fun n d => ?_, funext fun s => ?_⟩
    · dsimp only; rw [c, ← mul_assoc, ← mul_assoc, ← q4_add, ← q4_add]; congr 2
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, one]; ring
    · simp only [Move.act, cross, crossBy, at_, Equiv.coe_fn_mk, key _ (src e) (Equiv.swap_apply_left _ _) hp]
      by_cases h : s.1 = Function.update p t (src e)
      · rw [if_pos h, if_pos h, h, Function.update_self, if_neg ne, if_pos rfl]
      · rw [if_neg h, if_neg h, mul_zero]

omit [Fintype E] [DecidableEq E] in
/-- what no frame can tell stays so -/
theorem what_no_frame_tells_stays (t : T) (e : E) (g : V → ZMod 4) (a : ZMod 4) (z : Whole V E T → ℂ) (h : (frame src dst q g).act z = q4 a • z) :
    (frame src dst q g).act ((cross src dst q t e).act z) = q4 a • (cross src dst q t e).act z := by
  rw [← a_crossing_goes_with_every_frame src dst q t e, h]; funext c; simp only [Move.act, Pi.smul_apply, smul_eq_mul]; ring

theorem q4_star (a : ZMod 4) : star (q4 a) * q4 a = 1 := by
  have : star (q4 a) * q4 a = (normSq (q4 a) : ℂ) := as_a_product _
  rw [this]; unfold q4; rw [map_pow, normSq_I, one_pow, ofReal_one]
/-- **The links keep a note.** Two states in which the links carry different amounts have nothing of one another in them. So if a thing can go this way or that, and the two ways leave the links carrying different amounts, by itself it shows no fringes -/
theorem the_links_keep_a_note {m m' : E → ZMod 4} (ne : m ≠ m') {φ φ' : (E → ZMod 4) → ℂ} (c : Carries m φ) (c' : Carries m' φ') : ∑ n, star (φ n) * φ' n = 0 := by
  obtain ⟨e, he⟩ := Function.ne_iff.1 ne
  have one : ∀ m : E → ZMod 4, ∑ e', m e' * (Pi.single e 1 : E → ZMod 4) e' = m e := fun m => by simp [Pi.single_apply]
  have k : ∑ n, star (φ n) * φ' n = q4 (m e - m' e) * ∑ n, star (φ n) * φ' n := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single e 1 : E → ZMod 4))]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Equiv.coe_addRight]; rw [c, c', one, one, star_mul]
    have : star (q4 (-m e)) = q4 (m e) := by
      have := q4_star (-m e); have t := q4_add (m e) (-m e); rw [add_neg_cancel, q4_zero] at t
      exact mul_right_cancel₀ (q4_ne (-m e)) (this.trans t)
    rw [this, sub_eq_add_neg, q4_add]; ring
  have f : q4 (m e - m' e) ≠ 1 := fun h => he (sub_eq_zero.1 (q4_inj (h.trans q4_zero.symm)))
  have : (1 - q4 (m e - m' e)) * ∑ n, star (φ n) * φ' n = 0 := by linear_combination k
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 f.symm)

end Minimal.Stages.Own.Two.Share.Links
#print axioms Minimal.Stages.Own.Two.Share.Links.on_the_page
#print axioms Minimal.Stages.Own.Two.Share.Links.a_crossing_goes_with_every_frame
#print axioms Minimal.Stages.Own.Two.Share.Links.only_so
#print axioms Minimal.Stages.Own.Two.Share.Links.no_hop_without_a_link
#print axioms Minimal.Stages.Own.Two.Share.Links.only_the_loops
#print axioms Minimal.Stages.Own.Two.Share.Links.what_the_links_may_do
#print axioms Minimal.Stages.Own.Two.Share.Links.what_leaves_is_what_is_there
#print axioms Minimal.Stages.Own.Two.Share.Links.told_at_the_edge
#print axioms Minimal.Stages.Own.Two.Share.Links.a_crossing_changes_what_the_link_carries
#print axioms Minimal.Stages.Own.Two.Share.Links.what_no_frame_tells_stays
#print axioms Minimal.Stages.Own.Two.Share.Links.something_is_held_between
#print axioms Minimal.Stages.Own.Two.Share.Links.the_links_keep_a_note
