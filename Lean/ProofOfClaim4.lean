/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofToStrips
import ProofOneStatement
import ProofTwoMoves
import ProofOfClaim1

/-! Claim 4, with (c): for each of the four conditions a machine that lacks only this one and does not consist of strips. -/

set_option autoImplicit false
open Matrix Complex
namespace Paper50.Bridge.Four

variable {J : Type}

/-! ## What a process does to one bit -/

def bitOf {n : ℕ} (x : Config n) (o : Fin n × Bool) : Bool := if o.2 then (x o.1).2 else (x o.1).1

/-- Every bit after a process is one bit before it, or its inverse. -/
theorem one_bit {n : ℕ} (u : Process n) (o : Fin n × Bool) : ∃ o' f, ∀ x : Config n, bitOf (Paper50.run u x) o = xor f (bitOf x o') := by
  induction u generalizing o with
  | nil => exact ⟨o, false, fun x => by simp [Paper50.run]⟩
  | cons s u ih =>
    obtain ⟨o1, f1, h1⟩ := ih o
    have : ∃ o' f, ∀ x : Config n, bitOf (s.act x) o1 = xor f (bitOf x o') := by
      obtain ⟨a, q⟩ := o1
      cases s with
      | step b =>
        by_cases e : a = b
        · subst e
          cases q
          · exact ⟨(a, true), true, fun x => by simp [bitOf, Move.act, next]⟩
          · exact ⟨(a, false), false, fun x => by simp [bitOf, Move.act, next]⟩
        · exact ⟨(a, q), false, fun x => by simp [bitOf, Move.act, e]⟩
      | swap b c => exact ⟨(Equiv.swap b c a, q), false, fun x => by simp [bitOf, Move.act]⟩
    obtain ⟨o2, f2, h2⟩ := this
    refine ⟨o2, xor f1 f2, fun x => ?_⟩
    show bitOf (Paper50.run u (s.act x)) o = _
    rw [h1, h2, Bool.xor_assoc]

/-- So if the conclusion holds, every element after a move is one element before it, or its inverse. -/
theorem one_element {C : Machine J} {w : List C.Move} (h : C.ConsistsOfStrips w) (s : C.Move) (j : J) : ∃ j' f, ∀ x, C.read (C.act s x) j = xor f (C.read x j') := by
  obtain ⟨n, e, -, -, moves, -⟩ := h
  obtain ⟨u, hu⟩ := moves s
  obtain ⟨o, f, ho⟩ := one_bit u (e j)
  refine ⟨e.symm o, f, fun x => ?_⟩
  have r : ∀ (y : C.Internal) (p : Fin n × Bool), bitOf (fun a => (C.read y (e.symm (a, false)), C.read y (e.symm (a, true)))) p = C.read y (e.symm p) := by
    rintro y ⟨a, q⟩; cases q <;> rfl
  have a := r (C.act s x) (e j)
  have b := ho fun a => (C.read x (e.symm (a, false)), C.read x (e.symm (a, true)))
  rw [r, ← hu x, a, Equiv.symm_apply_apply] at b
  exact b

/-! ## Without (C2): a beam splitter as a single move -/

/-- Two strips that are always a quarter of a cycle apart. The state `(s, b)` has the first strip at `s`
and the second one step ahead of it or behind it. The moves are the step of both, the exchange, two steps
of the second strip, and a balanced beam splitter. -/
def withSplitter : Machine (Fin 2 × Bool) where
  Internal := State × Bool
  read x j := let t := if j.1 = 0 then x.1 else if x.2 then next x.1 else next (next (next x.1))
    if j.2 then t.2 else t.1
  Move := Fin 4
  act m x := match m with
    | 0 => (next x.1, x.2)
    | 1 => (if x.2 then next x.1 else next (next (next x.1)), !x.2)
    | 2 => (x.1, !x.2)
    | 3 => if x.2 then (next x.1, false) else (x.1, true)

theorem splitter_reversible : withSplitter.Reversibility := by
  show ∀ (s : Fin 4) (x y : State × Bool), _
  decide

theorem splitter_common : withSplitter.Common ([0] : List (Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · show ∀ (s : Fin 4) (x : State × Bool), withSplitter.read (withSplitter.run ([0] : List (Fin 4)) (withSplitter.act s x)) = withSplitter.read (withSplitter.act s (withSplitter.run ([0] : List (Fin 4)) x))
    decide
  · intro h
    have := congrFun (h ((true, true), true)) (0, false)
    exact absurd this (by show ¬ (false = true); decide)
  · show ¬ ∀ (x : State × Bool) (j : Fin 2 × Bool), withSplitter.read (withSplitter.run ([0] : List (Fin 4)) x) j = !withSplitter.read x j
    decide

theorem splitter_not_reached : ¬ withSplitter.Reachability := by
  rintro ⟨-, h⟩
  obtain ⟨w, hw⟩ := h ((true, true), true) fun _ => true
  have : ∀ x : State × Bool, (withSplitter.read x (0, false) && withSplitter.read x (0, true) && withSplitter.read x (1, false) && withSplitter.read x (1, true)) = false := by decide
  have := this (withSplitter.run w ((true, true), true))
  rw [hw] at this; exact Bool.noConfusion this

theorem splitter_unique : withSplitter.UniqueComparison := by
  intro A sym h
  have s : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun sym i) j
  have e1 := h (0 : Fin 4) ((false, false), false) ((false, false), false)
  have e2 := h (0 : Fin 4) ((false, false), false) ((false, false), true)
  have e3 := h (0 : Fin 4) ((false, false), false) ((false, true), false)
  have e4 := h (0 : Fin 4) ((false, false), false) ((false, true), true)
  have e5 := h (0 : Fin 4) ((false, false), true) ((false, false), true)
  have e6 := h (0 : Fin 4) ((false, false), true) ((false, true), true)
  have e7 := h (1 : Fin 4) ((false, false), false) ((false, false), false)
  have e8 := h (1 : Fin 4) ((false, false), false) ((false, false), true)
  have e9 := h (2 : Fin 4) ((false, false), false) ((false, true), true)
  clear h
  simp [withSplitter, next, Fintype.sum_prod_type, Fin.sum_univ_two, s (0, false) (0, true), s (0, false) (1, false), s (0, false) (1, true), s (0, true) (1, false), s (0, true) (1, true), s (1, false) (1, true)] at e1 e2 e3 e4 e5 e6 e7 e8 e9
  refine ⟨A (0, false) (0, false), ?_⟩
  have o1 : A (0, false) (0, true) = 0 := by linarith
  have o2 : A (0, false) (1, false) = 0 := by linarith
  have o3 : A (0, false) (1, true) = 0 := by linarith
  have o4 : A (0, true) (1, false) = 0 := by linarith
  have o5 : A (0, true) (1, true) = 0 := by linarith
  have o6 : A (1, false) (1, true) = 0 := by linarith
  have d1 : A (0, true) (0, true) = A (0, false) (0, false) := by linarith
  have d2 : A (1, false) (1, false) = A (0, false) (0, false) := by linarith
  have d3 : A (1, true) (1, true) = A (0, false) (0, false) := by linarith
  ext ⟨a, p⟩ ⟨b, q⟩
  fin_cases a <;> fin_cases b <;> cases p <;> cases q <;>
    simp [Matrix.smul_apply, one_apply, o1, o2, o3, o4, o5, o6, d1, d2, d3, s (0, false) (0, true), s (0, false) (1, false), s (0, false) (1, true), s (0, true) (1, false), s (0, true) (1, true), s (1, false) (1, true)]

theorem splitter_not_determined (w : List withSplitter.Move) : ¬ withSplitter.ConsistsOfStrips w := by
  intro h
  obtain ⟨j', f, hj⟩ := one_element h (3 : Fin 4) (0, false)
  have : ∀ (j' : Fin 2 × Bool) (f : Bool), ¬ ∀ x : State × Bool, withSplitter.read (withSplitter.act (3 : Fin 4) x) (0, false) = xor f (withSplitter.read x j') := by decide
  exact this j' f hj

/-! ## Without (C1) -/

theorem process_keeps_overlap {n : ℕ} (u : Process n) (e x : Config n) : overlap (Paper50.run u e) (Paper50.run u x) = overlap e x := by
  obtain ⟨-, b, c⟩ := claim1 n
  have : (overlap (Paper50.run u e) (Paper50.run u x) : ℝ) = overlap e x := by
    rw [b, b, (c u).2, (c u).2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, (c u).1, one_mulVec]
  exact_mod_cast this

theorem agree_card {n : ℕ} (e x : Config n) : agree e x = (Finset.univ.filter fun o => bitOf e o = bitOf x o).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, add_comm]; simp [bitOf]

/-- If the conclusion holds, every move is reversible. -/
theorem determined_reversible [Fintype J] {C : Machine J} {w : List C.Move} (h : C.ConsistsOfStrips w) : C.Reversibility := by
  classical
  obtain ⟨n, e, -, -, moves, -⟩ := h
  intro s x y
  obtain ⟨u, hu⟩ := moves s
  have count : ∀ x y : C.Internal, (Finset.univ.filter fun j => C.read x j = C.read y j).card =
      agree (fun a => (C.read x (e.symm (a, false)), C.read x (e.symm (a, true)))) (fun a => (C.read y (e.symm (a, false)), C.read y (e.symm (a, true)))) := fun x y => by
    rw [agree_card]
    refine Finset.card_equiv e fun j => ?_
    have r : ∀ (y : C.Internal), bitOf (fun a => (C.read y (e.symm (a, false)), C.read y (e.symm (a, true)))) (e j) = C.read y j := by
      intro y
      have : ∀ p : Fin n × Bool, bitOf (fun a => (C.read y (e.symm (a, false)), C.read y (e.symm (a, true)))) p = C.read y (e.symm p) := by
        rintro ⟨a, q⟩; cases q <;> rfl
      rw [this, Equiv.symm_apply_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
  rw [count, count]
  have := process_keeps_overlap u (fun a => (C.read x (e.symm (a, false)), C.read x (e.symm (a, true)))) (fun a => (C.read y (e.symm (a, false)), C.read y (e.symm (a, true))))
  rw [← hu x, ← hu y] at this
  unfold overlap at this
  exact_mod_cast sub_left_inj.1 this

/-! ## Without (C4): an odd number of elements -/

theorem odd_not_determined (C : Machine (Fin 3)) (w : List C.Move) : ¬ C.ConsistsOfStrips w := by
  rintro ⟨n, e, -⟩
  have := Fintype.card_congr e
  simp at this; omega

/-! ## Without (C3): two strips that are never exchanged -/

/-- the two strips stepped `i` and `j` times -/
def moved (i j : Fin 4) (x : Config 2) : Config 2 := ![next^[(i : ℕ)] (x 0), next^[(j : ℕ)] (x 1)]

/-- the elements grouped anew -/
def regroup (e : Fin 2 × Bool ≃ Fin 2 × Bool) (x : Config 2) : Config 2 := fun a => (bitOf x (e.symm (a, false)), bitOf x (e.symm (a, true)))

/-- If the step of both strips in the new grouping is one of these motions, then all of them are motions
of the two strips of the new grouping, each by itself. A finite check. -/
theorem still_apart : ∀ (e : Fin 2 × Bool ≃ Fin 2 × Bool) (i j : Fin 4), (∀ x, regroup e (moved i j x) = fun a => next (regroup e x a)) →
    ∀ i' j' : Fin 4, ∃ i'' j'' : Fin 4, ∀ x, regroup e (moved i' j' x) = moved i'' j'' (regroup e x) := by
  decide +kernel

theorem regroup_onto (e : Fin 2 × Bool ≃ Fin 2 × Bool) (y : Config 2) : ∃ x, regroup e x = y := by
  refine ⟨fun a => (bitOf y (e (a, false)), bitOf y (e (a, true))), ?_⟩
  have : ∀ p, bitOf (fun a => (bitOf y (e (a, false)), bitOf y (e (a, true)))) p = bitOf y (e p) := by rintro ⟨a, q⟩; cases q <;> rfl
  funext a; unfold regroup; rw [this, this]; simp [bitOf]

theorem opposite : ∀ (k : Fin 4) (s : State), z (next^[(k : ℕ)] (next (next s))) = - z (next^[(k : ℕ)] s) := by
  intro k s; fin_cases k <;> rcases s with ⟨p, q⟩ <;> cases p <;> cases q <;> simp [z, next] <;> ring

/-- the second strip half a cycle on -/
def turned (x : Config 2) : Config 2 := ![x 0, next (next (x 1))]

theorem apart_amplitude (S : CoherentSum 2) (h : ∀ u ∈ S, ∃ i j : Fin 4, ∀ y : Config 2, Paper50.run u y = moved i j y) (y : Config 2) :
    amplitude (S.on [turned y]) 0 = amplitude (S.on [y]) 0 ∧ amplitude (S.on [turned y]) 1 = - amplitude (S.on [y]) 1 := by
  induction S with
  | nil => simp [CoherentSum.on, amplitude]
  | cons u S ih =>
    obtain ⟨a, b⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨i, j, hu⟩ := h u List.mem_cons_self
    have e : ∀ (y : Config 2) (r : Fin 2), amplitude (CoherentSum.on (u :: S) [y]) r = z (Paper50.run u y r) + amplitude (CoherentSum.on S [y]) r := fun y r => by
      simp [CoherentSum.on, amplitude]
    rw [e, e, e, e, hu, hu, a, b]
    refine ⟨rfl, ?_⟩
    show z (next^[(j : ℕ)] (next (next (y 1)))) + _ = -(z (next^[(j : ℕ)] (y 1)) + _)
    rw [opposite]; ring

theorem same_norm (E : Operation 2) (h : ∀ S ∈ E, ∀ u ∈ S, ∃ i j : Fin 4, ∀ y : Config 2, Paper50.run u y = moved i j y) (y : Config 2) :
    (E.on [[turned y]]).norm = (E.on [[y]]).norm := by
  have one : ∀ S ∈ E, Paper50.norm (S.on [turned y]) = Paper50.norm (S.on [y]) := fun S hS => by
    obtain ⟨a, b⟩ := apart_amplitude S (h S hS) y
    have : (Paper50.norm (S.on [turned y]) : ℝ) = Paper50.norm (S.on [y]) := by
      rw [norm_amplitude, norm_amplitude, Fin.sum_univ_two, Fin.sum_univ_two, a, b, normSq_neg]
    exact_mod_cast this
  have e : ∀ y : Config 2, E.on [[y]] = E.map fun S => S.on [y] := fun y => by
    clear one h; induction E with
    | nil => rfl
    | cons S E ih => exact congrArg (S.on [y] :: ·) ih
  rw [e, e]; unfold Ensemble.norm
  rw [List.map_map, List.map_map]; exact congrArg List.sum (List.map_congr_left one)

/-- the published machine without (C3): each strip has a step of its own, and there is no exchange -/
def noExchange : Machine (Fin 2 × Bool) := new Forcing.sideBySide

theorem noExchange_run (v : List noExchange.Move) : ∃ i j : Fin 4, ∀ x : Config 2, noExchange.run v x = moved i j x := by
  induction v with
  | nil => exact ⟨0, 0, fun x => by funext a; fin_cases a <;> rfl⟩
  | cons s v ih =>
    obtain ⟨i, j, h⟩ := ih
    have four : ∀ (k : Fin 4) (s : State), next^[(k : ℕ)] (next s) = next^[((k + 1 : Fin 4) : ℕ)] s := by decide
    have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    rcases hs s with rfl | rfl
    · refine ⟨i + 1, j, fun x => ?_⟩
      show noExchange.run v (noExchange.act (0 : Fin 2) x) = _
      refine (h _).trans ?_; funext a; fin_cases a
      · exact four i (x 0)
      · rfl
    · refine ⟨i, j + 1, fun x => ?_⟩
      show noExchange.run v (noExchange.act (1 : Fin 2) x) = _
      refine (h _).trans ?_; funext a; fin_cases a
      · rfl
      · exact four j (x 1)

theorem noExchange_not_determined (w : List noExchange.Move) : ¬ noExchange.ConsistsOfStrips w := by
  rintro ⟨n, e, -, step, -, k, k1, all⟩
  obtain rfl : n = 2 := by have := Fintype.card_congr e; simp at this; omega
  have rd : ∀ (x : Config 2) (p : Fin 2 × Bool), noExchange.read x p = bitOf x p := by
    rintro x ⟨a, q⟩; cases q <;> rfl
  have sh : ∀ x : Config 2, (fun a => (noExchange.read x (e.symm (a, false)), noExchange.read x (e.symm (a, true)))) = regroup e x := fun x => by
    funext a; show (_, _) = (_, _); rw [rd, rd]
  obtain ⟨i, j, hw⟩ := noExchange_run w
  have key := still_apart e i j fun x => by
    have := step x
    rw [hw] at this
    rw [← sh, ← sh]; exact this
  -- one process and the exchange, taken together
  obtain ⟨E', own, same⟩ := all [[[], [.swap 0 1]]]
  have ap : ∀ S ∈ E', ∀ u ∈ S, ∃ i j : Fin 4, ∀ y : Config 2, Paper50.run u y = moved i j y := fun S hS u hu => by
    obtain ⟨v, hv⟩ := own S hS u hu
    obtain ⟨i', j', h'⟩ := noExchange_run v
    obtain ⟨i2, j2, h2⟩ := key i' j'
    refine ⟨i2, j2, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := regroup_onto e y
    have := hv x
    rw [h'] at this
    rw [← h2 x, ← sh x, ← sh (moved i' j' x)]; exact this.symm
  let y : Config 2 := fun _ => (true, true)
  have n1 := (same [[y]]).2 1
  have n2 := (same [[turned y]]).2 1
  have live : Ensemble.norm [[turned y]] = Ensemble.norm [[y]] := by decide
  unfold weight at n1 n2
  rw [same_norm E' ap y, live, n1] at n2
  have a1 : Ensemble.norm (Operation.on [[[], [.swap 0 1]]] [[y]]) = 8 := by decide
  have a2 : Ensemble.norm (Operation.on [[[], [.swap 0 1]]] [[turned y]]) = 0 := by decide
  have a3 : Ensemble.norm [[y]] = 2 := by decide
  rw [a1, a2, a3] at n2
  norm_num at n2

/-! ## The claim -/

/-- **None of the four conditions can be spared.** For each there is a machine that satisfies the other three and does not consist of strips, whatever sequence is taken as the common one. -/
theorem none_can_be_spared :
    (∃ C : Machine (Fin 2 × Bool), ¬ C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧ C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    (∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ ¬ C.Reachability ∧ C.UniqueComparison ∧ C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    (∃ C : Machine (Fin 2 × Bool), C.Reversibility ∧ C.Reachability ∧ ¬ C.UniqueComparison ∧ C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w) ∧
    ∃ C : Machine (Fin 3), C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧ ¬ C.CommonOperation ∧ ∀ w, ¬ C.ConsistsOfStrips w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨C, a, b, c, d⟩, -⟩ := without_one
    exact ⟨C, a, b, c, d, fun w h => a (determined_reversible h)⟩
  · exact ⟨withSplitter, splitter_reversible, splitter_not_reached, splitter_unique, ⟨_, splitter_common⟩, splitter_not_determined⟩
  · obtain ⟨b1, b2, b3, b4⟩ := Forcing.side_by_side
    exact ⟨noExchange, b1, b2, fun h => b3 ((c3 noExchange).1 h), b4, noExchange_not_determined⟩
  · obtain ⟨-, ⟨C, a, b, c, d⟩⟩ := without_one
    exact ⟨C, a, b, c, d, odd_not_determined C⟩

theorem claim4 : Claim4_characterization :=
  ⟨fun J _ _ C w => to_strips C w, strips_satisfy, none_can_be_spared, fun J _ _ _ C => Relation.one_statement C, Two.moves_not_fixed⟩

end Paper50.Bridge.Four
