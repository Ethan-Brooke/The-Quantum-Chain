/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import ProofOfClaim8
import TheFoundation

/-!
# Operations on a drawing, and the amplitudes that remain

Two courses that differ only in the order of independent operations have equal drawings. This file states the rules by
which one course is replaced by another (`One`) and proves that they preserve the amplitudes.

* `question_and_several`: a question at a strip and a coherent sum that transfers nothing to this strip can be performed
  in either order. A half-silvered mirror between two other strips is the main example. One of its two alternatives
  steps the questioned strip as well, and the question does not respond to a step of its own strip.
* `one_leaves_the_same`: courses that are equal by these rules leave the same amplitude at each strip with each page.

The rules are used here as rules. In `TheCalculusOnRows.lean` each of them is proved to be a calculation.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InOrder

open Paper50.Eighth (doing_of)

variable {n : ℕ}

/-! ## The action of operations on amplitudes -/

theorem z_next (s : State) : z (next s) = I * z s := by
  rcases s with ⟨p, q⟩; cases p <;> cases q <;> simp [z, next, Complex.ext_iff]

theorem z_times (k : ℕ) (l : List State) : ((l.map (next^[k])).map z).sum = I ^ k * (l.map z).sum := by
  have one : ∀ s, z (next^[k] s) = I ^ k * z s := fun s => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', z_next, ih, pow_succ]; ring
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, one]; ring

theorem amplitude_process (u : Process n) (M : Moments n) (a : Fin n) :
    ((u.foldl (fun M s => s.onMoments M) M a).map z).sum = (matrix u *ᵥ M.amplitude) a := by
  obtain ⟨P, h⟩ := doing_of u
  rw [h.1]
  have : (matrix u *ᵥ M.amplitude) a = I ^ P.steps a * M.amplitude (P.src a) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (P.src a)]
    · rw [h.2, if_pos rfl]
    · intro b _ hb; rw [h.2, if_neg hb, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this]
  exact z_times _ _

theorem amplitude_room (M : Moments n) (b : Fin (n + 1)) :
    Moments.amplitude (b.insertNth (α := fun _ => List State) [] M)
      = b.insertNth (α := fun _ => ℂ) 0 M.amplitude := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove b j with h | ⟨a, h⟩
  · subst h; simp [Moments.amplitude]
  · subst h; simp [Moments.amplitude]

theorem amplitude_round (M : Moments n) (a : Fin n) :
    Moments.amplitude (Function.update M a
      (M a ++ [(true, true), (false, true), (false, false), (true, false)])) = M.amplitude := by
  funext j
  by_cases h : j = a
  · subst h; simp [Moments.amplitude, z]; ring
  · simp [Moments.amplitude, h]

end Paper50.InOrder
end

section
open Matrix Complex Filter Topology

namespace Paper50.OneDrawing

open Paper50.InOrder (amplitude_process amplitude_room amplitude_round z_next)

variable {n : ℕ}

/-! ## Moves that touch a strip -/

/-- A move touches a strip if it steps the strip or exchanges it with another. -/
def Touches : Move n → Fin n → Prop
  | .step a, c => a = c
  | .swap a b, c => a = c ∨ b = c

/-! ## Rules for replacing one course by another -/

/-- **Equality of courses by rules.** -/
inductive One : ∀ {n : ℕ}, Act n → Act n → Prop
  | refl {n : ℕ} (p : Act n) : One p p
  | symm {n : ℕ} {p q : Act n} : One p q → One q p
  | trans {n : ℕ} {p q r : Act n} : One p q → One q r → One p r
  -- substitution: a part may be replaced by an equal part
  | move {n : ℕ} {p q : Act n} (m : Move n) : One p q → One (p.move m) (q.move m)
  | beside {n : ℕ} {p q p' q' : Act n} : One p p' → One q q' → One (p.beside q) (p'.beside q')
  | room {n : ℕ} {p q : Act n} (b : Fin (n + 1)) : One p q → One (p.room b) (q.room b)
  | ask {n : ℕ} {p q : Act n} (i : ℕ) (c : Fin n) : One p q → One (p.ask i c) (q.ask i c)
  -- the rules
  | begins {n : ℕ} (M : Moments n) (m : Move n) : One ((Act.run M).move m) (.run (m.onMoments M))
  | together {n : ℕ} (M M' : Moments n) : One ((Act.run M).beside (.run M')) (.run fun a => M a ++ M' a)
  | unvisited {n : ℕ} (M : Moments n) (b : Fin (n + 1)) :
      One ((Act.run M).room b) (.run (b.insertNth (α := fun _ => List State) [] M))
  /-- Two processes that act identically on every run are equal. -/
  | same_way {n : ℕ} (p : Act n) (u v : Process n)
      (h : ∀ M : Moments n, u.foldl (fun M s => s.onMoments M) M = v.foldl (fun M s => s.onMoments M) M) :
      One (way p u) (way p v)
  /-- The law of crossing: a full round at a strip that carries a way changes nothing. -/
  | crossing {n : ℕ} (M : Moments n) (a : Fin n) (there : M a ≠ []) :
      One (.run (Function.update M a
        (M a ++ [(true, true), (false, true), (false, false), (true, false)]))) (.run M)
  /-- A move that does not touch the strip and a question at the strip stand side by side, and they have no order. -/
  | apart {n : ℕ} (p : Act n) (m : Move n) (i : ℕ) (c : Fin n) (h : ¬ Touches m c) :
      One ((p.move m).ask i c) ((p.ask i c).move m)
  /-- A question at a strip does not respond to a step of that strip. -/
  | own_step {n : ℕ} (p : Act n) (i : ℕ) (c : Fin n) :
      One ((p.move (.step c)).ask i c) ((p.ask i c).move (.step c))
  /-- A question put to two alternatives side by side is put to each of them. -/
  | to_each {n : ℕ} (p q : Act n) (i : ℕ) (c : Fin n) :
      One ((p.beside q).ask i c) ((p.ask i c).beside (q.ask i c))
  | order_room {n : ℕ} (p : Act n) (b : Fin (n + 1)) (i : ℕ) (c : Fin n) :
      One ((p.room b).ask i (b.succAbove c)) ((p.ask i c).room b)
  | order_ask {n : ℕ} (p : Act n) (i j : ℕ) (c d : Fin n) (ij : i ≠ j) (cd : c ≠ d) :
      One ((p.ask i c).ask j d) ((p.ask j d).ask i c)

/-! ## Processes that transfer nothing to a strip -/

/-- A step of the strip itself, or a move that does not touch it. -/
def Good (c : Fin n) (m : Move n) : Prop := m = .step c ∨ ¬ Touches m c

theorem good_step (c a : Fin n) : Good c (.step a) := by
  by_cases h : a = c
  · exact Or.inl (h ▸ rfl)
  · exact Or.inr h

theorem good_steps (c : Fin n) (k : Fin n → ℕ) : ∃ u : Process n, (∀ m ∈ u, Good c m) ∧ Eighth.Same u ⟨1, k⟩ := by
  have one : ∀ (d : Fin n) (j : ℕ), ∃ u : Process n, (∀ m ∈ u, Good c m) ∧
      Eighth.Same u ⟨1, fun a => if a = d then j else 0⟩ := fun d j => by
    induction j with
    | zero => exact ⟨[], by simp, by simpa using Eighth.same_nil⟩
    | succ j ih =>
      obtain ⟨u, g, h⟩ := ih
      refine ⟨u ++ [Move.step d], fun m hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact g m hm
        · rw [List.mem_singleton.1 hm]; exact good_step c d
      · convert Eighth.same_append h (Eighth.same_step d) using 2
        · rfl
        funext a; by_cases q : a = d <;> simp [q, add_comm]
  have all : ∀ A : Finset (Fin n), ∃ u : Process n, (∀ m ∈ u, Good c m) ∧
      Eighth.Same u ⟨1, fun a => if a ∈ A then k a else 0⟩ := fun A => by
    induction A using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simpa using Eighth.same_nil⟩
    | insert d A hd ih =>
      obtain ⟨u, g, h⟩ := ih; obtain ⟨v, g', h'⟩ := one d (k d)
      refine ⟨u ++ v, fun m hm => (List.mem_append.1 hm).elim (g m) (g' m), ?_⟩
      convert Eighth.same_append h h' using 2
      · rfl
      funext a; by_cases q : a = d
      · subst q; simp [hd]
      · simp only [Finset.mem_insert, q, false_or, if_false, zero_add, Equiv.Perm.one_apply]
        by_cases m : a ∈ A <;> simp [m]
  obtain ⟨u, g, h⟩ := all Finset.univ
  exact ⟨u, g, by simpa using h⟩

theorem good_perm (c : Fin n) (σ : Equiv.Perm (Fin n)) (hc : σ c = c) :
    ∃ u : Process n, (∀ m ∈ u, Good c m) ∧ Eighth.Same u ⟨σ, fun _ => 0⟩ := by
  have key : ∀ τ : Equiv.Perm {a : Fin n // a ≠ c}, ∃ u : Process n, (∀ m ∈ u, Good c m) ∧
      Eighth.Same u ⟨Equiv.Perm.ofSubtype τ, fun _ => 0⟩ := fun τ => by
    induction τ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨[], by simp, by simpa using Eighth.same_nil⟩
    | swap_mul τ a b _ ih =>
      obtain ⟨u, g, h⟩ := ih
      refine ⟨[Move.swap a.1 b.1] ++ u, fun m hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · rw [List.mem_singleton.1 hm]
          exact Or.inr fun t => t.elim a.2 b.2
        · exact g m hm
      · have := Eighth.same_append (Eighth.same_swap a.1 b.1) h
        rw [map_mul, Equiv.Perm.ofSubtype_swap_eq]
        exact this
  have hσ : ∀ a, a ≠ c ↔ σ a ≠ c := fun a => by
    rw [not_iff_not]; exact ⟨fun h => h ▸ hc, fun h => σ.injective (h.trans hc.symm)⟩
  have hσ' : ∀ a, (fun a : Fin n => a ≠ c) (σ a) ↔ (fun a : Fin n => a ≠ c) a := fun a => (hσ a).symm
  obtain ⟨u, g, h⟩ := key (Equiv.Perm.subtypePerm (p := fun a : Fin n => a ≠ c) σ hσ')
  refine ⟨u, g, ?_⟩
  have e : Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm (p := fun a : Fin n => a ≠ c) σ hσ') = σ := by
    ext a
    by_cases q : a = c
    · subst q; rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), hc]
    · exact congrArg Fin.val (Equiv.Perm.ofSubtype_apply_of_mem (p := fun a : Fin n => a ≠ c)
        (Equiv.Perm.subtypePerm (p := fun a : Fin n => a ≠ c) σ hσ') q)
  rwa [e] at h

/-- **A process that transfers nothing to a strip acts on every run as a sequence of moves elsewhere and steps of the
strip itself.** -/
theorem made_of_good {u : Process n} {c : Fin n} (h : ∀ a, a ≠ c → matrix u c a = 0) :
    ∃ v : Process n, (∀ m ∈ v, Good c m) ∧
      ∀ M : Moments n, u.foldl (fun M s => s.onMoments M) M = v.foldl (fun M s => s.onMoments M) M := by
  obtain ⟨⟨σ, k⟩, P⟩ := Eighth.doing_of u
  have hc : σ c = c := by
    by_contra ne
    have := h _ ne
    rw [P.2, if_pos rfl] at this
    exact pow_ne_zero _ I_ne_zero this
  obtain ⟨v, g, V⟩ := good_perm c σ hc
  obtain ⟨w, g', W⟩ := good_steps c k
  refine ⟨v ++ w, fun m hm => (List.mem_append.1 hm).elim (g m) (g' m), fun M => funext fun a => ?_⟩
  rw [P.1, (Eighth.same_append V W).1]
  simp

/-! ## A question and a coherent sum in either order -/

theorem One.way {p q : Act n} (h : One p q) (u : Process n) : One (OneDrawing.way p u) (OneDrawing.way q u) := by
  induction u generalizing p q with
  | nil => exact h
  | cons m u ih => exact ih (h.move m)

/-- The order of a question and of such a sequence is immaterial. -/
theorem question_and_good_way (i : ℕ) (c : Fin n) (v : Process n) (g : ∀ m ∈ v, Good c m) :
    ∀ p : Act n, One ((way p v).ask i c) (way (p.ask i c) v) := by
  induction v with
  | nil => exact fun p => .refl _
  | cons m v ih =>
    intro p
    refine (ih (fun m' h => g m' (List.mem_cons_of_mem _ h)) (p.move m)).trans (One.way ?_ v)
    rcases g m List.mem_cons_self with rfl | h
    · exact .own_step p i c
    · exact .apart p m i c h

/-- **The order of a question at a strip and of a process that transfers nothing to it is immaterial.** -/
theorem question_and_way (p : Act n) (u : Process n) (i : ℕ) (c : Fin n)
    (h : ∀ a, a ≠ c → matrix u c a = 0) : One ((way p u).ask i c) (way (p.ask i c) u) := by
  obtain ⟨v, g, e⟩ := made_of_good h
  exact ((One.same_way p u v e).ask i c).trans
    ((question_and_good_way i c v g p).trans (One.same_way (p.ask i c) u v e).symm)

/-- **The order of a question at a strip and of a coherent sum that transfers nothing to it is immaterial.** A
half-silvered mirror between two other strips is an instance. -/
theorem question_and_several (p : Act n) (S : CoherentSum n) (ne : S ≠ []) (i : ℕ) (c : Fin n)
    (h : S.Leaves c) : One ((several p S).ask i c) (several (p.ask i c) S) := by
  induction S with
  | nil => exact absurd rfl ne
  | cons u S ih =>
    cases S with
    | nil => exact question_and_way p u i c (h u List.mem_cons_self)
    | cons v S =>
      exact (One.to_each _ _ i c).trans (.beside (question_and_way p u i c (h u List.mem_cons_self))
        (ih (List.cons_ne_nil _ _) fun w hw => h w (List.mem_cons_of_mem _ hw)))

theorem way_run (u : Process n) : ∀ M : Moments n,
    One (way (.run M) u) (.run (u.foldl (fun M s => s.onMoments M) M)) := by
  induction u with
  | nil => exact fun M => .refl _
  | cons m u ih => exact fun M => (One.way (.begins M m) u).trans (ih _)

/-- To perform several alternatives on a run is to have the run on which they have been performed. -/
theorem several_run (S : CoherentSum n) (ne : S ≠ []) (M : Moments n) :
    One (several (.run M) S) (.run (S.onMoments M)) := by
  induction S with
  | nil => exact absurd rfl ne
  | cons u S ih =>
    cases S with
    | nil =>
      have : CoherentSum.onMoments [u] M = u.foldl (fun M s => s.onMoments M) M := by
        funext a; simp [CoherentSum.onMoments]
      rw [this]; exact way_run u M
    | cons v S =>
      have : CoherentSum.onMoments (u :: v :: S) M = fun a =>
          u.foldl (fun M s => s.onMoments M) M a ++ CoherentSum.onMoments (v :: S) M a := by
        funext a; simp [CoherentSum.onMoments]
      rw [this]
      exact (One.beside (way_run u M) (ih (List.cons_ne_nil _ _))).trans (.together _ _)

end Paper50.OneDrawing
end

section
open Matrix Complex Filter Topology

namespace Paper50.OneDrawing

open Paper50.InOrder (amplitude_process amplitude_room amplitude_round)

variable {n : ℕ}

/-! ## The amplitude that remains with each page -/

/-- The amplitude that remains at each strip if the questions in `Y` are answered yes and the others no. -/
noncomputable def leaves : ∀ {n : ℕ}, Act n → Finset ℕ → Fin n → ℂ
  | _, .run M, _ => M.amplitude
  | _, .move p m, Y => m.matrix *ᵥ leaves p Y
  | _, .beside p q, Y => leaves p Y + leaves q Y
  | _, .room p b, Y => b.insertNth (α := fun _ => ℂ) 0 (leaves p Y)
  | _, .ask p i c, Y => if i ∈ Y then Pi.single c (leaves p Y c) else Function.update (leaves p Y) c 0

theorem move_run (m : Move n) (M : Moments n) : Moments.amplitude (m.onMoments M) = m.matrix *ᵥ M.amplitude := by
  funext a
  have := amplitude_process [m] M a
  simpa [Paper50.matrix, Moments.amplitude] using this

theorem leaves_way (u : Process n) : ∀ (p : Act n) (Y : Finset ℕ), leaves (way p u) Y = matrix u *ᵥ leaves p Y := by
  induction u with
  | nil => intro p Y; simp [way, Paper50.matrix]
  | cons m u ih =>
    intro p Y
    have : matrix (m :: u) = matrix u * m.matrix := by simp [Paper50.matrix]
    rw [this, ← Matrix.mulVec_mulVec]
    exact ih (p.move m) Y

theorem ids_way (u : Process n) : ∀ p : Act n, ids (way p u) = ids p := by
  induction u with
  | nil => exact fun p => rfl
  | cons m u ih => exact fun p => ih (p.move m)

theorem ids_several (S : CoherentSum n) (ne : S ≠ []) (p : Act n) : ids (several p S) = ids p := by
  induction S with
  | nil => exact absurd rfl ne
  | cons u S ih =>
    cases S with
    | nil => exact ids_way u p
    | cons v S =>
      show ids (way p u) ∪ ids (several p (v :: S)) = ids p
      rw [ids_way, ih (List.cons_ne_nil _ _), Finset.union_self]

/-- Processes that act identically on every run have the same matrix. -/
theorem same_matrix {u v : Process n}
    (h : ∀ M : Moments n, u.foldl (fun M s => s.onMoments M) M = v.foldl (fun M s => s.onMoments M) M) :
    matrix u = matrix v := by
  ext a b
  let M : Moments n := fun d => if d = b then [(true, true)] else []
  have amp : M.amplitude = Pi.single b (1 + I) := by
    funext d
    by_cases q : d = b
    · subst q; simp [M, Moments.amplitude, z]
    · simp [M, Moments.amplitude, q]
  have e : (matrix u *ᵥ M.amplitude) a = (matrix v *ᵥ M.amplitude) a := by
    rw [← amplitude_process, ← amplitude_process, h]
  rw [amp, Matrix.mulVec_single, Matrix.mulVec_single] at e
  have ne : (1 + I : ℂ) ≠ 0 := fun x => by simp [Complex.ext_iff] at x
  simpa [ne] using e

theorem step_apply (c : Fin n) (v : Fin n → ℂ) (a : Fin n) :
    ((Move.step c).matrix *ᵥ v) a = (if a = c then I else 1) * v a := by
  simp [Move.matrix, Matrix.mulVec_diagonal]

theorem swap_apply' (a b : Fin n) (v : Fin n → ℂ) (d : Fin n) :
    ((Move.swap a b).matrix *ᵥ v) d = v (Equiv.swap a b d) := by
  simp [Move.matrix, Matrix.mulVec, dotProduct]

/-- **Courses that are equal by the rules put the same questions and leave the same amplitudes with every page.** -/
theorem one_leaves_the_same {p q : Act n} (h : One p q) : ids p = ids q ∧ ∀ Y, leaves p Y = leaves q Y := by
  induction h with
  | refl p => exact ⟨rfl, fun _ => rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, fun Y => (ih.2 Y).symm⟩
  | trans _ _ a b => exact ⟨a.1.trans b.1, fun Y => (a.2 Y).trans (b.2 Y)⟩
  | move m _ ih => exact ⟨ih.1, fun Y => by simp only [leaves, ih.2 Y]⟩
  | beside _ _ a b => exact ⟨by simp only [ids, a.1, b.1], fun Y => by simp only [leaves, a.2 Y, b.2 Y]⟩
  | room b _ ih => exact ⟨ih.1, fun Y => by simp only [leaves, ih.2 Y]⟩
  | ask i c _ ih => exact ⟨by simp only [ids, ih.1], fun Y => by simp only [leaves, ih.2 Y]⟩
  | begins M m => exact ⟨rfl, fun Y => (move_run m M).symm⟩
  | together M M' =>
    exact ⟨by simp [ids], fun Y => by funext a; simp [leaves, Moments.amplitude]⟩
  | unvisited M b => exact ⟨rfl, fun Y => (amplitude_room M b).symm⟩
  | same_way p u v h => exact ⟨by rw [ids_way, ids_way], fun Y => by rw [leaves_way, leaves_way, same_matrix h]⟩
  | crossing M a there => exact ⟨rfl, fun Y => amplitude_round M a⟩
  | apart p m i c h =>
    refine ⟨rfl, fun Y => ?_⟩
    simp only [leaves]
    split_ifs
    all_goals
      funext d
      cases m with
      | step a =>
        have ne : c ≠ a := fun e => h e.symm
        by_cases q : d = c
        · subst q; simp [step_apply, ne]
        · simp [step_apply, q]
      | swap a b =>
        simp only [Touches, not_or] at h
        have fc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne (Ne.symm h.1) (Ne.symm h.2)
        have iff : Equiv.swap a b d = c ↔ d = c :=
          ⟨fun e => (Equiv.swap a b).injective (e.trans fc.symm), fun e => e ▸ fc⟩
        simp only [swap_apply', Pi.single_apply, Function.update_apply, iff, fc]
  | own_step p i c =>
    refine ⟨rfl, fun Y => ?_⟩
    simp only [leaves]
    split_ifs
    all_goals
      funext d
      by_cases q : d = c
      · subst q; simp [step_apply]
      · simp [step_apply, q]
  | to_each p q i c =>
    refine ⟨by simp only [ids, Finset.insert_union_distrib], fun Y => ?_⟩
    simp only [leaves]
    split_ifs
    all_goals
      funext d
      by_cases q : d = c
      · subst q; simp
      · simp [q]
  | order_room p b i c =>
    refine ⟨rfl, fun Y => ?_⟩
    simp only [leaves]
    split_ifs
    all_goals
      funext j
      rcases Fin.eq_self_or_eq_succAbove b j with h | ⟨a, h⟩
      · subst h; simp [(Fin.succAbove_ne _ _).symm]
      · subst h; simp [Pi.single_apply, Function.update_apply]
  | order_ask p i j c d ij cd =>
    refine ⟨by simp only [ids, Finset.insert_comm], fun Y => ?_⟩
    simp only [leaves]
    split_ifs
    all_goals
      funext e
      by_cases x : e = c <;> by_cases y : e = d
      · exact absurd (x.symm.trans y) cd
      · subst x; simp [y, Ne.symm cd]
      · subst y; simp [x, cd]
      · simp [x, y]

/-! ## Lossless operations -/

theorem scales {S : CoherentSum n} (free : S.NoLoss) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : Fin n → ℂ, ∑ a, ‖(S.matrix *ᵥ v) a‖ ^ 2 = N * ∑ a, ‖v a‖ ^ 2 := by
  obtain ⟨N, pos, h⟩ := free
  refine ⟨N, pos, fun v => ?_⟩
  have q : ∀ w : Fin n → ℂ, ((∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : ((∑ a, ‖(S.matrix *ᵥ v) a‖ ^ 2 : ℝ) : ℂ) = ((N * ∑ a, ‖v a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, q, q, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp
  exact_mod_cast this

/-! ## Questions at several strips -/

def asks (ν : Fin n → ℕ) (p : Act n) (l : List (Fin n)) : Act n := l.foldl (fun p c => p.ask (ν c) c) p

theorem asks_one (ν : Fin n → ℕ) (l : List (Fin n)) : ∀ {p q : Act n}, One p q → One (asks ν p l) (asks ν q l) := by
  induction l with
  | nil => exact fun h => h
  | cons a l ih => exact fun h => ih (.ask _ _ h)

theorem asks_perm {ν : Fin n → ℕ} (hν : Function.Injective ν) {l l' : List (Fin n)} (h : l.Perm l') :
    l.Nodup → ∀ p : Act n, One (asks ν p l) (asks ν p l') := by
  induction h with
  | nil => exact fun _ p => .refl _
  | cons a _ ih => exact fun hn p => ih (List.nodup_cons.1 hn).2 _
  | swap a b l =>
    intro hn p
    have ab : b ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)
    exact asks_one ν l (.order_ask p _ _ _ _ (fun e => ab (hν e)) ab)
  | trans h _ ih ih' => exact fun hn p => (ih hn p).trans (ih' (h.nodup_iff.1 hn) p)

theorem rest_is_new {ν : Fin n → ℕ} (hν : Function.Injective ν) (M : Moments n) (c : Fin n) :
    ∀ a ∈ (List.finRange n).erase c, ν a ∉ ids ((Act.run M).ask (ν c) c) := by
  intro a ha h
  simp only [ids, Finset.mem_insert, Finset.notMem_empty, or_false] at h
  exact (List.Nodup.mem_erase_iff (List.nodup_finRange n)).1 ha |>.1 (hν h)

end Paper50.OneDrawing
end

open Paper50.OneDrawing in
#print axioms question_and_several
open Paper50.OneDrawing in
#print axioms several_run
open Paper50.OneDrawing in
#print axioms one_leaves_the_same
