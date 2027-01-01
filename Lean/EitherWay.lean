/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhyPairs

/-!
# What the third condition on a contained system does, and what it does not

`WhyPairs` asks three things of a member that is held on a page, that is, of a system that is contained in a larger one: that its runs go there one after another, that merged runs scored alike by themselves are scored alike there, and that to turn all of the member once is to turn the page once. From these the tensor product follows.

Here the third condition is left out. The number of rings is the same: the page has a ring for each pair, some whole number of times over (`a_ring_for_each_pair`). The third condition says only which way round the member goes. Without it a member may be held turning the other way, three turns for each one (`it_can_go_the_other_way`, `one_each_way`). In the paper's words, the complex structure may then be the conjugate one.

The first part repeats the proof of `WhyPairs` with the third condition gone from the definition, to show that it is not used there.
-/

set_option autoImplicit false

open Matrix Complex
open scoped Kronecker

namespace Minimal.Stages

variable [Movers] {m n N : ℕ}

/-- **a member held on a page,** with nothing said of which way round it goes: `Held` of `WhyPairs` without its last condition -/
structure Loose (m N : ℕ) where
  go : Run m → Run N
  still : ∀ x, run (go []) x = x
  in_turn : ∀ u v x, run (go (u ++ v)) x = run (go v) (run (go u) x)
  as_alone : ∀ S S' : Merged m, (∀ E P, scores E S P = scores E S' P) → ∀ E P, scores E (S.map go) P = scores E (S'.map go) P

/-- every member held in the sense of `WhyPairs` is one -/
def Held.loose (A : Held m N) : Loose m N := ⟨A.go, A.still, A.in_turn, A.as_alone⟩

/-- two members' runs go in either order -/
def InEitherOrder (A : Loose m N) (B : Loose n N) : Prop := ∀ u v x, run (B.go v) (run (A.go u) x) = run (A.go u) (run (B.go v) x)

namespace Loose

variable (A : Loose m N)

theorem mat_go {S S' : Merged m} (h : mat S = mat S') : mat (S.map A.go) = mat (S'.map A.go) := ((runs N).told _ _).1 (A.as_alone S S' (((runs m).told S S').2 h))

theorem go_nil : mat1 (A.go []) = 1 := by rw [← mat1_nil (n := N)]; exact mat1_of_run fun x => A.still x

theorem go_append (u v : Run m) : mat1 (A.go (u ++ v)) = mat1 (A.go v) * mat1 (A.go u) := by rw [← mat1_append]; exact mat1_of_run fun x => by rw [A.in_turn, run_append]

theorem mat_cons (u : Run N) (S : Merged N) : mat (u :: S) = mat1 u + mat S := by simp [mat]

theorem go_then (S V : Merged m) : mat ((andThen S V).map A.go) = mat (V.map A.go) * mat (S.map A.go) := by
  have one : ∀ u, mat ((V.map (u ++ ·)).map A.go) = mat (V.map A.go) * mat1 (A.go u) := fun u => by
    induction V with
    | nil => simp [mat]
    | cons v V ih => simp only [List.map_cons] at ih ⊢; rw [mat_cons, mat_cons, ih, A.go_append, Matrix.add_mul]
  induction S with
  | nil => simp [mat, andThen]
  | cons u S ih => rw [show andThen (u :: S) V = V.map (u ++ ·) ++ andThen S V from rfl, List.map_append, mat_append, one, ih, List.map_cons, mat_cons, Matrix.mul_add]

/-- what the member's matrices are there -/
noncomputable def there : Matrix (Fin m) (Fin m) GaussianInt →+ Matrix (Fin N) (Fin N) ℂ :=
  AddMonoidHom.mk' (fun G => (1 / 2 : ℂ) • mat ((Held.pick G).map A.go)) fun G G' => by
    rw [← smul_add, ← mat_append, ← List.map_append]
    congr 1; refine A.mat_go ?_
    rw [mat_append, Held.pick_is, Held.pick_is, Held.pick_is, ← smul_add]; congr 1; ext i j; simp

theorem there_is {S : Merged m} {G : Matrix (Fin m) (Fin m) GaussianInt} (h : mat S = (2 : ℂ) • G.map GaussianInt.toComplex) : A.there G = (1 / 2 : ℂ) • mat (S.map A.go) := by
  show (1 / 2 : ℂ) • mat ((Held.pick G).map A.go) = _
  rw [A.mat_go ((Held.pick_is G).trans h.symm)]

theorem there_one : A.there 1 = 1 := by
  rw [A.there_is (S := [[], []]) (by simp [mat, mat1_nil, two_smul]), show mat ([[], []].map A.go) = (2 : ℂ) • mat1 (A.go []) by simp [mat, two_smul], A.go_nil, smul_smul]; norm_num

theorem there_mul (G G' : Matrix (Fin m) (Fin m) GaussianInt) : A.there (G * G') = A.there G * A.there G' := by
  have h : mat (andThen (Held.pick G') (Held.pick G)) = mat (Held.pick (G * G') ++ Held.pick (G * G')) := by
    rw [mat_andThen, mat_append, Held.pick_is, Held.pick_is, Held.pick_is, Matrix.smul_mul, Matrix.mul_smul, ← two_smul ℂ ((2 : ℂ) • _), show (G * G').map GaussianInt.toComplex = G.map GaussianInt.toComplex * G'.map GaussianInt.toComplex from Matrix.map_mul]
  have q := A.mat_go h
  rw [go_then, List.map_append, mat_append] at q
  rw [A.there_is (Held.pick_is G), A.there_is (Held.pick_is G'), A.there_is (Held.pick_is (G * G')), Matrix.smul_mul, Matrix.mul_smul, q, ← two_smul ℂ (mat _), smul_smul, smul_smul]; norm_num

theorem there_star (G : Matrix (Fin m) (Fin m) GaussianInt) : A.there Gᴴ = (A.there G)ᴴ := by
  have one : ∀ u v : Run m, mat1 v = (mat1 u)ᴴ → mat1 (A.go v) = (mat1 (A.go u))ᴴ := fun u v h => by
    have q : mat1 (A.go v) * mat1 (A.go u) = 1 := by
      rw [← A.go_append, ← A.go_nil]
      have := A.mat_go (S := [u ++ v]) (S' := [[]]) (by rw [mat_single, mat_single, mat1_append, h, mat1_unitary, mat1_nil])
      simpa [mat] using this
    calc mat1 (A.go v) = mat1 (A.go v) * (mat1 (A.go u) * (mat1 (A.go u))ᴴ) := by rw [mul_eq_one_comm.1 (mat1_unitary _), Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, q, Matrix.one_mul]
  have all : ∀ S : Merged m, ∃ S', mat S' = (mat S)ᴴ ∧ mat (S'.map A.go) = (mat (S.map A.go))ᴴ := fun S => by
    induction S with
    | nil => exact ⟨[], by simp [mat], by simp [mat]⟩
    | cons u S ih =>
      obtain ⟨S', h, h'⟩ := ih; obtain ⟨v, -, hv⟩ := (runs m).back u
      refine ⟨v :: S', ?_, ?_⟩
      · rw [show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run m) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], h, hv, conjTranspose_add]
      · rw [List.map_cons, List.map_cons, show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], show ∀ (u : Run N) S, mat (u :: S) = mat1 u + mat S from fun _ _ => by simp [mat], h', one u v hv, conjTranspose_add]
  obtain ⟨S', h, h'⟩ := all (Held.pick G)
  rw [A.there_is (S := S') ?_, h', A.there_is (Held.pick_is G), conjTranspose_smul]
  · congr 1; simp
  · rw [h, Held.pick_is, conjTranspose_smul]; congr 1
    · simp
    · ext i j; simp [GaussianInt.toComplex_star]

/-- the units of the member -/
noncomputable def e (i j : Fin m) : Matrix (Fin N) (Fin N) ℂ := A.there (single i j 1)

theorem e_mul (i j k l : Fin m) : A.e i j * A.e k l = if j = k then A.e i l else 0 := by
  rw [e, e, ← there_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]; rfl
  · rw [single_mul_single_of_ne (h := h), map_zero]

theorem e_star (i j : Fin m) : (A.e i j)ᴴ = A.e j i := by rw [e, ← there_star, conjTranspose_single]; simp [e]

theorem e_sum : ∑ i, A.e i i = 1 := by
  simp only [e]
  rw [← map_sum, ← A.there_one]; congr 1
  ext i j : 1; rw [Matrix.sum_apply, one_apply, Finset.sum_eq_single i (fun b _ q => by simp [q]) (by simp)]; simp [single_apply]

end Loose

theorem free_units' (A : Loose m N) (B : Loose n N) (free : InEitherOrder A B) (i j : Fin m) (k l : Fin n) : A.e i j * B.e k l = B.e k l * A.e i j := by
  have runs' : ∀ u v, mat1 (A.go u) * mat1 (B.go v) = mat1 (B.go v) * mat1 (A.go u) := fun u v => by
    rw [← mat1_append, ← mat1_append]; exact mat1_of_run fun x => by rw [run_append, run_append, free]
  have all : ∀ (S : Merged m) (V : Merged n), mat (S.map A.go) * mat (V.map B.go) = mat (V.map B.go) * mat (S.map A.go) := fun S V => by
    have one : ∀ u, mat1 (A.go u) * mat (V.map B.go) = mat (V.map B.go) * mat1 (A.go u) := fun u => by
      induction V with
      | nil => simp [mat]
      | cons v V ih => rw [List.map_cons, Loose.mat_cons, Matrix.mul_add, Matrix.add_mul, ih, runs']
    induction S with
    | nil => simp [mat]
    | cons u S ih => rw [List.map_cons, Loose.mat_cons, Matrix.mul_add, Matrix.add_mul, ih, one]
  rw [Loose.e, Loose.e, A.there_is (Held.pick_is _), B.there_is (Held.pick_is _), Matrix.smul_mul, Matrix.mul_smul, all, Matrix.smul_mul, Matrix.mul_smul]

/-- **The number of rings doesn't need the third condition.** Two members held on one page, each going whichever way round, whose runs go in either order. The page has a ring for each pair, some whole number of times over -/
theorem a_ring_for_each_pair (A : Loose m N) (B : Loose n N) (free : InEitherOrder A B) (hm : 0 < m) (hn : 0 < n) : ∃ k, N = m * n * k := by
  have c := free_units' A B free
  let i0 : Fin m := ⟨0, hm⟩; let j0 : Fin n := ⟨0, hn⟩
  set P := A.e i0 i0 * B.e j0 j0 with hP
  obtain ⟨k, C, c1, c2⟩ := columns P (by rw [hP, conjTranspose_mul, A.e_star, B.e_star, c]) (by
    calc P * P = A.e i0 i0 * (B.e j0 j0 * A.e i0 i0) * B.e j0 j0 := by simp only [hP, Matrix.mul_assoc]
      _ = (A.e i0 i0 * A.e i0 i0) * (B.e j0 j0 * B.e j0 j0) := by rw [← c]; simp only [Matrix.mul_assoc]
      _ = P := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl])
  have tP : P.trace = k := by rw [← c2, trace_mul_comm, c1, trace_one, Fintype.card_fin]
  have same : ∀ i j, (A.e i i * B.e j j).trace = k := fun i j => by
    have a : A.e i i * B.e j j = (A.e i i0 * B.e j j0) * (A.e i0 i * B.e j0 j) := by
      calc A.e i i * B.e j j = (A.e i i0 * A.e i0 i) * (B.e j j0 * B.e j0 j) := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl]
        _ = A.e i i0 * (A.e i0 i * B.e j j0) * B.e j0 j := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [c]; simp only [Matrix.mul_assoc]
    have b : (A.e i0 i * B.e j0 j) * (A.e i i0 * B.e j j0) = P := by
      calc _ = A.e i0 i * (B.e j0 j * A.e i i0) * B.e j j0 := by simp only [Matrix.mul_assoc]
        _ = (A.e i0 i * A.e i i0) * (B.e j0 j * B.e j j0) := by rw [← c]; simp only [Matrix.mul_assoc]
        _ = P := by rw [A.e_mul, B.e_mul, if_pos rfl, if_pos rfl]
    rw [a, trace_mul_comm, b, tP]
  refine ⟨k, ?_⟩
  have t : (1 : Matrix (Fin N) (Fin N) ℂ).trace = ∑ i, ∑ j, (A.e i i * B.e j j).trace := by
    have q : (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ i, ∑ j, A.e i i * B.e j j := by rw [← Finset.sum_mul_sum, A.e_sum, B.e_sum, Matrix.one_mul]
    rw [q]; simp only [trace_sum]
  simp only [same, trace_one, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  have : (N : ℂ) = ((m * n * k : ℕ) : ℂ) := by rw [t]; push_cast; ring
  exact_mod_cast this

/-! ## The other way round -/

/-- a step done the other way round: three turns for one, and the movers as they are -/
def backStep : Simple.Step n (Movers.many n) → Run n
  | .inl r => [.inl r, .inl r, .inl r]
  | .inr j => [.inr j]

theorem mat1_back (u : Run n) : mat1 (u.flatMap backStep) = (mat1 u).map (starRingEnd ℂ) := by
  have one : ∀ s : Simple.Step n (Movers.many n), mat1 (backStep s) = (mat1 [s]).map (starRingEnd ℂ) := fun s => by
    rcases s with r | j
    · have d : mat1 ([.inl r] : Run n) = diagonal fun a => if a = r then I else 1 := by simp [mat1, line, Simple.M1]
      rw [show backStep (.inl r : Simple.Step n (Movers.many n)) = [.inl r] ++ ([.inl r] ++ [.inl r]) from rfl, mat1_append, mat1_append, d, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext a b; rw [map_apply, diagonal_apply, diagonal_apply]
      by_cases h : a = b
      · subst h; by_cases q : a = r <;> simp [q]
      · simp [h]
    · ext a b; simp [backStep, mat1, line, Simple.M1, map_apply, apply_ite]
  induction u with
  | nil => ext a b; simp [mat1_nil, one_apply, apply_ite]
  | cons s u ih =>
    rw [List.flatMap_cons, mat1_append, ih, one, show s :: u = [s] ++ u from rfl, mat1_append, Matrix.map_mul]

/-- **a member held on its own page the other way round.** It keeps every condition but the last: to turn all of the member once is to turn the page three times, and not once -/
theorem it_can_go_the_other_way (hn : 0 < n) : ∃ A : Loose n n, (∀ x, run (A.go (knock n)) x = fun r => Simple.turn^[3] (x r)) ∧ ¬ ∀ x, run (A.go (knock n)) x = fun r => Simple.turn (x r) := by
  have mb : ∀ S : Merged n, mat (S.map fun u => u.flatMap backStep) = (mat S).map (starRingEnd ℂ) := fun S => by
    induction S with
    | nil => ext a b; simp [mat]
    | cons u S ih =>
      rw [List.map_cons, Loose.mat_cons, Loose.mat_cons, ih, mat1_back]; ext a b; simp [Matrix.map_apply, Matrix.add_apply]
  let A : Loose n n := ⟨fun u => u.flatMap backStep, fun x => rfl, fun u v x => by rw [List.flatMap_append, run_append], fun S S' h => ((runs n).told _ _).2 (by rw [mb, mb, ((runs n).told S S').1 h])⟩
  have back : ∀ x, run (A.go (knock n)) x = fun r => Simple.turn^[3] (x r) := fun x => vec_injective (by
    rw [vec_run, show mat1 (A.go (knock n)) = (mat1 (knock n)).map (starRingEnd ℂ) from mat1_back _, mat1_knock]
    funext r
    rw [show ((I • (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ)) = (-I) • 1 by ext a b; by_cases h : a = b <;> simp [map_apply, h], smul_mulVec, one_mulVec]
    show -I * Simple.val (x r) = Simple.val (Simple.turn^[3] (x r))
    rw [val_ons, I_pow_three])
  refine ⟨A, back, fun q => ?_⟩
  have := congrFun ((back fun _ => (true, true)).symm.trans (q _)) ⟨0, hn⟩
  revert this; decide

/-- **so the third condition is what has two members go the same way round.** Without it, two members can be held on one page with a ring for each pair, in either order, the one going once round while the other goes back: three turns for its one -/
theorem one_each_way (m n : ℕ) : ∃ (A : Loose m (m * n)) (B : Loose n (m * n)), InEitherOrder A B ∧ (∀ x, run (A.go (knock m)) x = fun r => Simple.turn (x r)) ∧ ∀ x, run (B.go (knock n)) x = fun r => Simple.turn^[3] (x r) := by
  obtain ⟨A, B, free, -, -⟩ := there_they_are m n
  have mb : ∀ S : Merged n, mat (S.map fun u => u.flatMap backStep) = (mat S).map (starRingEnd ℂ) := fun S => by
    induction S with
    | nil => ext a b; simp [mat]
    | cons u S ih =>
      rw [List.map_cons, Loose.mat_cons, Loose.mat_cons, ih, mat1_back]; ext a b; simp [Matrix.map_apply, Matrix.add_apply]
  let B' : Loose n (m * n) := ⟨fun u => B.go (u.flatMap backStep), fun x => B.still x, fun u v x => by rw [List.flatMap_append, B.in_turn], fun S S' h => by
    have := B.as_alone (S.map fun u => u.flatMap backStep) (S'.map fun u => u.flatMap backStep) (((runs n).told _ _).2 (by rw [mb, mb, ((runs n).told S S').1 h]))
    rw [List.map_map, List.map_map] at this; exact this⟩
  refine ⟨A.loose, B', fun u v x => free _ _ _, A.one_turn, fun x => ?_⟩
  have three : ∀ x, run ((knock n).flatMap backStep) x = run (knock n) (run (knock n) (run (knock n) x)) := fun x => vec_injective (by
    rw [vec_run, vec_run, vec_run, vec_run, mat1_back, mat1_knock]; ext r
    rw [show ((I • (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ)) = (-I) • 1 by ext a b; by_cases h : a = b <;> simp [Matrix.map_apply, h]]
    simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
    linear_combination (-I * vec x r) * I_mul_I)
  have same : mat1 (B.go ((knock n).flatMap backStep)) = mat1 (B.go (knock n ++ (knock n ++ knock n))) := by
    have := (((runs (m * n)).told _ _).1 (B.as_alone [(knock n).flatMap backStep] [knock n ++ (knock n ++ knock n)] (((runs n).told _ _).2 (by
      rw [mat_single, mat_single]; exact mat1_of_run fun x => by rw [three, run_append, run_append]))))
    simpa [mat] using this
  show run (B.go ((knock n).flatMap backStep)) x = _
  have e : run (B.go ((knock n).flatMap backStep)) x = run (B.go (knock n ++ (knock n ++ knock n))) x := vec_injective (by rw [vec_run, vec_run, same])
  rw [e, B.in_turn, B.in_turn, B.one_turn, B.one_turn, B.one_turn]; rfl

end Minimal.Stages
#print axioms Minimal.Stages.a_ring_for_each_pair
#print axioms Minimal.Stages.it_can_go_the_other_way
#print axioms Minimal.Stages.one_each_way
