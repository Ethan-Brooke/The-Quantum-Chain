/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import CombinationsOfRows

/-!
# A page that never occurs at a strip never occurs at a part of it

Let each strip be divided by a lossless operation between itself and one further strip of its own, which carried no way.
Let every page that occurs anywhere have a way at the strip `s` before the division. If a page never occurs at `s`, then it
never occurs at the part of `s` that remains there (`a_part`).

**Proof.** Consider two courses.

1. First a question is put at each of the other strips. Then all strips are divided, a question is put at the part of
   `s`, and the division is reversed. A page with the answer yes at another strip has no way at the part of `s`. A page
   with no such answer was at `s`, where by assumption it does not occur.
2. First all strips are divided, and a question is put at the part of `s`. Then the division is reversed, and the
   questions are put at the other strips.

Both courses have the same questions and the same amplitudes at every strip, and the same pages occur in both, although not
necessarily at the same strips. By `same_shares` they have the same relative frequencies. In the second course the questions at the other strips come last and do not change the relative
frequency at the part of `s`.

The division `divide n a b c d` has the multiplier `a² + b² + c² + d²`. By Lagrange's theorem every positive integer is of
this form. The division of each strip with a separate further strip was proposed, and carried out for the multiplier 3, by
other AI sessions of this project.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G num_mul num_add num_zero num_sum num_nat num_star)
open Classical

variable {n m : ℕ}

/-! ## Courses with equal amplitudes -/

theorem pages_ways (X : Course n) {F : List (Doing n)} (ne : F ≠ []) (Z : Finset ℕ) :
    (∃ u, There (draw (act (X.ways (ops F)))) Z u) ↔ ∃ u, There (draw (act X)) Z u := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨P, -, h⟩ := (there_ops ne (act X) Z u).1 h
    exact ⟨_, h⟩
  · rintro ⟨u, h⟩
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil F ne
    exact ⟨P.src.symm u, (there_ops ne (act X) Z _).2 ⟨P, hP, by rw [Equiv.apply_symm_apply]; exact h⟩⟩

/-- **Two courses with the same questions and equal amplitudes at each strip, and in which the same pages occur, have
equal relative frequencies.** -/
theorem same_shares {C D : Course n} (pC : Proper C) (pD : Proper D) (lC : Left C) (lD : Left D) (i : ids (act C) = ids (act D))
    (t : ∀ Z u, tally (draw (act C)) Z u = tally (draw (act D)) Z u) (w : ∀ Z, (∃ u, There (draw (act C)) Z u) ↔ ∃ u, There (draw (act D)) Z u) :
    Sure fun O => ∀ T : Finset ℕ → Prop, pageShare O C T = pageShare O D T := by
  let U : Finset (Fin n) := Finset.univ
  have ne2 : twiceF n ≠ [] := by simp [twiceF]
  have p2 : ∀ {E : Course n}, Proper E → Proper ((E.ways (ops (mixF U))).ways (ops (twiceF n))) := fun p =>
    ⟨⟨p, ops_ne (mixF_ne U), mixF_free U⟩, ops_ne ne2, twiceF_free⟩
  refine sure_link (.ways _ (.ways _ .now)) (.ways _ (.ways _ .now)) (p2 pC) (p2 pD) ⟨?_, ?_⟩ i lC lD
  · rw [ids_ways _ (ops_ne ne2), ids_ways _ (ops_ne ne2), ids_ways _ (ops_ne (mixF_ne U)), ids_ways _ (ops_ne (mixF_ne U)), i]
  · show Calc (draw (several (act (C.ways _)) _)) (draw (several (act (D.ways _)) _))
    rw [draw_twice, draw_twice]
    refine one_when_doubled (fun Z c => by rw [tally_mix, tally_mix, t]) fun Z c => ?_
    have h : ∀ E : Course n, There (draw (act (E.ways (ops (mixF U))))) Z c ↔ ∃ u, There (draw (act E)) Z u := fun E => by
      rw [there_mix]; simp only [U, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun h => ⟨c, h⟩) id, .inr⟩
    rw [h, h, w]

/-! ## Amplitudes and ways after questions at several strips -/

theorem tally_each {ν : Fin n → ℕ} {l : List (Fin n)} {p : Course n} (new : ∀ c, ν c ∉ ids (act p)) (W : Finset ℕ) (u : Fin n) :
    tally (draw (act (askEach ν p l))) W u = if u ∈ l then (if ν u ∈ W then tally (draw (act p)) (W.erase (ν u)) u else 0) else tally (draw (act p)) W u := by
  rw [act_each, draw_asks]
  have f : ∀ w ∈ draw (act p), ν u ∉ w.yes := fun w hw h => new u (yes_in _ w hw h)
  by_cases h : u ∈ l
  · rw [if_pos h]
    by_cases q : ν u ∈ W
    · rw [if_pos q, tally, tally, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
      by_cases e : w.strip = u
      · subst e
        have : insert (ν w.strip) w.yes = W ↔ w.yes = W.erase (ν w.strip) :=
          ⟨fun h => by rw [← h, Finset.erase_insert (f w hw)], fun h => by rw [h, Finset.insert_erase q]⟩
        simp [h, askAll, this]
      · by_cases e' : w.strip ∈ l <;> simp [e, e', askAll]
    · rw [if_neg q, tally]
      refine List.sum_eq_zero fun x hx => ?_
      rw [List.map_map] at hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      refine if_neg ?_
      rintro ⟨h1, h2⟩
      beta_reduce at h1 h2
      by_cases e' : w.strip ∈ l
      · rw [if_pos e'] at h1 h2
        have h2' : w.strip = u := h2
        exact q (by rw [← h1, ← h2']; exact Finset.mem_insert_self _ _)
      · rw [if_neg e'] at h2; exact e' (h2 ▸ h)
  · rw [if_neg h, tally, tally, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    by_cases e : w.strip = u
    · subst e; simp [h]
    · by_cases e' : w.strip ∈ l <;> simp [e, e', askAll]

theorem there_each {ν : Fin n → ℕ} {l : List (Fin n)} {p : Course n} (new : ∀ c, ν c ∉ ids (act p)) (W : Finset ℕ) (u : Fin n) :
    There (draw (act (askEach ν p l))) W u ↔ if u ∈ l then (ν u ∈ W ∧ There (draw (act p)) (W.erase (ν u)) u) else There (draw (act p)) W u := by
  rw [act_each, draw_asks]
  constructor
  · rintro ⟨v, hv, e1, e2⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have f : ν w.strip ∉ w.yes := fun h => new _ (yes_in _ w hw h)
    by_cases e' : w.strip ∈ l
    · rw [if_pos e'] at e1 e2
      have e2' : w.strip = u := e2
      subst e2'
      have e1' : insert (ν w.strip) w.yes = W := e1
      rw [if_pos e']
      exact ⟨by rw [← e1']; exact Finset.mem_insert_self _ _, w, hw, by rw [← e1', Finset.erase_insert f], rfl⟩
    · rw [if_neg e'] at e1 e2
      subst e2
      rw [if_neg e']; exact ⟨w, hw, e1, rfl⟩
  · intro h
    by_cases q : u ∈ l
    · rw [if_pos q] at h
      obtain ⟨h1, w, hw, e1, e2⟩ := h
      refine ⟨_, List.mem_map_of_mem hw, ?_, ?_⟩
      · rw [if_pos (e2 ▸ q)]; show insert (ν w.strip) w.yes = W; rw [e2, e1, Finset.insert_erase h1]
      · rw [if_pos (e2 ▸ q)]; exact e2
    · rw [if_neg q] at h
      obtain ⟨w, hw, e1, e2⟩ := h
      refine ⟨_, List.mem_map_of_mem hw, ?_, ?_⟩ <;> rw [if_neg (e2 ▸ q)]
      · exact e1
      · exact e2

theorem there_asked {X : Course n} {k : ℕ} (hk : k ∉ ids (act X)) (c u : Fin n) (W : Finset ℕ) :
    There (draw (act (X.ask k c))) W u ↔ if u = c then (k ∈ W ∧ There (draw (act X)) (W.erase k) u) else There (draw (act X)) W u := by
  have := there_each (ν := fun _ : Fin n => k) (l := [c]) (p := X) (fun _ => hk) W u
  simpa [askEach] using this

/-! ## The division of each strip -/

/-- The exchange of each strip with the further strip that belongs to it. -/
def half (n : ℕ) : Equiv.Perm (Fin (n + n)) := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
theorem half_left (i : Fin n) : half n (Fin.castAdd n i) = Fin.natAdd n i := by simp [half]
theorem half_right (i : Fin n) : half n (Fin.natAdd n i) = Fin.castAdd n i := by simp [half, -Fin.natAdd_eq_addNat]
theorem half_symm : (half n).symm = half n := by
  ext1 s
  rw [Equiv.symm_apply_eq]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s
  · rw [half_left, half_right]
  · rw [half_right, half_left]

/-- The division of each strip. The fraction `a + b i` of a strip remains, and `-c + d i` passes to the further strip.
The last four operations of the list cancel in pairs. They ensure that ways are present for every page. -/
def divide (n a b c d : ℕ) : List (Doing (n + n)) :=
  List.replicate a ⟨1, fun _ => 0⟩ ++ List.replicate b ⟨1, Fin.addCases (fun _ => 1) fun _ => 3⟩ ++
    List.replicate c ⟨half n, Fin.addCases (fun _ => 0) fun _ => 2⟩ ++ List.replicate d ⟨half n, fun _ => 1⟩ ++
    [⟨1, fun _ => 0⟩, ⟨1, fun _ => 2⟩, ⟨half n, fun _ => 0⟩, ⟨half n, fun _ => 2⟩]

variable {a b c d : ℕ}

theorem divide_ne : divide n a b c d ≠ [] := by simp [divide]
theorem divide_src {P : Doing (n + n)} (h : P ∈ divide n a b c d) : P.src = 1 ∨ P.src = half n := by
  simp only [divide, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl) <;> simp
theorem divide_stays : ∃ P ∈ divide n a b c d, P.src = 1 := ⟨⟨1, fun _ => 0⟩, by simp [divide], rfl⟩
theorem divide_over : ∃ P ∈ divide n a b c d, P.src = half n := ⟨⟨half n, fun _ => 0⟩, by simp [divide], rfl⟩

theorem divide_left (z : Fin (n + n) → ℂ) (i : Fin n) : sums (divide n a b c d) z (Fin.castAdd n i) = (a + b * I) * z (Fin.castAdd n i) + (c + d * I) * z (Fin.natAdd n i) := by
  simp [sums, divide, half_left, -Fin.natAdd_eq_addNat]; ring
theorem divide_right (z : Fin (n + n) → ℂ) (i : Fin n) : sums (divide n a b c d) z (Fin.natAdd n i) = (a - b * I) * z (Fin.natAdd n i) + (-c + d * I) * z (Fin.castAdd n i) := by
  simp [sums, divide, half_right, pow_succ, -Fin.natAdd_eq_addNat]; ring
theorem one_symm' : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl
theorem divide_back_left (z : Fin (n + n) → ℂ) (i : Fin n) : sums ((divide n a b c d).map Doing.back) z (Fin.castAdd n i) = (a - b * I) * z (Fin.castAdd n i) + (-c - d * I) * z (Fin.natAdd n i) := by
  simp [sums, divide, Doing.back, one_symm', half_symm, half_left, pow_succ, -Fin.natAdd_eq_addNat]; ring
theorem divide_back_right (z : Fin (n + n) → ℂ) (i : Fin n) : sums ((divide n a b c d).map Doing.back) z (Fin.natAdd n i) = (a + b * I) * z (Fin.natAdd n i) + (c - d * I) * z (Fin.castAdd n i) := by
  simp [sums, divide, Doing.back, one_symm', half_symm, half_right, pow_succ, -Fin.natAdd_eq_addNat]; ring

theorem divide_back (z : Fin (n + n) → ℂ) : sums ((divide n a b c d).map Doing.back) (sums (divide n a b c d) z) = fun s => ((a * a + b * b + c * c + d * d : ℕ) : ℂ) * z s := by
  funext s
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s
  · rw [divide_back_left, divide_left, divide_right]; push_cast
    linear_combination (-(b : ℂ) * b - d * d) * z (Fin.castAdd n i) * I_mul_I
  · rw [divide_back_right, divide_left, divide_right]; push_cast
    linear_combination (-(b : ℂ) * b - d * d) * z (Fin.natAdd n i) * I_mul_I

/-! ## The theorem -/

section
variable {k : ℕ} {Y : Finset ℕ} {p : Course (n + n)}

theorem sums_sub (F : List (Doing m)) (y z : Fin m → ℂ) (s : Fin m) : sums F (fun a => y a - z a) s = sums F y s - sums F z s := by
  induction F with
  | nil => simp [sums]
  | cons P F ih => simp only [sums, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem absent_left {n : ℕ} {r : Row n} {Z : Finset ℕ} {c : Fin n} (h : ¬ There r Z c) : tally r Z c = 0 := by
  rw [tally_counts]; simp [not_there_count h]

/-- The reversed division is lossless as well. -/
theorem divide_back_free (N0 : 0 < a * a + b * b + c * c + d * d) : (ops ((divide n a b c d).map Doing.back)).NoLoss := by
  have h1 := ops_agree (divide n a b c d)
  have h2 := ops_agree ((divide n a b c d).map Doing.back)
  have e : (ops ((divide n a b c d).map Doing.back)).matrix = (ops (divide n a b c d)).matrixᴴ := Matrix.toLin'.injective (LinearMap.ext fun z => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h2.mat, h1.back])
  have N1 : ((a * a + b * b + c * c + d * d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have w : (ops (divide n a b c d)).matrixᴴ * (ops (divide n a b c d)).matrix = ((a * a + b * b + c * c + d * d : ℕ) : ℂ) • 1 := Matrix.toLin'.injective (LinearMap.ext fun z => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, h1.mat, h1.back, divide_back, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl)
  refine ⟨_, N0, ?_⟩
  rw [e, Matrix.conjTranspose_conjTranspose]
  have one : (((a * a + b * b + c * c + d * d : ℕ) : ℂ)⁻¹ • (ops (divide n a b c d)).matrixᴴ) * (ops (divide n a b c d)).matrix = 1 := by
    rw [Matrix.smul_mul, w, smul_smul, inv_mul_cancel₀ N1, one_smul]
  have two := mul_eq_one_comm.1 one
  rw [Matrix.mul_smul] at two
  rw [← two, smul_smul, mul_inv_cancel₀ N1, one_smul]

/-- The amplitude that results at each strip when the division is reversed for a unit amplitude at the part of `s`. -/
noncomputable def returns (n a b c d : ℕ) (s : Fin n) (u : Fin (n + n)) : ℂ := sums ((divide n a b c d).map Doing.back) (fun a => if a = Fin.castAdd n s then 1 else 0) u

theorem returns_none {s : Fin n} {u : Fin (n + n)} (h : u ≠ Fin.castAdd n s) (h' : u ≠ Fin.natAdd n s) : returns n a b c d s u = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
  have : Q.back.src = Q.src.symm := rfl
  rw [this]
  beta_reduce
  rcases divide_src hQ with e | e
  · rw [e, one_symm', if_neg (by simpa using h), mul_zero]
  · rw [e, half_symm, if_neg (fun x => h' ?_), mul_zero]
    have := congrArg (half n).symm x
    rw [Equiv.symm_apply_apply, half_symm, half_left] at this; exact this

theorem sums_at (F : List (Doing m)) (t : Fin m) (x : ℂ) (u : Fin m) : sums F (fun a => if a = t then x else 0) u = x * sums F (fun a => if a = t then 1 else 0) u := by
  simp only [sums]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun P _ => ?_)
  split_ifs <;> ring

/-- The amplitudes after the division, a question at the part of `s`, and the reversed division. -/
theorem tally_there_and_back {q : Course (n + n)} (hk : k ∉ ids (act q)) {s : Fin n} (z : ∀ Z, tally (draw (act q)) Z (Fin.natAdd n s) = 0) (W : Finset ℕ) (u : Fin (n + n)) :
    tally (draw (act (((q.ways (ops (divide n a b c d))).ask k (Fin.castAdd n s)).ways (ops ((divide n a b c d).map Doing.back))))) W u =
      if k ∈ W then (a + b * I) * tally (draw (act q)) (W.erase k) (Fin.castAdd n s) * returns n a b c d s u
      else ((a * a + b * b + c * c + d * d : ℕ) : ℂ) * tally (draw (act q)) W u - (a + b * I) * tally (draw (act q)) W (Fin.castAdd n s) * returns n a b c d s u := by
  have ne := divide_ne (n := n) (a := a) (b := b) (c := c) (d := d)
  have ne' : (divide n a b c d).map Doing.back ≠ [] := by simpa using ne
  have hk' : k ∉ ids (act (q.ways (ops (divide n a b c d)))) := by rw [ids_ways _ (ops_ne ne)]; exact hk
  have t : ∀ Z v, tally (draw (act (q.ways (ops (divide n a b c d))))) Z v = sums (divide n a b c d) (tally (draw (act q)) Z) v := fun Z v => congrFun (tally_ops ne (act q) Z) v
  have t0 : ∀ Z, tally (draw (act (q.ways (ops (divide n a b c d))))) Z (Fin.castAdd n s) = (a + b * I) * tally (draw (act q)) Z (Fin.castAdd n s) := fun Z => by
    rw [t, divide_left, z]; ring
  refine (congrFun (tally_ops ne' (act ((q.ways (ops (divide n a b c d))).ask k (Fin.castAdd n s))) W) u).trans ?_
  by_cases h : k ∈ W
  · rw [if_pos h, returns, ← sums_at]
    congr 1; funext v
    rw [tally_asked _ hk', if_pos h]
    by_cases e : v = Fin.castAdd n s
    · rw [if_pos e, if_pos e, e, t0]
    · rw [if_neg e, if_neg e]
  · rw [if_neg h, returns, ← sums_at, ← congrFun (divide_back (tally (draw (act q)) W)) u, ← sums_sub]
    congr 1; funext v
    rw [tally_asked _ hk', if_neg h]
    by_cases e : v = Fin.castAdd n s
    · rw [if_pos e, if_pos e, e, ← t, t0, sub_self]
    · rw [if_neg e, if_neg e, t, sub_zero]

/-- **A page that never occurs at the strip `s` never occurs at the part of `s`.** The strips of `p` form two halves,
and the second half carries no way. Every page that occurs has a way at `s`. -/
theorem a_part (o : Ok p k Y) (blank : ∀ Z i, ¬ There (draw (act p)) Z (Fin.natAdd n i)) (s : Fin n) (full : ∀ Z u, There (draw (act p)) Z u → There (draw (act p)) Z (Fin.castAdd n s))
    (never : Sure fun O => hit O p k (Fin.castAdd n s) Y = 0) (N0 : 0 < a * a + b * b + c * c + d * d) :
    Sure fun O => hit O (p.ways (ops (divide n a b c d))) k (Fin.castAdd n s) Y = 0 := by
  set F := divide n a b c d with hF
  let F' := F.map Doing.back
  let s0 : Fin (n + n) := Fin.castAdd n s
  let s1 : Fin (n + n) := Fin.natAdd n s
  have Fne : F ≠ [] := divide_ne
  have Fne' : F' ≠ [] := by simpa [F'] using Fne
  have Ffree : (ops F).NoLoss := free_of_same N0 divide_back
  have Ffree' : (ops F').NoLoss := divide_back_free N0
  have src' : ∀ P ∈ F', P.src = 1 ∨ P.src = half n := fun P hP => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hP
    have : Q.back.src = Q.src.symm := rfl
    rw [this]
    rcases divide_src hQ with e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr half_symm
  have stays' : ∃ P ∈ F', P.src = 1 := by
    obtain ⟨P, hP, e⟩ := divide_stays (n := n) (a := a) (b := b) (c := c) (d := d)
    exact ⟨_, List.mem_map_of_mem hP, by show P.src.symm = 1; rw [e]; rfl⟩
  have lr : ∀ i j : Fin n, Fin.natAdd n i ≠ Fin.castAdd n j := fun i j e => by
    have := congrArg Fin.val e; simp at this; omega
  -- the questions at the other strips, each with its own name
  let B : ℕ := (insert k (ids (act p))).sup id + 1
  let ν : Fin (n + n) → ℕ := fun c => B + c
  have big : ∀ c, ∀ j ∈ insert k (ids (act p)), j < ν c := fun c j hj => by
    have : j ≤ (insert k (ids (act p))).sup id := Finset.le_sup (f := id) hj
    show j < (insert k (ids (act p))).sup id + 1 + c; omega
  have new : ∀ c, ν c ∉ ids (act p) := fun c h => (big c _ (Finset.mem_insert_of_mem h)).false
  have nek : ∀ c, k ≠ ν c := fun c => (big c _ (Finset.mem_insert_self _ _)).ne
  have inj : Function.Injective ν := fun a b h => Fin.ext (Nat.add_left_cancel h)
  let l : List (Fin (n + n)) := ((List.finRange n).filter (· ≠ s)).map (Fin.castAdd n)
  have nd : l.Nodup := ((List.nodup_finRange n).filter _).map (Fin.castAdd_injective n n)
  have ml : ∀ {u}, u ∈ l → ∃ i, i ≠ s ∧ u = Fin.castAdd n i := fun {u} h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨i, by simpa using hi, rfl⟩
  have lm : ∀ {i}, i ≠ s → Fin.castAdd n i ∈ l := fun {i} h => List.mem_map.2 ⟨i, by simpa using h, rfl⟩
  have s0l : s0 ∉ l := fun h => by obtain ⟨i, hi, e⟩ := ml h; exact hi (Fin.castAdd_injective n n e).symm
  have rl : ∀ i, Fin.natAdd n i ∉ l := fun i h => by obtain ⟨j, -, e⟩ := ml h; exact lr _ _ e
  have only : ∀ {u}, u ∉ l → u = s0 ∨ ∃ i, u = Fin.natAdd n i := fun {u} => by
    refine Fin.addCases (fun i h => ?_) (fun i _ => .inr ⟨i, rfl⟩) u
    by_cases e : i = s
    · exact .inl (by rw [e])
    · exact absurd (lm e) h
  -- the two courses
  let A := askEach ν p l
  let q := p.ways (ops F)
  let C := ((A.ways (ops F)).ask k s0).ways (ops F')
  let D' := (q.ask k s0).ways (ops F')
  let D := askEach ν D' l
  have iA : ids (act A) = ids (act p) ∪ (l.map ν).toFinset := by show ids (act (askEach ν p l)) = _; rw [act_each, ids_asks]
  have kν : k ∉ (l.map ν).toFinset := fun h => by
    obtain ⟨c, -, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h); exact nek c e.symm
  have kA : k ∉ ids (act A) := by rw [iA, Finset.mem_union, not_or]; exact ⟨o.new, kν⟩
  have pA : Proper A := proper_each inj l p nd (fun c _ => new c) o.proper
  have lA : Left A := (left_later (later_each ν l .now) pA).2 o.left
  have oA : Ok A k Y := ⟨pA, lA, kA, by rw [iA]; exact o.page.trans Finset.subset_union_left⟩
  have iq : ids (act q) = ids (act p) := ids_ways _ (ops_ne Fne)
  have oq : Ok q k Y := o.ways Fne Ffree
  have iD' : ids (act D') = insert k (ids (act p)) := by
    show ids (act ((q.ask k s0).ways (ops F'))) = _; rw [ids_ways _ (ops_ne Fne')]; show insert k (ids (act q)) = _; rw [iq]
  have newD : ∀ c, ν c ∉ ids (act D') := fun c h => by
    rw [iD', Finset.mem_insert] at h; exact h.elim (fun e => nek c e.symm) (new c)
  have pD' : Proper D' := ⟨(oq.asked s0).1, ops_ne Fne', Ffree'⟩
  have pD : Proper D := proper_each inj l _ nd (fun c _ => newD c) pD'
  have LD : Later (q.ask k s0) D := later_each ν l (.ways _ .now)
  have lD : Left D := (left_later LD pD).2 (oq.asked s0).2
  have oAF := oA.ways Fne Ffree
  have pC : Proper C := ⟨(oAF.asked s0).1, ops_ne Fne', Ffree'⟩
  have LC : Later A C := .ways _ (.ask _ _ (.ways _ .now))
  have lC : Left C := (left_later LC pC).2 lA
  have iC : ids (act C) = ids (act D) := by
    have e1 : ids (act C) = insert k (ids (act A)) := by
      show ids (act (((A.ways (ops F)).ask k s0).ways (ops F'))) = _
      rw [ids_ways _ (ops_ne Fne')]; show insert k (ids (act (A.ways (ops F)))) = _; rw [ids_ways _ (ops_ne Fne)]
    have e2 : ids (act D) = ids (act D') ∪ (l.map ν).toFinset := by show ids (act (askEach ν D' l)) = _; rw [act_each, ids_asks]
    rw [e1, e2, iA, iD', Finset.insert_union]
  -- equal amplitudes
  have zp : ∀ Z i, tally (draw (act p)) Z (Fin.natAdd n i) = 0 := fun Z i => absent_left (blank Z i)
  have zA : ∀ Z i, tally (draw (act A)) Z (Fin.natAdd n i) = 0 := fun Z i => by
    show tally (draw (act (askEach ν p l))) _ _ = 0; rw [tally_each new, if_neg (rl i), zp]
  have tA : ∀ Z, tally (draw (act A)) Z s0 = tally (draw (act p)) Z s0 := fun Z => by
    show tally (draw (act (askEach ν p l))) _ _ = _; rw [tally_each new, if_neg s0l]
  have r0 : ∀ u ∈ l, returns n a b c d s u = 0 := fun u hu => by
    obtain ⟨i, hi, rfl⟩ := ml hu
    exact returns_none (fun e => hi (Fin.castAdd_injective n n e)) fun e => lr _ _ e.symm
  have tC : ∀ W u, tally (draw (act C)) W u = _ := fun W u => tally_there_and_back (a := a) (b := b) (c := c) (d := d) kA (fun Z => zA Z s) W u
  have tD' : ∀ W u, tally (draw (act D')) W u = _ := fun W u => tally_there_and_back (a := a) (b := b) (c := c) (d := d) o.new (fun Z => zp Z s) W u
  have same : ∀ W u, tally (draw (act C)) W u = tally (draw (act D)) W u := fun W u => by
    have e : tally (draw (act D)) W u = _ := tally_each newD W u
    rw [e, tC, tD', tD']
    have tAu : tally (draw (act A)) W u = _ := tally_each new W u
    change (if k ∈ W then (a + b * I) * tally (draw (act A)) (W.erase k) s0 * returns n a b c d s u else ((a * a + b * b + c * c + d * d : ℕ) : ℂ) * tally (draw (act A)) W u - (a + b * I) * tally (draw (act A)) W s0 * returns n a b c d s u) = _
    rw [tA, tA, tAu]
    by_cases h : u ∈ l
    · rw [if_pos h, if_pos h, r0 u h]
      have kk : k ∈ W.erase (ν u) ↔ k ∈ W := by rw [Finset.mem_erase]; exact ⟨And.right, fun h => ⟨nek u, h⟩⟩
      by_cases q1 : k ∈ W <;> by_cases q2 : ν u ∈ W <;> simp [kk, q1, q2]
    · rw [if_neg h, if_neg h]
  -- the same pages
  have kAF : k ∉ ids (act (A.ways (ops F))) := oAF.new
  have hs1 : half n s0 = s1 := half_left s
  have hs0 : half n s1 = s0 := half_right s
  let Pg : Finset ℕ → Prop := fun W => (∃ c ∈ l, ν c ∈ W ∧ There (draw (act p)) (W.erase (ν c)) c) ∨ There (draw (act p)) W s0 ∨ (k ∈ W ∧ There (draw (act p)) (W.erase k) s0)
  have pgC : ∀ W, (∃ u, There (draw (act C)) W u) ↔ Pg W := fun W => by
    refine (pages_ways ((A.ways (ops F)).ask k s0) Fne' W).trans ⟨?_, ?_⟩
    · rintro ⟨u, h⟩
      have h := (there_asked kAF s0 u W).1 h
      by_cases e : u = s0
      · rw [if_pos e, e] at h
        obtain ⟨hk, h⟩ := h
        obtain ⟨P, hP, h⟩ := (there_ops Fne (act A) _ _).1 h
        have h := (there_each new _ _).1 h
        rcases divide_src hP with e | e
        · rw [e, Equiv.Perm.one_apply, if_neg s0l] at h; exact .inr (.inr ⟨hk, h⟩)
        · rw [e, hs1, if_neg (rl s)] at h; exact absurd h (blank _ _)
      · rw [if_neg e] at h
        obtain ⟨P, hP, h⟩ := (there_ops Fne (act A) _ _).1 h
        have h := (there_each new _ _).1 h
        by_cases q : P.src u ∈ l
        · rw [if_pos q] at h; exact .inl ⟨_, q, h⟩
        · rw [if_neg q] at h; exact .inr (.inl (full _ _ h))
    · rintro (⟨v, hv, h⟩ | h | ⟨hk, h⟩)
      · obtain ⟨P, hP, e⟩ := divide_stays (n := n) (a := a) (b := b) (c := c) (d := d)
        refine ⟨v, (there_asked kAF s0 v W).2 ?_⟩
        rw [if_neg (show ¬ v = s0 from fun e => s0l (e ▸ hv))]
        refine (there_ops Fne (act A) _ _).2 ⟨P, hP, (there_each new _ _).2 ?_⟩
        rw [e, Equiv.Perm.one_apply, if_pos hv]; exact h
      · obtain ⟨P, hP, e⟩ := divide_over (n := n) (a := a) (b := b) (c := c) (d := d)
        refine ⟨s1, (there_asked kAF s0 s1 W).2 ?_⟩
        rw [if_neg (lr _ _)]
        refine (there_ops Fne (act A) _ _).2 ⟨P, hP, (there_each new _ _).2 ?_⟩
        rw [e, hs0, if_neg s0l]; exact h
      · obtain ⟨P, hP, e⟩ := divide_stays (n := n) (a := a) (b := b) (c := c) (d := d)
        refine ⟨s0, (there_asked kAF s0 s0 W).2 ?_⟩
        rw [if_pos rfl]
        refine ⟨hk, (there_ops Fne (act A) _ _).2 ⟨P, hP, (there_each new _ _).2 ?_⟩⟩
        rw [e, Equiv.Perm.one_apply, if_neg s0l]; exact h
  have pgD : ∀ W, (∃ u, There (draw (act D)) W u) ↔ Pg W := fun W => by
    constructor
    · rintro ⟨u, h⟩
      have h := (there_each newD W u).1 h
      by_cases hu : u ∈ l
      · rw [if_pos hu] at h
        obtain ⟨i, hi, rfl⟩ := ml hu
        obtain ⟨h1, h2⟩ := h
        have two : ∀ {P : Doing (n + n)}, P.src = 1 ∨ P.src = half n → ∀ {v}, v = Fin.castAdd n i ∨ v = Fin.natAdd n i → P.src v = Fin.castAdd n i ∨ P.src v = Fin.natAdd n i := by
          rintro P (e | e) v (rfl | rfl) <;> rw [e]
          · exact .inl rfl
          · exact .inr rfl
          · exact .inr (half_left i)
          · exact .inl (half_right i)
        obtain ⟨P, hP, h2⟩ := (there_ops Fne' (act (q.ask k s0)) _ _).1 h2
        have v1 := two (src' P hP) (.inl rfl)
        have h2 := (there_asked oq.new s0 _ _).1 h2
        rw [if_neg (by rcases v1 with e | e <;> rw [e]; exacts [fun e => hi (Fin.castAdd_injective n n e), lr _ _])] at h2
        obtain ⟨Q, hQ, h2⟩ := (there_ops Fne (act p) _ _).1 h2
        rcases two (divide_src hQ) v1 with e | e
        · rw [e] at h2; exact .inl ⟨_, hu, h1, h2⟩
        · rw [e] at h2; exact absurd h2 (blank _ _)
      · rw [if_neg hu] at h
        obtain ⟨P, hP, h⟩ := (there_ops Fne' (act (q.ask k s0)) _ _).1 h
        have h := (there_asked oq.new s0 _ _).1 h
        by_cases e : P.src u = s0
        · rw [if_pos e] at h
          obtain ⟨Q, hQ, h2⟩ := (there_ops Fne (act p) _ _).1 h.2
          exact .inr (.inr ⟨h.1, full _ _ h2⟩)
        · rw [if_neg e] at h
          obtain ⟨Q, hQ, h⟩ := (there_ops Fne (act p) _ _).1 h
          exact .inr (.inl (full _ _ h))
    · obtain ⟨P', hP', e'⟩ := stays'
      have put : ∀ {Z u}, There (draw (act (q.ask k s0))) Z u → There (draw (act D')) Z u := fun {Z u} h =>
        (there_ops Fne' (act (q.ask k s0)) _ _).2 ⟨P', hP', by rw [e']; exact h⟩
      obtain ⟨P, hP, e⟩ := divide_stays (n := n) (a := a) (b := b) (c := c) (d := d)
      rintro (⟨c, hc, h1, h2⟩ | h | ⟨hk, h⟩)
      · refine ⟨c, (there_each newD W c).2 ?_⟩
        rw [if_pos hc]
        refine ⟨h1, put ((there_asked oq.new s0 _ _).2 ?_)⟩
        rw [if_neg (show ¬ c = s0 from fun e => s0l (e ▸ hc))]
        exact (there_ops Fne (act p) _ _).2 ⟨P, hP, by rw [e]; exact h2⟩
      · obtain ⟨Q, hQ, eQ⟩ := divide_over (n := n) (a := a) (b := b) (c := c) (d := d)
        refine ⟨s1, (there_each newD W s1).2 ?_⟩
        rw [if_neg (rl s)]
        refine put ((there_asked oq.new s0 _ _).2 ?_)
        rw [if_neg (lr _ _)]
        exact (there_ops Fne (act p) _ _).2 ⟨Q, hQ, by rw [eQ, hs0]; exact h⟩
      · refine ⟨s0, (there_each newD W s0).2 ?_⟩
        rw [if_neg s0l]
        refine put ((there_asked oq.new s0 _ _).2 ?_)
        rw [if_pos rfl]
        exact ⟨hk, (there_ops Fne (act p) _ _).2 ⟨P, hP, by rw [e]; exact h⟩⟩
  -- a page with no answer at another strip was at `s`
  let E := askEach ν (p.ask k s0) l
  have newE : ∀ c, ν c ∉ ids (act (p.ask k s0)) := fun c h => by
    have h : ν c ∈ insert k (ids (act p)) := h
    rw [Finset.mem_insert] at h; exact h.elim (fun e => nek c e.symm) (new c)
  have pE : Proper E := proper_each inj l _ nd (fun c _ => newE c) (o.asked s0).1
  have sE : SameDrawing (act (A.ask k s0)) (act E) := by
    refine draws_same ?_ ?_
    · show insert k (ids (act A)) = ids (act (askEach ν (p.ask k s0) l))
      rw [iA, act_each, ids_asks]; exact Finset.insert_union _ _ _ |>.symm
    · show (draw (act (askEach ν p l))).map (askWay k s0) = draw (act (askEach ν (p.ask k s0) l))
      rw [act_each, act_each, draw_asks, draw_asks]
      show _ = ((draw (act p)).map (askWay k s0)).map _
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun w _ => ?_
      by_cases e : w.strip = s0
      · have e2 : w.strip ∉ l := fun h => s0l (e ▸ h)
        simp [askWay, e, s0l]
      · by_cases e2 : w.strip ∈ l <;> simp [askWay, askAll, e, e2]
  have yk : k ∉ Y := o.fresh
  refine (((sure_before LD pD (oq.asked s0).2).and (same_shares pC pD lC lD iC same fun W => (pgC W).trans (pgD W).symm)).and
    (((sure_before LC pC lA).and (hit_add oA)).and ((sure_before (later_each ν l .now) pE (o.asked s0).2).and never))).mono fun O W a => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := a
  have iqk : ids (act (q.ask k s0)) = insert k (ids (act p)) := by show insert k (ids (act q)) = _; rw [iq]
  refine le_antisymm ?_ (hit_nonneg _ _ _ _ _)
  show pageShare O (q.ask k s0) (fun Z => Z = insert k Y) ≤ 0
  rw [← a1 fun Z => Z = insert k Y, ← a2, iqk]
  -- the page without the last answer is `Y`
  have le : (pageShare O C fun Z => Z ∩ insert k (ids (act p)) = insert k Y) ≤ pageShare O C fun Z => Z ∩ ids (act A) = Y := by
    refine pageShare_mono fun x d h => ?_
    obtain ⟨w, hw, e⟩ := W.question C x pC d
    have kx : k ∈ O.page x := (Finset.mem_inter.1 (h ▸ Finset.mem_insert_self k Y)).1
    have inp : ∀ {Z u}, There (draw (act p)) Z u → Z ⊆ ids (act p) := fun {Z u} ⟨v, hv, e, _⟩ => e ▸ yes_in _ v hv
    rcases (pgC (O.page x)).1 ⟨w.strip, w, hw, e, rfl⟩ with ⟨c, hc, h1, h2⟩ | h2 | ⟨-, h2⟩
    · exact absurd (inp h2 (Finset.mem_erase.2 ⟨nek c, kx⟩)) o.new
    · exact absurd (inp h2 kx) o.new
    · have sub := inp h2
      have full' : O.page x ⊆ insert k (ids (act p)) := fun y hy => by
        by_cases q : y = k
        · exact q ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (sub (Finset.mem_erase.2 ⟨q, hy⟩))
      rw [Finset.inter_eq_left.2 full'] at h
      rw [h, Finset.insert_inter_of_notMem kA]
      exact Finset.inter_eq_left.2 oA.page
  refine le.trans ?_
  rw [a3 fun Z => Z = Y, ← a4]
  refine (Finset.sum_eq_zero fun u _ => ?_).le
  by_cases e : u = s0
  · rw [e]
    refine le_antisymm ?_ (hit_nonneg _ _ _ _ _)
    rw [← a6]
    show pageShare O (A.ask k s0) _ ≤ pageShare O (p.ask k s0) _
    rw [pageShare_same sE, ← a5 fun Z => Z = insert k Y]
    refine pageShare_mono fun x _ h => ?_
    rw [h]
    exact Finset.inter_eq_left.2 (Finset.insert_subset_insert _ o.page)
  · refine hit_absent W oA fun h => ?_
    have h := (there_each new Y u).1 h
    by_cases q : u ∈ l
    · rw [if_pos q] at h; exact new u (o.page h.1)
    · rw [if_neg q] at h
      rcases only q with e' | ⟨i, e'⟩
      · exact e e'
      · rw [e'] at h; exact blank _ _ h
end

end Paper50.InMarks

open Paper50.InMarks in
#print axioms a_part
