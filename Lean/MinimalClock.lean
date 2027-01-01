/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalTime

/-!
# A clock on the minimal page

A page that stands still, with all of a run in it. The idea is that of D. N. Page and W. K. Wootters, *Evolution without evolution: Dynamics described by stationary observables*, Phys. Rev. D 27 (1983) 2885. Here it is carried out with pairs of bits, steps and exchanges, and no complex number is put in.

The page is `N` blocks of `d` rings. Which block is what the clock says. One tick does the run once to each block, and moves each block on by one place. The numbering of the results goes on from `MinimalTime`.
-/

set_option autoImplicit false

open Matrix Complex

namespace Minimal

open Simple (Bits turn Step step steps zs z M Ms M1 done)

variable {d m : ℕ} (σ : Fin m → Equiv.Perm (Fin d))

/-! ## 1. The film, and the tick -/

/-- the rings of the page: which block, and which ring of it -/
def at' {N : ℕ} (k : Fin N) (a : Fin d) : Fin (N * d) := finProdFinEquiv (k, a)

theorem at_block {N : ℕ} (k : Fin N) (a : Fin d) : finProdFinEquiv.symm (at' k a) = (k, a) := Equiv.symm_apply_apply _ _
theorem every_ring {N : ℕ} (r : Fin (N * d)) : ∃ k a, r = at' k a := ⟨_, _, (finProdFinEquiv.apply_symm_apply r).symm⟩
theorem at_inj {N : ℕ} {k k' : Fin N} {a a' : Fin d} : at' k a = at' k' a' ↔ k = k' ∧ a = a' := by
  unfold at'; rw [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

/-- a mover done in each block at once -/
def inEach (N : ℕ) (τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (N * d)) := finProdFinEquiv.permCongr ((Equiv.refl (Fin N)).prodCongr τ)
/-- each block moved on by one: to block `k` comes the block before it, and to the first the last -/
def onByOne (N : ℕ) [NeZero N] : Equiv.Perm (Fin (N * d)) := finProdFinEquiv.permCongr ((Equiv.subRight (1 : Fin N)).prodCongr (Equiv.refl (Fin d)))

theorem inEach_at {N : ℕ} (τ : Equiv.Perm (Fin d)) (k : Fin N) (a : Fin d) : inEach N τ (at' k a) = at' k (τ a) := by simp [inEach, at', Equiv.permCongr_apply]
theorem onByOne_at {N : ℕ} [NeZero N] (k : Fin N) (a : Fin d) : onByOne N (at' k a) = at' (k - 1) a := by simp [onByOne, at', Equiv.permCongr_apply]

/-- the movers of the page: those of the run, in each block, and one more, that moves the blocks on -/
def clockMovers (N : ℕ) [NeZero N] : Fin (m + 1) → Equiv.Perm (Fin (N * d)) := Fin.snoc (fun j => inEach N (σ j)) (onByOne N)

/-- a step of the run, done in each block -/
def inEachBlock (N : ℕ) : Step d m → List (Step (N * d) (m + 1))
  | .inl a => (List.finRange N).map fun k => .inl (at' k a)
  | .inr j => [.inr j.castSucc]

/-- **one tick:** the run once in each block, and the blocks moved on -/
def tick (N : ℕ) (u : List (Step d m)) : List (Step (N * d) (m + 1)) := u.flatMap (inEachBlock N) ++ [.inr (Fin.last m)]

/-- **the film of a run:** in block `k` stands what the run has made when it has been done `k` times -/
def film (N : ℕ) (u : List (Step d m)) (x : Bits d) : Bits (N * d) := fun r => (steps σ u)^[(finProdFinEquiv.symm r).1] x (finProdFinEquiv.symm r).2

theorem film_at {N : ℕ} (u : List (Step d m)) (x : Bits d) (k : Fin N) (a : Fin d) : film σ N u x (at' k a) = (steps σ u)^[k] x a := by
  unfold film; rw [at_block]

theorem steps_cons (s : Step d m) (u : List (Step d m)) (x : Bits d) : steps σ (s :: u) x = steps σ u (step σ s x) := rfl
theorem steps_app {n k : ℕ} (τ : Fin k → Equiv.Perm (Fin n)) (u v : List (Step n k)) (x : Bits n) : steps τ (u ++ v) x = steps τ v (steps τ u x) := List.foldl_append

theorem turns_in {N : ℕ} [NeZero N] (a : Fin d) (L : List (Fin N)) (nd : L.Nodup) : ∀ X : Bits (N * d), ∀ k b,
    steps (clockMovers σ N) (L.map fun k => .inl (at' k a)) X (at' k b) = if k ∈ L ∧ b = a then turn (X (at' k b)) else X (at' k b) := by
  induction L with
  | nil => intro X k b; simp [steps]
  | cons l L ih =>
    intro X k b
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, steps_cons, ih n2]
    have e : step (clockMovers σ N) (.inl (at' l a)) X (at' k b) = if k = l ∧ b = a then turn (X (at' k b)) else X (at' k b) := by simp only [step, at_inj]
    rw [e]
    by_cases q : b = a
    · by_cases r : k = l
      · subst r; simp [q, n1]
      · simp [q, r]
    · simp [q]

/-- a step done in each block does in each what it does -/
theorem in_each_block {N : ℕ} [NeZero N] (s : Step d m) (X : Bits (N * d)) (k : Fin N) (a : Fin d) :
    steps (clockMovers σ N) (inEachBlock N s) X (at' k a) = step σ s (fun b => X (at' k b)) a := by
  rcases s with b | j
  · rw [inEachBlock, turns_in σ b _ (List.nodup_finRange N)]
    simp [step, List.mem_finRange]
  · show X (clockMovers σ N j.castSucc (at' k a)) = X (at' k (σ j a))
    rw [clockMovers, Fin.snoc_castSucc, inEach_at]

theorem runs_in_each {N : ℕ} [NeZero N] (u : List (Step d m)) : ∀ (X : Bits (N * d)) (k : Fin N) (a : Fin d),
    steps (clockMovers σ N) (u.flatMap (inEachBlock N)) X (at' k a) = steps σ u (fun b => X (at' k b)) a := by
  induction u with
  | nil => exact fun _ _ _ => rfl
  | cons s u ih =>
    intro X k a
    rw [List.flatMap_cons, steps_app, ih, steps_cons]
    congr 1; funext b; exact in_each_block σ s X k b

/-- what a tick brings to block `k`: what the run makes of the block before it -/
theorem tick_at {N : ℕ} [NeZero N] (u : List (Step d m)) (X : Bits (N * d)) (k : Fin N) (a : Fin d) :
    steps (clockMovers σ N) (tick N u) X (at' k a) = steps σ u (fun b => X (at' (k - 1) b)) a := by
  rw [tick, steps_app]
  show steps (clockMovers σ N) (u.flatMap (inEachBlock N)) X (clockMovers σ N (Fin.last m) (at' k a)) = _
  rw [clockMovers, Fin.snoc_last, onByOne_at]
  exact runs_in_each σ u X (k - 1) a

/-! ## 2. It stands still, and everything happens in it -/

/-- **12. The film stands still.** If the run done `N` times is home, a tick leaves the film as it is, bit for bit -/
theorem the_film_stands_still {N : ℕ} [NeZero N] (u : List (Step d m)) (x : Bits d) (home : (steps σ u)^[N] x = x) :
    steps (clockMovers σ N) (tick N u) (film σ N u x) = film σ N u x := by
  funext r
  obtain ⟨k, a, rfl⟩ := every_ring r
  rw [tick_at, film_at, show (fun b => film σ N u x (at' (k - 1) b)) = (steps σ u)^[(k - 1 : Fin N)] x from funext fun b => film_at σ u x (k - 1) b,
    ← Function.iterate_succ_apply' (steps σ u)]
  by_cases q : k = 0
  · subst q
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
    have e : ((0 - 1 : Fin (N' + 1)) : ℕ) = N' := by rw [zero_sub]; exact Fin.coe_neg_one
    rw [e, home]; rfl
  · have : ((k - 1 : Fin N) : ℕ) + 1 = k := by
      have p : (0 : ℕ) < k := Nat.pos_of_ne_zero fun e => q (Fin.ext (by simpa using e))
      rw [Fin.val_sub_one_of_ne_zero q]; omega
    rw [Nat.succ_eq_add_one, this]

/-- and only then: a film of a run that is not home is moved by the tick -/
theorem and_only_then {N : ℕ} [NeZero N] (u : List (Step d m)) (x : Bits d) (still : steps (clockMovers σ N) (tick N u) (film σ N u x) = film σ N u x) : (steps σ u)^[N] x = x := by
  funext a
  have := congrFun still (at' 0 a)
  rw [tick_at, film_at, show (fun b => film σ N u x (at' (0 - 1) b)) = (steps σ u)^[(0 - 1 : Fin N)] x from funext fun b => film_at σ u x (0 - 1) b,
    ← Function.iterate_succ_apply' (steps σ u)] at this
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  have e : ((0 - 1 : Fin (N' + 1)) : ℕ) = N' := by rw [zero_sub]; exact Fin.coe_neg_one
  rw [e] at this; exact this

/-- a step moves no two states to one -/
theorem steps_inj (u : List (Step d m)) : Function.Injective (steps σ u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons s u ih =>
    intro x y h
    have h := ih h
    rcases s with i | j
    · funext a
      have := congrFun h a; simp only [step] at this
      by_cases q : a = i
      · rw [if_pos q, if_pos q] at this; exact (by decide : Function.Injective turn) this
      · rwa [if_neg q, if_neg q] at this
    · funext a
      have := congrFun h ((σ j).symm a); simpa [step] using this

/-- **13. Every run has such a clock.** For any run there is a number of ticks after which it is home, whatever it began from -/
theorem every_run_has_a_clock (u : List (Step d m)) : ∃ N, 0 < N ∧ ∀ x : Bits d, (steps σ u)^[N] x = x := by
  let e : Equiv.Perm (Bits d) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (steps_inj σ u))
  refine ⟨orderOf e, orderOf_pos e, fun x => ?_⟩
  have : (e ^ orderOf e) x = x := by rw [pow_orderOf_eq_one]; rfl
  rwa [← Equiv.Perm.iterate_eq_pow] at this

/-! ## 3. What the clock says, and what the rest reads then -/

/-- **14. The law of change.** In block `k` stands the state that the run's own matrix has been put to `k` times. The matrix is one and the same at every tick, and it loses nothing -/
theorem the_law_of_change {N : ℕ} (u : List (Step d m)) (x : Bits d) (k : Fin N) :
    (fun a => z (film σ N u x) (at' k a)) = (M σ u) ^ (k : ℕ) *ᵥ z x ∧ (M σ u)ᴴ * M σ u = 1 := by
  refine ⟨?_, Simple.run_unitary σ u⟩
  have it : ∀ k : ℕ, z ((steps σ u)^[k] x) = (M σ u) ^ k *ᵥ z x := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', Simple.run_is, ih, mulVec_mulVec, pow_succ']
  rw [← it]; funext a; simp only [z, film_at]

/-- **the clock is asked whether it says `k`:** all runs that leave a ring of block `k`, and turn no other, so that what is not of the block cancels. Twice, for each ring's two ways -/
def asks {N : ℕ} (k : Fin N) : Matrix (Fin (N * d)) (Fin (N * d)) ℂ := diagonal fun r => if (finProdFinEquiv.symm r).1 = k then 1 else 0

/-- **15. The clock can be asked.** Where the movers join the rings of the page, there are runs that, merged, ask whether the clock says `k`. What is left then in block `k` is the state after `k` ticks, twice over, and in every other block nothing -/
theorem the_clock_can_be_asked {N m' : ℕ} (τ : Fin m' → Equiv.Perm (Fin (N * d))) (j : Simple.Joined τ) (k : Fin N) :
    ∃ S : List (List (Step (N * d) m')), ∀ (u : List (Step d m)) (x : Bits d) (l : Fin N) (a : Fin d),
      zs (done τ S [film σ N u x]) (at' l a) = if l = k then 2 * ((M σ u) ^ (k : ℕ) *ᵥ z x) a else 0 := by
  obtain ⟨S, hS⟩ := Simple.twice (σ := τ) j (diagonal fun r => if (finProdFinEquiv.symm r).1 = k then 1 else 0)
  refine ⟨S, fun u x l a => ?_⟩
  have e : ((diagonal fun r : Fin (N * d) => if (finProdFinEquiv.symm r).1 = k then (1 : GaussianInt) else 0).map GaussianInt.toComplex) = asks (d := d) k := by
    rw [asks, diagonal_map (by simp)]; congr 1; funext r; split_ifs <;> simp
  rw [Simple.done_is, hS, e, smul_mulVec, Pi.smul_apply, asks, mulVec_diagonal, at_block]
  have one : zs [film σ N u x] = z (film σ N u x) := by simp [zs]
  rw [one, smul_eq_mul]
  by_cases q : l = k
  · subst q; rw [if_pos rfl, if_pos rfl, one_mul, ← congrFun (the_law_of_change σ u x l).1 a]
  · rw [if_neg q, if_neg q, zero_mul, mul_zero]

/-- **16. Only the rate of one ring against another is told.** Let the run be done `r` times for each tick. Then block `k` shows what the run has made when it has been done `r k` times. Nothing on the page says how long a tick is -/
theorem only_the_rate {N : ℕ} (r : ℕ) (u : List (Step d m)) (x : Bits d) (k : Fin N) (a : Fin d) :
    film σ N ((List.replicate r u).flatten) x (at' k a) = (steps σ u)^[r * k] x a := by
  have e : steps σ ((List.replicate r u).flatten) = (steps σ u)^[r] := by
    induction r with
    | zero => rfl
    | succ r ih => funext y; rw [List.replicate_succ, List.flatten_cons, steps_app, ih, Function.iterate_succ_apply]
  rw [film_at, e, ← Function.iterate_mul]

/-- **18. Finer changes too.** Take any change whose entries are whole Gaussian numbers over a whole number `c`. There is a heap on the page of `N` blocks that has `v` in its first block, and in each block after it that change of the block before, all on one scale. So however fine the change of a tick, the page can hold it -/
theorem a_film_of_any_change (N : ℕ) (G : Matrix (Fin d) (Fin d) GaussianInt) (c : ℕ) (hc : 0 < c) (v : Fin d → GaussianInt) :
    ∃ H : List (Bits (N * d)), ∀ (k : Fin N) (a : Fin d), zs H (at' k a) = (2 * (c : ℂ) ^ N) * ((((c : ℂ)⁻¹ • G.map GaussianInt.toComplex) ^ (k : ℕ)) *ᵥ fun b => (v b : ℂ)) a := by
  obtain ⟨H, hH⟩ := Simple.every_number (n := N * d) fun r => (c : GaussianInt) ^ (N - (finProdFinEquiv.symm r).1) * ((G ^ ((finProdFinEquiv.symm r).1 : ℕ)) *ᵥ v) (finProdFinEquiv.symm r).2
  refine ⟨H, fun k a => ?_⟩
  have c0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have pw : (G.map GaussianInt.toComplex) ^ (k : ℕ) = (G ^ (k : ℕ)).map GaussianInt.toComplex := (map_pow (GaussianInt.toComplex.mapMatrix (m := Fin d)) G k).symm
  have mv : ((G ^ (k : ℕ)).map GaussianInt.toComplex *ᵥ fun b => (v b : ℂ)) a = GaussianInt.toComplex (((G ^ (k : ℕ)) *ᵥ v) a) := by
    simp [mulVec, dotProduct, map_sum]
  rw [hH]; simp only [at_block]
  rw [smul_pow, smul_mulVec, Pi.smul_apply, pw, mv, smul_eq_mul, map_mul, map_pow, map_natCast, inv_pow]
  have : (c : ℂ) ^ N = (c : ℂ) ^ (N - (k : ℕ)) * (c : ℂ) ^ (k : ℕ) := by rw [← pow_add, Nat.sub_add_cancel k.2.le]
  rw [this]; field_simp

/-! ## 4. On the page with its book -/

/-- **17. So on the minimal page too.** There are movers, and lines, and a page with nothing recorded, that reads as the film. The lines of a tick leave it reading as it did, and record nothing. So it is not after itself, and no length has passed -/
theorem the_film_on_the_page {N : ℕ} [NeZero N] (u : List (Step d m)) (x : Bits d) (home : (steps σ u)^[N] x = x) :
    ∃ (θ : Fin (m + 1) → Equiv.Perm (Fin (N * d + 1))) (w : List (Line (N * d) (m + 1))),
      (run θ w (blank (film σ N u x))).reads = film σ N u x ∧ (run θ w (blank (film σ N u x))).book = ∅ ∧
      ∀ L, Length θ L → L (blank (film σ N u x)) (run θ w (blank (film σ N u x))) = 0 := by
  obtain ⟨θ, hθ⟩ := can_be_had (clockMovers σ N)
  have a := it_is_the_simple_model hθ (tick N u) (blank (film σ N u x)) fun s _ => nothing_is_stopped θ _
  refine ⟨θ, (tick N u).map (onPage id), ?_, a.2, fun L h => no_record_no_length h _ _ a.2⟩
  rw [a.1, blank_reads]; exact the_film_stands_still σ u x home

end Minimal
#print axioms Minimal.the_film_stands_still
#print axioms Minimal.and_only_then
#print axioms Minimal.every_run_has_a_clock
#print axioms Minimal.the_law_of_change
#print axioms Minimal.the_clock_can_be_asked
#print axioms Minimal.only_the_rate
#print axioms Minimal.a_film_of_any_change
#print axioms Minimal.the_film_on_the_page
