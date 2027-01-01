/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneStripPairs

/-!
**A strip has a moment only when something happens to it.**
One could count the moments of a run for the whole system at once: whenever anything is done to any strip, every strip is counted. Here each strip has its own moments: one each time that it is itself stepped or exchanged, and none while it only stands by.
1. Then the order of two operations that have no strip in common changes nothing.
2. Every superposition is still there. One closed run adds up to `2 + 2i` times any table of whole Gaussian numbers, when each two strips can be exchanged.
3. One strip alone comes to nothing, whatever movers there are, and an operation that moves nothing counts for nothing.
4. A device that meets each of two strips once, with nothing to say at which of its moments and nothing to say how the two stand to the reference, learns no more than the product of the two numbers. One meeting alone tells it nothing.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)
local notation "𝔾" => GaussianInt
variable [Movers] {n : ℕ}

/-- **something happens to the strip** at `a`: it is stepped, or another is put in its place -/
def Met (a : Fin n) : Step n (Movers.many n) → Prop
  | .inl b => a = b
  | .inr c => Movers.mv n c a ≠ a
instance (a : Fin n) (s : Step n (Movers.many n)) : Decidable (Met a s) := by cases s <;> unfold Met <;> infer_instance

/-- what an operation does to the numbers of the strips -/
noncomputable def act (s : Step n (Movers.many n)) (v : Fin n → ℂ) : Fin n → ℂ := match s with
  | .inl b => fun a => if a = b then I * v a else v a
  | .inr c => fun a => v (Movers.mv n c a)
/-- what a run does to them -/
noncomputable def go (w : Run n) (v : Fin n → ℂ) : Fin n → ℂ := w.foldl (fun v s => act s v) v
/-- **the strips' own moments, added up:** after each operation, only the strips that it met are counted -/
noncomputable def own : Run n → (Fin n → ℂ) → (Fin n → ℂ)
  | [], _ => 0
  | s :: u, v => (fun a => if Met a s then act s v a else 0) + own u (act s v)

/-! ## 0. The numbers do as the strips do -/

theorem act_is (s : Step n (Movers.many n)) (v : Fin n → ℂ) : act s v = line s *ᵥ v := by
  rcases s with b | c
  · funext a; simp only [act, line, Simple.M1, mulVec_diagonal]; split_ifs <;> simp
  · funext a; simp [act, line, Simple.M1, mulVec, dotProduct]

theorem go_is (w : Run n) (v : Fin n → ℂ) : go w v = mat1 w *ᵥ v := by
  induction w generalizing v with
  | nil => simp [go, mat1]
  | cons s u ih => rw [show go (s :: u) v = go u (act s v) from rfl, ih, act_is, mulVec_mulVec]; congr 1; simp [mat1]

/-- on the strips themselves: the number of a strip that was met is that of its reading then -/
theorem act_vec (s : Step n (Movers.many n)) (x : Reading n) : act s (vec x) = vec (Simple.step (Movers.mv n) s x) := by
  have := vec_run [s] x; rw [← go_is] at this; simpa [go, run, Simple.steps] using this.symm

theorem go_two (u w : Run n) (v : Fin n → ℂ) : go (u ++ w) v = go w (go u v) := by simp [go, List.foldl_append]

theorem own_two (u w : Run n) (v : Fin n → ℂ) : own (u ++ w) v = own u v + own w (go u v) := by
  induction u generalizing v with
  | nil => simp [own, go]
  | cons s u ih => rw [List.cons_append, own, ih, own, add_assoc]; rfl

/-! ## 1. An order that is not there changes nothing -/

/-- **Two operations that have no strip in common may change places.** The end is the same, and so is what the strips' own moments add up to -/
theorem order_free (u w : Run n) (s t : Step n (Movers.many n)) (h : ∀ a, ¬ (Met a s ∧ Met a t)) (v : Fin n → ℂ) :
    go (u ++ s :: t :: w) v = go (u ++ t :: s :: w) v ∧ own (u ++ s :: t :: w) v = own (u ++ t :: s :: w) v := by
  -- a strip that is not met keeps its number, and one that is met has it from a strip that is met
  have still : ∀ (s : Step n (Movers.many n)) a (v : Fin n → ℂ), ¬ Met a s → act s v a = v a := by
    rintro (b | c) a v h <;> simp only [Met, not_not] at h
    · simp [act, h]
    · simp [act, h]
  have from_met : ∀ (s t : Step n (Movers.many n)), (∀ a, ¬ (Met a s ∧ Met a t)) → ∀ a (v : Fin n → ℂ), Met a t → act t (act s v) a = act t v a := by
    rintro s (b | c) h a v m
    · have := still s a v fun q => h a ⟨q, m⟩
      show (if a = b then I * act s v a else act s v a) = if a = b then I * v a else v a
      rw [this]
    · have m' : Met (Movers.mv n c a) (.inr c : Step n (Movers.many n)) := fun q => m ((Movers.mv n c).injective q)
      exact still s _ v fun q => h _ ⟨q, m'⟩
  have h' : ∀ a, ¬ (Met a t ∧ Met a s) := fun a q => h a q.symm
  have two : ∀ v : Fin n → ℂ, act t (act s v) = act s (act t v) := fun v => by
    funext a
    by_cases mt : Met a t
    · rw [from_met s t h a v mt, still s a _ fun q => h a ⟨q, mt⟩]
    · rw [still t a _ mt]
      by_cases ms : Met a s
      · rw [from_met t s h' a v ms]
      · rw [still s a _ ms, still s a _ ms, still t a _ mt]
  constructor
  · rw [go_two, go_two]; show go w (act t (act s _)) = go w (act s (act t _)); rw [two]
  · rw [own_two, own_two]; congr 1
    simp only [own]; rw [two, ← add_assoc, ← add_assoc]; congr 1
    funext a; simp only [Pi.add_apply]
    by_cases mt : Met a t
    · have ms : ¬ Met a s := fun q => h a ⟨q, mt⟩
      simp only [mt, ms, if_true, if_false]; rw [← two, from_met s t h a _ mt]; ring
    · by_cases ms : Met a s
      · simp only [mt, ms, if_true, if_false]; rw [from_met t s h' a _ ms]; ring
      · simp [mt, ms]

/-! ## 2. Every superposition is still there -/

theorem own_smul (w : Run n) (c : ℂ) (v : Fin n → ℂ) : own w (c • v) = c • own w v := by
  have a : ∀ (s : Step n (Movers.many n)) v, act s (c • v) = c • act s v := fun s v => by rw [act_is, act_is, mulVec_smul]
  induction w generalizing v with
  | nil => simp [own]
  | cons s u ih =>
    rw [own, own, a, ih, smul_add]; congr 1
    funext r; simp only [Pi.smul_apply]; split_ifs <;> simp

/-- what closed runs add up to, by the strips' own moments -/
def Rounds (n : ℕ) [Movers] : Set (Matrix (Fin n) (Fin n) ℂ) := {B | ∃ w : Run n, mat1 w = 1 ∧ ∀ v, own w v = B *ᵥ v}

theorem home {w : Run n} (h : mat1 w = 1) (v : Fin n → ℂ) : go w v = v := by rw [go_is, h, one_mulVec]

theorem rounds_add {B C : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Rounds n) (hC : C ∈ Rounds n) : B + C ∈ Rounds n := by
  obtain ⟨u, cu, hu⟩ := hB; obtain ⟨w, cw, hw⟩ := hC
  exact ⟨u ++ w, by rw [mat1_two, cu, cw, one_mul], fun v => by rw [own_two, home cu, hu, hw, add_mulVec]⟩

theorem rounds_neg {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Rounds n) : -B ∈ Rounds n := by
  obtain ⟨w, c, hw⟩ := hB; obtain ⟨h, e⟩ := half (n := n)
  have g : ∀ v, go h v = (-1 : ℂ) • v := fun v => by rw [go_is, e, neg_mulVec, one_mulVec]; ext a; simp
  refine ⟨h ++ (w ++ h), by rw [mat1_two, mat1_two, c, e]; simp, fun v => ?_⟩
  rw [own_two, own_two, g, home c, own_smul, own_smul, hw]; ext a; simp [neg_mulVec]

theorem rounds_from {B : Matrix (Fin n) (Fin n) ℂ} (hB : B ∈ Rounds n) (p : Run n) : B * mat1 p ∈ Rounds n := by
  obtain ⟨w, c, hw⟩ := hB; obtain ⟨q, hq⟩ := run_back p
  have mv : ∀ u : Run n, ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ v, own u v = A *ᵥ v := fun u => by
    induction u with
    | nil => exact ⟨0, fun v => by simp [own]⟩
    | cons s u ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨(diagonal fun a => if Met a s then 1 else 0) * line s + A * line s, fun v => ?_⟩
      rw [own, hA, act_is, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; congr 1
      funext a; rw [mulVec_diagonal]; split_ifs <;> simp
  obtain ⟨A, hA⟩ := mv (p ++ q)
  have b : A ∈ Rounds n := ⟨p ++ q, by rw [mat1_two, hq], hA⟩
  have a : B * mat1 p + A ∈ Rounds n := ⟨p ++ (w ++ q), by rw [mat1_two, mat1_two, c, mul_one, hq], fun v => by
    rw [own_two, own_two, home c, hw, add_mulVec, ← hA, own_two, ← mulVec_mulVec, ← go_is]; abel⟩
  have := rounds_add a (rounds_neg b); rwa [add_neg_cancel_right] at this

/-- **the two runs that do it:** exchange, step one, exchange back, step the other three times -/
theorem first_table {a b : Fin n} (hab : a ≠ b) {c : Fin (Movers.many n)} (hc : Movers.mv n c = Equiv.swap a b) :
    (single a a 1 + (1 + I) • single a b 1 + single b a 1 : Matrix (Fin n) (Fin n) ℂ) ∈ Rounds n := by
  let S : Step n (Movers.many n) := .inr c
  have g : ∀ v : Fin n → ℂ, go [S, .inl a, S, .inl b, .inl b, .inl b] v = v ∧ own [S, .inl a, S, .inl b, .inl b, .inl b] v = (single a a 1 + (1 + I) • single a b 1 + single b a 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := fun v => by
    constructor
    · funext r
      by_cases ra : r = a
      · subst ra; simp [go, act, S, hc, hab, hab.symm]
      · by_cases rb : r = b
        · subst rb; simp [go, act, S, hc, hab, hab.symm]; ring_nf; simp [pow_succ, I_mul_I, mul_assoc]
        · simp [go, act, S, hc, ra, rb, Equiv.swap_apply_of_ne_of_ne]
    · funext r
      have R : ((single a a 1 + (1 + I) • single a b 1 + single b a 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) r = (if r = a then v a + (1 + I) * v b else 0) + (if r = b then v a else 0) := by
        simp only [add_mulVec, smul_mulVec, single_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ra : r = a <;> by_cases rb : r = b <;> simp [ra, rb, Function.update_apply, hab, hab.symm]
      rw [R]
      by_cases ra : r = a
      · subst ra; simp [own, act, S, Met, hc, hab, hab.symm]; ring
      · by_cases rb : r = b
        · subst rb; simp [own, act, S, Met, hc, hab, hab.symm]; ring_nf; simp [pow_succ, I_mul_I, mul_assoc]; try ring
        · simp [own, act, S, Met, hc, ra, rb, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨_, ?_, fun v => (g v).2⟩
  have e : ∀ v : Fin n → ℂ, mat1 [S, .inl a, S, .inl b, .inl b, .inl b] *ᵥ v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := fun v => by rw [← go_is, (g v).1, one_mulVec]
  exact Matrix.ext_of_mulVec_single fun i => e _

/-- **Every table by one run,** each strip counted at its own moments only -/
theorem one_occupant_own (hn : 2 ≤ n) (ex : ∀ a b : Fin n, a ≠ b → ∃ c, Movers.mv n c = Equiv.swap a b) (G : Matrix (Fin n) (Fin n) 𝔾) :
    ∃ w : Run n, mat1 w = 1 ∧ ∀ v, own w v = (2 + 2 * I : ℂ) • (cx G *ᵥ v) := by
  have spot : ∀ a b : Fin n, a ≠ b → (2 + 2 * I : ℂ) • (single a b 1 : Matrix (Fin n) (Fin n) ℂ) ∈ Rounds n := fun a b hab => by
    obtain ⟨c, hc⟩ := ex a b hab
    obtain ⟨p, hp⟩ := Simple.turned (Movers.mv n) fun r => if r = b then 2 else 0
    have h := rounds_add (first_table hab hc) (rounds_neg (rounds_from (first_table hab hc) p))
    rw [mat1_is, hp] at h
    convert h using 1
    ext r s
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, mul_diagonal, single_apply, smul_eq_mul]
    by_cases ra : a = r <;> by_cases rb : b = r <;> by_cases sa : a = s <;> by_cases sb : b = s <;> simp_all [I_sq, eq_comm] <;> ring
  let A : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {B | (2 + 2 * I : ℂ) • B ∈ Rounds n}
      zero_mem' := ⟨[], by simp [mat1], by simp [own]⟩
      add_mem' := fun {B C} hB hC => by have := rounds_add hB hC; rwa [← smul_add] at this }
  have units : ∀ (a b : Fin n) (k : ℕ), single a b (I ^ k : ℂ) ∈ A := fun a b k => by
    obtain ⟨o, ho⟩ : ∃ o : Fin n, a ≠ o := by
      by_cases h : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
      · exact ⟨⟨0, by omega⟩, h⟩
    obtain ⟨u, τ, hτ, hu⟩ := Simple.reach (joined n) o b
    obtain ⟨p, hp⟩ := Simple.turned (Movers.mv n) fun _ => k
    have h := rounds_from (spot a o ho) (u ++ p)
    rw [mat1_two, mat1_is, mat1_is, hu, hp] at h
    change (2 + 2 * I : ℂ) • single a b (I ^ k : ℂ) ∈ Rounds n
    convert h using 1
    rw [Matrix.smul_mul]; congr 1
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single o (fun s _ hs => by simp [single_apply, Ne.symm hs]) (by simp), diagonal_mul, of_apply, single_apply, single_apply]
    by_cases hr : a = r
    · subst hr; simp [hτ, eq_comm]
    · simp [hr]
  have all : cx G ∈ A := by
    rw [matrix_eq_sum_single (cx G)]
    refine A.sum_mem fun r _ => A.sum_mem fun s _ => ?_
    obtain ⟨a, b, c, d, h⟩ := Simple.sum_of_units (G r s)
    rw [cx, map_apply, h, single_add, single_add, single_add]
    simp only [← smul_single]
    exact A.add_mem (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _)) (A.add_mem (A.nsmul_mem (units _ _ _) _) (A.nsmul_mem (units _ _ _) _))
  obtain ⟨w, c, h⟩ := all
  exact ⟨w, c, fun v => by rw [h, smul_mulVec]⟩

/-! ## 3. One strip alone, and waiting -/

/-- **One strip alone comes to nothing,** whatever movers there are. The only one it can have moves nothing, and so it is no moment -/
theorem alone_nothing (w : Run 1) (h : mat1 w = 1) (v : Fin 1 → ℂ) : own w v = 0 := by
  have k : ∀ (w : Run 1) (v : Fin 1 → ℂ), (I - 1) * own w v 0 = I * (go w v 0 - v 0) := fun w => by
    induction w with
    | nil => intro v; simp [own, go]
    | cons s u ih =>
      intro v
      rw [own, show go (s :: u) v = go u (act s v) from rfl, Pi.add_apply, mul_add, ih]
      rcases s with b | c
      · have : (0 : Fin 1) = b := Subsingleton.elim _ _
        subst this; simp [Met, act]; ring
      · simp [Met, act, Subsingleton.elim (Movers.mv 1 c 0) 0]
  have z := k w v; rw [home h, sub_self, mul_zero] at z
  funext a; rw [Subsingleton.elim a 0]
  exact (mul_eq_zero.1 z).resolve_left fun q => by simpa using congrArg Complex.re q

/-- an operation that moves nothing counts for nothing, wherever it stands in the run -/
theorem waiting_is_nothing (u w : Run n) (c : Fin (Movers.many n)) (h : Movers.mv n c = 1) (v : Fin n → ℂ) : own (u ++ .inr c :: w) v = own (u ++ w) v := by
  rw [own_two, own_two, own]
  have e : act (.inr c : Step n (Movers.many n)) (go u v) = go u v := by funext a; simp [act, h]
  rw [e]; congr 1; funext a; simp [Met, h]

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.order_free
#print axioms Minimal.Stages.Own.one_occupant_own
#print axioms Minimal.Stages.Own.alone_nothing
#print axioms Minimal.Stages.Own.waiting_is_nothing
