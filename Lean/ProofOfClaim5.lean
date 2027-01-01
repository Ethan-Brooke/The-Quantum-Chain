/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofWords
import Common
import Paper
import PaperMore
import PaperRest
import PaperLast
import PaperRun
import PaperTrace
import PaperOwn
import PaperAsked
import PaperFree
import PaperPairs
import PaperPoints
import PaperRecords
import PaperRaw
import PaperWhere
import PaperSuccession
import PaperAfter
import PaperTwo
import PaperJoint
import PaperReturn
import PaperTraces
import PaperBorn
import PaperLoss
import PaperHalves
import PaperEvery

/-! Claim 5, from the published Theorems 26 and 108. -/

set_option autoImplicit false
open Matrix Complex
open scoped ComplexOrder Kronecker
namespace Paper50.Bridge
open Minimal (everyExchange)
open Minimal.Stages (Merged Fam scores vec mat mat1)

variable {m n M : ℕ}

theorem all_step (n : ℕ) (x : Config n) : run ((List.finRange n).map .step) x = fun a => next (x a) := by
  have key : ∀ (l : List (Fin n)), l.Nodup → ∀ x : Config n, run (l.map .step) x = fun a => if a ∈ l then next (x a) else x a := by
    intro l
    induction l with
    | nil => intro _ x; funext a; simp [run]
    | cons b l ih =>
      intro nd x
      obtain ⟨nb, nd'⟩ := List.nodup_cons.1 nd
      show run (l.map .step) (Function.update x b (next (x b))) = _
      rw [ih nd']; funext a
      by_cases h : a = b
      · subst h; simp [nb]
      · simp [h]
  rw [key _ (List.nodup_finRange n)]; funext a; simp

/-- equal overlaps of single configurations are equal scores of families, and back -/
theorem overlaps_scores (S S' : CoherentSum n) :
    (∀ e x : Config n, (S.map fun u => overlap e (run u x)).sum = (S'.map fun u => overlap e (run u x)).sum) ↔
      ∀ E P : Fam n, scores E (ups S) P = scores E (ups S') P := by
  have one : ∀ (S : CoherentSum n) (e x : Config n), scores [e] (ups S) [x] = (S.map fun u => overlap e (run u x)).sum := fun S e x => by
    unfold scores; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map]
    congr 1; refine List.map_congr_left fun u _ => ?_
    rw [Function.comp_apply, overlap_is, run_is]; rfl
  have swap : ∀ (S : CoherentSum n) (E P : Fam n), scores E (ups S) P = (E.map fun e => (P.map fun x => (S.map fun u => overlap e (run u x)).sum).sum).sum := fun S E P => by
    unfold scores; congr 1; refine List.map_congr_left fun e _ => ?_
    have : ∀ S : CoherentSum n, ((ups S).map fun u => (P.map fun x => Minimal.Stages.score e u x).sum).sum = (P.map fun x => (S.map fun u => overlap e (run u x)).sum).sum := by
      intro S
      induction S with
      | nil => simp
      | cons u S ih =>
        rw [show ups (u :: S) = up u :: ups S from rfl, List.map_cons, List.sum_cons, ih, ← List.sum_map_add]
        congr 1; refine List.map_congr_left fun x _ => ?_
        rw [List.map_cons, List.sum_cons, overlap_is, run_is]; rfl
    exact this S
  constructor
  · intro h E P; rw [swap, swap]; simp only [h]
  · intro h e x; rw [← one, ← one]; exact h _ _

theorem next_injective : Function.Injective next := by decide
theorem act_injective (s : Move n) : Function.Injective s.act := by
  intro x y h
  cases s with
  | step a =>
    funext b
    have := congrFun h b
    simp only [Move.act] at this
    by_cases e : b = a
    · subst e; rw [Function.update_self, Function.update_self] at this; exact next_injective this
    · rwa [Function.update_of_ne e, Function.update_of_ne e] at this
  | swap a b =>
    funext c
    have := congrFun h (Equiv.swap a b c)
    simpa [Move.act] using this
theorem run_injective (u : Process n) : Function.Injective (run u) := by
  induction u with
  | nil => exact fun _ _ h => h
  | cons s u ih => exact fun x y h => act_injective s (ih h)

/-- That doing nothing is assigned doing nothing follows from the condition on sequences. -/
theorem nothing (A : Contained m M) (x : Config M) : run (A.assign []) x = x :=
  run_injective (A.assign []) (A.in_turn [] [] x).symm

theorem next_ne (s : State) : next s ≠ s := by revert s; decide

theorem contained_in_none (A : Contained 0 M) : M = 0 := by
  by_contra h
  have a := A.one_phase fun _ => (false, false)
  rw [show ((List.finRange 0).map Move.step : Process 0) = [] from rfl, nothing A] at a
  exact next_ne _ (congrFun a ⟨0, Nat.pos_of_ne_zero h⟩).symm

/-- a contained system as a member held on a page -/
def heldOf (A : Contained m M) : Minimal.Stages.Held m M where
  go u := up (A.assign (dn u))
  still x := by have := nothing A x; rw [run_is] at this; exact this
  in_turn u v x := by
    have := A.in_turn (dn u) (dn v) x
    rw [run_is, run_is, run_is] at this
    show Simple.steps _ (up (A.assign (dn (u ++ v)))) x = _
    rw [show dn (u ++ v) = dn u ++ dn v from List.map_append]; exact this
  as_alone S S' h E P := by
    have k := A.overlaps (dns S) (dns S') ((overlaps_scores _ _).2 (by rw [ups_dns, ups_dns]; exact h))
    have r : ∀ S : Merged m, S.map (fun u => up (A.assign (dn u))) = ups ((dns S).map A.assign) := fun S => by
      simp only [ups, dns, List.map_map]; rfl
    have q := (overlaps_scores ((dns S).map A.assign) ((dns S').map A.assign)).1 (fun e x => by simpa only [List.map_map, Function.comp_def] using k e x) E P
    exact (congrArg (fun T => scores E T P) (r S)).trans (q.trans (congrArg (fun T => scores E T P) (r S')).symm)
  one_turn x := by
    have e : dn (Minimal.Stages.knock m) = (List.finRange m).map .step := by
      unfold Minimal.Stages.knock; simp only [dn, List.map_map]; rfl
    have := A.one_phase x
    rw [run_is] at this
    exact (congrArg (fun u => Simple.steps (sw M) (up (A.assign u)) x) e).trans this

/-- and a member held on a page as a contained system -/
def containedOf (A : Minimal.Stages.Held m M) : Contained m M where
  assign u := dn (A.go (up u))
  in_turn u v x := by rw [run_is, run_is, run_is, up_dn, up_dn, up_dn, show up (u ++ v) = up u ++ up v from List.map_append]; exact A.in_turn _ _ x
  overlaps S S' h e x := by
    have k := A.as_alone (ups S) (ups S') ((overlaps_scores _ _).1 h)
    have r : ∀ S : CoherentSum m, (ups S).map A.go = ups (S.map fun u => dn (A.go (up u))) := fun S => by
      simp only [ups, List.map_map]; refine List.map_congr_left fun u _ => ?_
      simp only [Function.comp_apply]; exact (up_dn _).symm
    have := (overlaps_scores (S.map fun u => dn (A.go (up u))) (S'.map fun u => dn (A.go (up u)))).2 (fun E P => by rw [← r, ← r]; exact k E P) e x
    simpa only [List.map_map, Function.comp_def] using this
  one_phase x := by
    rw [run_is, up_dn]
    have e : up ((List.finRange m).map .step) = Minimal.Stages.knock m := by
      unfold Minimal.Stages.knock; simp only [up, List.map_map]; rfl
    rw [e]; exact A.one_turn x

theorem mat1_up (u : Process n) : mat1 (up u) = matrix u := (matrix_is u).symm

theorem claim5 : Claim5_two_systems := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n M A B com
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · obtain rfl := contained_in_none A
      exact ⟨0, 0, by simp, by ext ⟨i, _⟩; exact i.elim0, by ext i; exact i.elim0, fun u => by ext i; exact i.elim0, fun v => by ext i; exact i.elim0⟩
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · obtain rfl := contained_in_none B
      exact ⟨0, 0, by simp, by ext ⟨_, i, _⟩; exact i.elim0, by ext i; exact i.elim0, fun u => by ext i; exact i.elim0, fun v => by ext i; exact i.elim0⟩
    have t := (@Paper.theorem26 n movers m M m0 n0).2.1 (heldOf A) (heldOf B) fun u v x => by
      have := com (dn u) (dn v) x
      simp only [run_is] at this; exact this
    obtain ⟨k, W, e, w1, w2, ha, hb⟩ := t
    refine ⟨k, W, e, w1, w2, fun u => ?_, fun v => ?_⟩
    · have := ha (up u)
      rw [mat1_up, show (heldOf A).go (up u) = up (A.assign (dn (up u))) from rfl, dn_up, mat1_up] at this
      exact this
    · have := hb (up v)
      rw [mat1_up, show (heldOf B).go (up v) = up (B.assign (dn (up v))) from rfl, dn_up, mat1_up] at this
      exact this
  · intro m n
    obtain ⟨A, B, com, -, -⟩ := @Minimal.Stages.there_they_are movers m n
    refine ⟨containedOf A, containedOf B, fun u v x => ?_⟩
    show run (dn (B.go (up v))) (run (dn (A.go (up u))) x) = run (dn (A.go (up u))) (run (dn (B.go (up v))) x)
    rw [run_is, run_is, run_is, run_is, up_dn, up_dn]; exact com (up u) (up v) x
  · intro m n X Y
    have i1 : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.re h
    have ph : ∀ (k : ℕ) (s : State), z (next^[k] s) = I ^ k * z s := fun k s => by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', show z (next (next^[k] s)) = I * z (next^[k] s) from Simple.val_turn _, ih, pow_succ]; ring
    have pz : ∀ s : State, z s = I ^ phase s * (-(1 + I)) := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> simp [z, phase, pow_succ] <;> ring_nf <;> simp <;> ring
    have one : ∀ (g : ℕ) (x y : State), z (next^[phase x + phase y + g] (false, false)) = -I ^ g / (1 + I) * (z x * z y) := fun g x y => by
      rw [ph, pz x, pz y, pow_add, pow_add, show z (false, false) = -(1 + I) from by simp [z]; ring]
      field_simp
    have amp : ∀ g i j, joint g X Y (i, j) = -I ^ g / (1 + I) * (((X i).map z).sum * ((Y j).map z).sum) := fun g i j => by
      show ((X i).map fun x => ((Y j).map fun y => z (next^[phase x + phase y + g] (false, false))).sum).sum = _
      simp only [one, List.sum_map_mul_left]
      rw [List.sum_map_mul_right]
    refine ⟨amp, fun κ V a g g' => ?_⟩
    have out : ∀ g, (V *ᵥ joint g X Y) a = -I ^ g / (1 + I) * ∑ p, V a p * (((X p.1).map z).sum * ((Y p.2).map z).sum) := fun g => by
      rw [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show joint g X Y p = _ from amp g p.1 p.2]; ring
    rw [out, out, norm_mul, norm_mul]; congr 1
    simp [norm_pow]

end Paper50.Bridge
