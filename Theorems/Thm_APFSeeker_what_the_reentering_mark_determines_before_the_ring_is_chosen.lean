/-
APF Foundation Ledger — private research, Seeker 189
name: APFSeeker_what_the_reentering_mark_determines_before_the_ring_is_chosen
title: The ordered two-leg re-entry fixes the sign sequence and leaves other changes necessary
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Rows 770 and 1539, the common orientation on one edge and the state action of the half turn.
statement: No circuit is supplied. An ordered one-step loop fixes the sign sequence, not a change confined to those positions. On the four states with the half-turn renaming the latter cannot be a held successor.
-/
import Theorems.Thm_APFSeeker_the_half_turn_requires_two_other_marks_to_follow_the_two_signs
import Theorems.Thm_APFSib_the_re_entering_mark_read_on_its_two_sides_with_each_leg_one_step_steps_by_the_knock_one_crossing_on_the_loop_gives_the_square_root_a_third_leg_does_not

set_option autoImplicit false

namespace Seeker.Sign189
open APFSib.EightMarks (ReadByTwo QuarterTurns)
open APFOne.TheRingsConditions


open APFSib.ReEntryInSteps
open APFPaper5.K2.RunOfKnocks (knock)

/-- There is no unspecified pair value on which an extension could differ. -/
theorem uniquePair {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (sense : h 1 q = h 0 p) (f : Bool × Bool → Bool × Bool)
    (fix : ∀ c, f (h c p,h c q) = (h (c+1) p,h (c+1) q)) : f = knock := by
  have full : ∀ y : Fin 4 → Bool × Bool, (∀ a d, a ≠ d → y a ≠ y d) →
      ∀ z, ∃ c, y c = z := by decide +kernel
  funext z
  obtain ⟨c,e⟩ := full (fun t => (h t p,h t q)) b.2 z
  have law := signLaw h p q b r sense c
  exact (congrArg f e.symm).trans ((fix c).trans
    ((show (h (c+1) p,h (c+1) q) = knock (h c p,h c q) from
      Prod.ext law.1 law.2).trans (congrArg knock e)))

theorem heldPath {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (o i : ℕ → Bool) (crossing : ∀ t, o (t+1) = !i t)
    (returning : ∀ t, i (t+1) = o t)
    (start : (o 0,i 0) = (h 0 p,h 0 q)) (orient : i 1 = h 1 q) :
    ∀ t : ℕ, (o t,i t) = (h (((fun a : Fin 4 => a + 1)^[t]) 0) p,h (((fun a : Fin 4 => a + 1)^[t]) 0) q) := by
  have sense : h 1 q = h 0 p := orient.symm.trans
    ((returning 0).trans (congrArg Prod.fst start))
  have law := signLaw h p q b r sense
  have path := the_re_entering_mark_with_each_leg_one_step_steps_by_the_knock o i crossing returning
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    rw [path,ih,Function.iterate_succ_apply']
    exact Prod.ext (law _).1.symm (law _).2.symm

theorem noIsolatedHold {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (b : ReadByTwo h p q) (r : QuarterTurns h p q)
    (σ : Equiv.Perm (Fin n)) (s : ∀ c i, h (c+2) (σ i) = h c i) (c : Fin 4)
    (x : Fin n → Bool) (same : ∀ j, j ≠ p → j ≠ q → x j = h c j)
    (paired : (x p,x q) = (h (c+1) p,h (c+1) q)) : ∀ d : Fin 4, x ≠ h d := by
  intro d e
  have next : d = c+1 := by
    by_contra ne
    exact b.2 d (c+1) ne (e ▸ paired)
  subst d
  obtain ⟨a,j,_,jp,jq,ch,front,back⟩ := compensation h p q b r σ s c
  have stayed : h (c+1) j = h c j := (congrFun e j).symm.trans (same j jp jq)
  exact ch (back.symm.trans (stayed.symm.trans front))

end Seeker.Sign189
