/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_a_complete_exchange_also_misses_the_three_key_receiver_in_either_order
title: No nonzero coupling including a pure exchange fits on the three original keys in either order
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: No nonzero coupling including a pure exchange fits on the three original keys in either order. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_and_full_bill_exclude_a_native_mixed_mirror_step
import Theorems.Thm_APFSeeker_the_three_original_addresses_admit_only_the_opposed_reset_and_the_two_clocks

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (keys)
open Seeker.Trial150 (launch)

theorem exposed {F : JField} {q : V3} (a : stays (see F)) (z : high (see F) q)
    (h : rim F) : (see F site q).2.2 = 0 := by
  by_cases e : F site q = zeroJ
  · simp [see,e,toC,zeroJ]
  rcases h with off|⟨p,v,w,c,b⟩
  · exact (e (off site q)).elim
  have ep : p = site := by
    by_contra n; exact w ((zeroRead _).mp (a p v n))
  subst p
  have eq : v = q := by
    by_contra n
    exact w ((zeroRead _).mp (z v (le_of_not_gt (fun lt => e (b site q lt))) n))
  subst v
  obtain ⟨_,_,y,t⟩ := show (F site q).1.y = 0 ∧ (F site q).1.z = 0 ∧
      (F site q).2.y = 0 ∧ (F site q).2.z = 0 from c site
  simp [see,toC,y,t]

theorem narrowFront {X : Wave} {q : V3} {k : Fin 3} (a : stays X) (z : high X q)
    (p : possibleOld k X) : (X site q).2.2 = 0 := by
  obtain ⟨F,h,rfl⟩ := p
  cases h with
  | seed _ r J =>
    by_cases e : site = r ∧ q = r <;> simp [see,onlyAtJ,e,gainPair,toC,zeroJ]
  | more t => exact exposed a z (rimMore (wider t))

theorem anyStrength {F : JField} (f : narrow 0 F) (c d : ℂ) (hd : d ≠ 0) :
    see F ≠ mix c d initial ∧ see F ≠ mix c d (round initial) ∧
    see F ≠ round (mix c d initial) := by
  have general : form 0 F := Or.imp_right (fun t => Or.inr (wider t)) f
  by_cases h : c ≠ 0
  · exact ⟨noSite general c d h hd,noAfter general c d h hd,noBefore general c d h hd⟩
  have hc : c = 0 := not_not.mp h
  subst c
  obtain ⟨a,z,l⟩ := lone _ (fun p q n => siteZero 0 d _ p q (offHome p q n))
  have b : both (mix 0 d initial) := by
    refine ⟨⟨site,?_⟩,⟨site,?_⟩⟩ <;> rw [homeMix] <;> simp [Prod.ext_iff,hd]
  have dead : ¬ possibleOld 0 (mix 0 d initial) := by
    intro e
    have y := narrowFront a z e
    rw [homeMix] at y
    simp [hd] at y
  refine ⟨fun e => dead (mustOld f a b e),?_,?_⟩
  · intro eq
    have st : stays (round initial) :=
      staysMove (staysMove (staysMove (lone initial offHome).1 1) 2) 0
    have u : stays (mix 0 d (round initial)) := fun p q ne => siteZero 0 d _ _ _ (st p q ne)
    obtain ⟨x,t⟩ := highAfter 0 d
    have br : both (mix 0 d (round initial)) := by
      refine ⟨⟨peak,?_⟩,⟨peak,?_⟩⟩ <;> rw [t] <;> simp [Prod.ext_iff,hd]
    have y := narrowFront u x (mustOld f u br eq)
    rw [t] at y
    simp [hd] at y
  · intro eq
    have t : edges (mix 0 d initial) := by
      refine ⟨site,site,le_rfl,z,l,?_,?_⟩ <;> rw [homeMix] <;> simp [upper,lower,Prod.ext_iff,hd]
    obtain ⟨e1,w1⟩ := carry t 1
    obtain ⟨e2,w2⟩ := carry e1 2
    have w3 := (carry e2 0).2
    have p0 := mustOld f (staysMove (staysMove (staysMove a 1) 2) 0)
      (bothMove (bothMove (bothMove b 1) 2) 0) eq
    have p2 := undoOld (k := 2) w3 p0
    have p1 := undoOld (k := 1) w2 p2
    exact dead (undoOld (k := 0) w1 p1)

theorem threeKeys (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (w : Word Fr gTwo gTwo) (z : Seeker.Dispatch.Room)
    (run : Executes step (Coupling.trial.append w) (launch b) z)
    (bill : charge (Coupling.trial.append w) = keys)
    (c d : ℂ) (hd : d ≠ 0) :
    see z.1.2 ≠ mix c d initial ∧ see z.1.2 ≠ mix c d (round initial) ∧
    see z.1.2 ≠ round (mix c d initial) := by
  obtain ⟨x,h,e⟩ := (executes_append step _ _ _ _).mp run
  have eq : x = served := (Pair083.reached83 _ h).symm.trans (Pair083.reached83 _ (named C hc hr b).2.1.1)
  subst x
  rw [charge_append,Coupling.cost.2.1] at bill
  have bnd : charge w ⊆ keys := Finset.union_eq_left.mp bill
  have seed : narrow 0 served.1.2 := by
    rw [ground]; exact Or.inr (.seed 0 site origin)
  exact anyStrength (onBudget w e seed bnd) c d hd

end

end Seeker.Mirror209
