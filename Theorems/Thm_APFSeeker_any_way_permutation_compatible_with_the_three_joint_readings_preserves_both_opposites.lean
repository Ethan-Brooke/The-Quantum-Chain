/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_any_way_permutation_compatible_with_the_three_joint_readings_preserves_both_opposites
title: Three compatible readings force opposite pairing on every way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Three compatible readings force opposite pairing on every way. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_rooms_determine_the_output_places_and_their_sign_permutations

set_option autoImplicit false

namespace Seeker.Joint306
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Ports094 (signs94)
open Seeker.Groups097 (entry97 group97 family97)
open Seeker.Kin097 (testedAt97)
open Seeker.Dispatch (keys Room)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

private theorem cancelSign (x y : D) : signs94 x + signs94 y = 0 ↔ y = rev x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> decide

theorem necessity (p : Move) (h : three p) : twins p := by
  obtain ⟨k,ne,inj⟩ := places p h
  obtain ⟨u,e⟩ := phase p east north h.1
  let f := fun i : Fin 2 => fun d : D => (p (i,d)).2
  let r := fun i : Fin 2 => (p (i,north)).1
  have left (d : D) :
      atom (p (0,d)) (r 0) = signs94 (f 0 d) ∧ atom (p (0,d)) (r 1) = 0 :=
    ⟨if_pos (k 0 d north),if_neg (fun q => ne ((k 0 d north).symm.trans q))⟩
  have right (d : D) :
      atom (p (1,d)) (r 1) = signs94 (f 1 d) ∧ atom (p (1,d)) (r 0) = 0 :=
    ⟨if_pos (k 1 d north),if_neg (fun q => ne (q.symm.trans (k 1 d north)))⟩
  have eq (i : Fin 2) :
      (u : GaussianInt) * image p north north (r i) = image p north east (r i) :=
    congrFun e (r i)
  have e0 := eq 0
  have e1 := eq 1
  simp only [four,Pi.add_apply, (fun d => (left d).1), (fun d => (right d).2), add_zero] at e0
  simp only [four,Pi.add_apply, (fun d => (left d).2), (fun d => (right d).1), zero_add] at e1
  change (u : GaussianInt) * (signs94 (f 1 north) + signs94 (f 1 west)) =
    signs94 (f 1 east) + signs94 (f 1 north) at e1
  have different : signs94 (f 1 north) + signs94 (f 1 west) ≠
      signs94 (f 1 east) + signs94 (f 1 north) := by
    rw [add_comm (signs94 (f 1 east))]
    intro bad
    have ij : ∀ x y : D, signs94 x = signs94 y → x = y := by decide
    exact (by decide : west ≠ east) (inj 1 (ij _ _ (add_left_cancel bad)))
  have nu : (u : GaussianInt) ≠ 1 := fun hu => different (by rwa [hu,one_mul] at e1)
  apply paired p h
  intro i
  fin_cases i
  · apply (cancelSign _ _).mp
    by_contra nz
    exact nu (mul_right_cancel₀ nz (e0.trans (one_mul _).symm))
  · have avoidE : f 1 east ≠ rev (f 1 north) := by
      intro eq'
      have hz := (cancelSign _ _).mpr eq'
      rw [add_comm] at hz
      exact different (((mul_eq_zero.mp (e1.trans hz)).resolve_left u.ne_zero).trans hz.symm)
    have avoidW : f 1 west ≠ rev (f 1 north) := by
      intro eq'
      have hz := (cancelSign _ _).mpr eq'
      rw [hz,mul_zero] at e1
      exact different (hz.trans e1)
    obtain ⟨⟨a,b⟩,hab⟩ := (Finite.surjective_of_injective (inj 1)) (rev (f 1 north))
    cases a <;> cases b
    · exact (avoidE hab).elim
    · exact hab
    · exact ((by decide : ∀ d : D, d ≠ rev d) _ hab).elim
    · exact (avoidW hab).elim

end Seeker.Joint306
