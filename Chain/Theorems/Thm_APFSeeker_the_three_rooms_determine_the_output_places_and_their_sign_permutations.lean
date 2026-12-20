/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_the_three_rooms_determine_the_output_places_and_their_sign_permutations
title: Each input ring has its own output place and its own permutation of signs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Each input ring has its own output place and its own permutation of signs. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_agreement_on_three_reached_rooms_forces_a_common_output_ring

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

theorem places (p : Move) (h : three p) :
    stays p ∧ (p (0,north)).1 ≠ (p (1,north)).1 ∧
      ∀ i : Fin 2, Function.Injective (fun d : D => (p (i,d)).2) := by
  have g := togetherRing p h
  have inj : Function.Injective (fun d : D => (p (1,d)).2) := by
    intro x y e
    exact congrArg Prod.snd (p.injective (Prod.ext ((g x).trans (g y).symm) e))
  have apart (x : D) : (p (0,x)).1 ≠ (p (1,north)).1 := by
    intro bad
    obtain ⟨y,hy⟩ := (Finite.surjective_of_injective inj) (p (0,x)).2
    have e : ((1 : Fin 2),y) = (0,x) := p.injective (Prod.ext ((g y).trans bad.symm) hy)
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst e)
  have fixed : stays p := by
    intro i x y
    fin_cases i
    · have k : ∀ i j k : Fin 2, i ≠ k → j ≠ k → i = j := by decide
      exact k _ _ _ (apart x) (apart y)
    · exact (g x).trans (g y).symm
  refine ⟨fixed,apart north,fun i x y e => ?_⟩
  exact congrArg Prod.snd (p.injective (Prod.ext (fixed i x y) e))

private theorem byOnePair (f : D → D) (inj : Function.Injective f)
    (e : f south = rev (f north)) : ∀ x, f (rev x) = rev (f x) := by
  have aux : ∀ a b c d : D, a ≠ b → a ≠ c → b ≠ c → d ≠ b → d ≠ c →
      d = rev a → c = rev b := by
    intro a b c d
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
      rcases c with ⟨_ | _, _ | _⟩ <;> rcases d with ⟨_ | _, _ | _⟩ <;> decide
  have w : f west = rev (f east) :=
    aux _ _ _ _ (inj.ne (by decide : north ≠ east)) (inj.ne (by decide : north ≠ west))
      (inj.ne (by decide : east ≠ west)) (inj.ne (by decide : south ≠ east)) (inj.ne (by decide : south ≠ west)) e
  have inv : ∀ x, rev (rev x) = x := by decide
  rintro ⟨_ | _, _ | _⟩
  · exact w
  · exact (inv (f north)).symm.trans (congrArg rev e.symm)
  · exact e
  · exact (inv (f east)).symm.trans (congrArg rev w.symm)

theorem paired (p : Move) (h : three p)
    (e : ∀ i : Fin 2, (p (i,south)).2 = rev (p (i,north)).2) : twins p := by
  obtain ⟨k,_,inj⟩ := places p h
  rintro ⟨i,d⟩
  exact Prod.ext (k i (rev d) d) (byOnePair _ (inj i) (e i) d)

end Seeker.Joint306
