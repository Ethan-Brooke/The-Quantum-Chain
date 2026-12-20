/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_agreement_on_every_reached_tally_does_not_control_an_unvisited_way
title: Even an additive involution can agree with identity on this sector and fail the unrestricted tally law
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Even an additive involution can agree with identity on this sector and fail the unrestricted tally law. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_OneUnvisitedWayInTheAcceptedTwoMemberExperiment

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

theorem missing (x y : D) : tally x y (0,east) = 0 := by
  unfold tally
  rw [Kin097.testedList97]
  simp only [tallyN,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Pi.add_apply]
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

theorem agrees (k : ℤ) (x y : D) : bend k (tally x y) = tally x y := by
  funext w
  simp [bend,missing]

theorem adds (k : ℤ) (s t : W → ℤ) : bend k (s+t) = bend k s + bend k t := by
  funext w
  simp only [bend,Pi.add_apply,mul_add]
  split
  · abel
  · split <;> abel

theorem nonnegative (t : W → ℤ) (h : ∀ w, 0 ≤ t w) (w : W) : 0 ≤ bend 1 t w := by
  unfold bend
  split
  · subst w
    simp
  · split
    · rw [one_mul]
      exact add_nonneg (h _) (h _)
    · exact h w

theorem undo : Function.Involutive (bend 2) := by
  intro t
  funext w
  by_cases e : w = (0,east)
  · subst w
    simp only [bend,if_true]
    ring
  · by_cases n : w = (0,north)
    · subst w
      simp only [bend,if_neg e,if_true]
      ring
    · simp only [bend,e,n,if_false]

theorem fails (k : ℤ) (ne : k ≠ 0) :
    numN (tallyN (Fiber220.pair true)) = numN (tallyN (Fiber220.pair false)) ∧
    numN (bend k (tallyN (Fiber220.pair true))) ≠
      numN (bend k (tallyN (Fiber220.pair false))) := by
  refine ⟨Fiber220.oneNumber,?_⟩
  intro eq
  have e := congrFun
    ((APFSib.GaussianFromOM.two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity _ _).mp eq)
    (0,false,false)
  simp [APFOriented.omult,oppN,bend,east,north,Fiber220.before] at e
  exact ne (by omega)

end Seeker.Joint306
