/-
APF Foundation Ledger — private research, Seeker 306
name: APFSeeker_all_sixteen_presentations_have_their_paired_tests_precisely_when_three_agree
title: Three joint equalities are necessary and sufficient for pairwise operational separation on the full chosen sector
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, R154/159/202, B01, B06, master c6070f7 rows 610–612 and 2279.
statement: Three joint equalities are necessary and sufficient for pairwise operational separation on the full chosen sector. This tests permutations on the two-ring ways at the selected original receiver. No general realization or classification of native holds is assumed.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_three_answers_are_equivalent_to_paid_separation_of_all_proposed_joint_outputs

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

theorem sameCode (p : Move) (h : three p) (x y z w : D)
    (e : Five097.bits97 x y = Five097.bits97 z w) :
    joint p x y = joint p z w := by
  let read := fun t : Bool × D => if t.1 then joint p east t.2 else probe p north
  have form (u v : D) : joint p u v = read (Five097.bits97 u v) := by
    have free : joint p north v = probe p north := by
      rcases v with ⟨_ | _,_ | _⟩
      · exact h.1
      · exact fourth p h
      · rfl
      · exact h.2.symm
    have move (a b : D) (eq : tally a v = tally b v) : joint p a v = joint p b v := by
      unfold joint image
      rw [eq]
    rcases u with ⟨_ | _,_ | _⟩
    · rfl
    · exact (move south north (sameTally v).1.symm).trans free
    · exact free
    · exact move west east (sameTally v).2.symm
  exact (form x y).trans ((congrArg read e).trans (form z w).symm)

open LawsOfForm (value)
open Seeker.Families090 (cellTest90)

theorem distinguish (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (m : Memory) (p : Move) :
    observable C b m p ↔ three p := by
  refine ⟨fixedAnswer C hc hr b m p,?_⟩
  intro h x y z w no
  by_contra bad
  apply no
  apply sameCode p h
  have cell (j : Fin 18) :
      value ((packed97 x y).2 j) = value ((packed97 z w).2 j) := by
    apply Bool.eq_iff_iff.mpr
    rw [← (Chain097.nextUse97 C hc hr b m x y j).2.2.1,
      ← (Chain097.nextUse97 C hc hr b m z w j).2.2.1]
    exact Classical.byContradiction (fun ne => bad ⟨⟨gTwo,cellTest90 j⟩,ne⟩)
  exact (Five097.packedBits97 x y).symm.trans
    ((congrArg₂ Prod.mk (cell 4) (congrArg₂ Prod.mk (cell 13) (cell 17))).trans
      (Five097.packedBits97 z w))

end Seeker.Joint306
