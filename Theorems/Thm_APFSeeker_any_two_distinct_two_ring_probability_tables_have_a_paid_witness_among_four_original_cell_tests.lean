/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_any_two_distinct_two_ring_probability_tables_have_a_paid_witness_among_four_original_cell_tests
title: A difference between two complete probability tables always has a witness among four old-key cell offers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: A difference between two complete probability tables always has a witness among four old-key cell offers. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_native_cell_offer_matches_the_opposite_extreme_probabilities_after_the_two_paid_turns

set_option autoImplicit false

namespace Seeker.Prediction312
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222
open Seeker.Self232
open Seeker.Keep233
open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.Reuse116 (remaining)
open APFSib.OriginalResidual (residual one_residual_stays_one_after_any_further_word)
open APFSib.TheFarEndOnTallies APFSib.K2OnTallies APFOccupant.RingWordsSpread Matrix
open APFSib.K2Readout (state)
open APFOccupant.RingWords (toCN)
open scoped ComplexOrder


theorem four {s t : Room}
    (h : ∀ j ∈ ({4,8,13,17} : Finset (Fin 18)), value (s.2.2 j) = value (t.2.2 j)) :
    chance s = chance t := by
  have both : ∀ k : Fin 2, signAt s k = signAt t k := by
    intro k
    fin_cases k
    · exact Prod.ext (h 4 (by decide)) (h 8 (by decide))
    · exact Prod.ext (h 13 (by decide)) (h 17 (by decide))
  have eq : num s.2 = num t.2 := by
    funext k
    exact (parts s.2 k).trans ((congrArg
      (fun a : Signs => (⟨APFMark.Inside.signZ a.1,APFMark.Inside.signZ a.2⟩ : GaussianInt))
      (both k)).trans (parts t.2 k).symm)
  unfold chance
  rw [eq]

/-- The disjunction picks the successful experiment. On the other input the
same offer fails. The two histories need not have equal traveling fields. -/
theorem witness {C : NNReal} (hc : 1 ≤ C) {hr : Respects C} {x y s t : Room}
    {w v : Word Fr gTwo gTwo} (p : paid C hr x w s) (q : paid C hr y v t)
    (diff : chance s ≠ chance t) :
    ∃ j ∈ ({4,8,13,17} : Finset (Fin 18)),
      ((∃ z, Persistence307.paid C hr x (w.append (cellTest90 j)) z) ∧
        ¬ remaining C y v ⟨gTwo,cellTest90 j⟩) ∨
      ((∃ z, Persistence307.paid C hr y (v.append (cellTest90 j)) z) ∧
        ¬ remaining C x w ⟨gTwo,cellTest90 j⟩) := by
  by_contra bad
  apply diff
  apply four
  intro j hj
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro a
    by_contra b
    exact bad ⟨j,hj,Or.inl ⟨probePaid hc p j a,
      fun go => b ((atCut q.1 q.2.1 (by rw [q.2.2.2.1]) j).1.mp go)⟩⟩
  · intro b
    by_contra a
    exact bad ⟨j,hj,Or.inr ⟨probePaid hc q j b,
      fun go => a ((atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j).1.mp go)⟩⟩

end Seeker.Prediction312
