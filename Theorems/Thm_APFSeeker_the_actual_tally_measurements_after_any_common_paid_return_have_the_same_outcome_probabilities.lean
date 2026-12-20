/-
APF Foundation Ledger — private research, Seeker 312
name: APFSeeker_the_actual_tally_measurements_after_any_common_paid_return_have_the_same_outcome_probabilities
title: Every chain tally measurement after any further represented run agrees at paid returns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, master 35114ec.
statement: Every chain tally measurement after any further represented run agrees at paid returns. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_pair_supplies_a_nonzero_tally_and_each_finite_measurement_has_normalized_nonnegative_weights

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

/-- The identification is by the existing family on the actual mark memory. -/
theorem ringNumber {s t : Room} (e : context89 s.2 = context89 t.2) :
    num s.2 = num t.2 := by
  unfold num family89
  rw [e]

/-- No B01 numerical descent hypothesis. Native returns are paid. The subsequent
tally action and measurement are the chain's numerical semantics. -/
theorem afterReturn {C : NNReal} {x y : Room} {w v : Word Fr gTwo gTwo}
    (e : remaining C x w = remaining C y v)
    (ka : keys ⊆ charge w) (kb : keys ⊆ charge v)
    (u : Word Fr gTwo gTwo) {s : Room}
    (a : Executes step (w.append u) x s)
    (ad : InClass C gTwo x ⟨gTwo,w.append u⟩) :
    InClass C gTwo y ⟨gTwo,v.append u⟩ ∧
    ∃ t, Executes step (v.append u) y t ∧ context89 s.2 = context89 t.2 ∧
      (∀ j, charge ((w.append u).append (cellTest90 j)) = charge (w.append u) ∧
        charge ((v.append u).append (cellTest90 j)) = charge (v.append u)) ∧
      ∀ (r : List (RMove 2)) (M : TalMs 2) (i : Fin M.1),
        (tallyFragment 2).weight
            ((tallyProcesses 2).act r ⟨num s.2,nonzero s⟩) (M.2.1 i) =
          (tallyFragment 2).weight
            ((tallyProcesses 2).act r ⟨num t.2,nonzero t⟩) (M.2.1 i) := by
  obtain ⟨bd,t,b,same,bill⟩ := follow e ka kb u a ad
  refine ⟨bd,t,b,same,bill,?_⟩
  have z : (⟨num s.2,nonzero s⟩ : TalSt 2) = ⟨num t.2,nonzero t⟩ :=
    Subtype.ext (ringNumber (s := s) (t := t) same)
  intro r M i
  rw [z]

/-- A complete initial profile also fixes the original ring data before any spending. -/
theorem fromStart {C : NNReal} {s t : Room}
    (e : InClass C gTwo s = InClass C gTwo t) : num s.2 = num t.2 := by
  apply ringNumber (s := s) (t := t)
  apply contexts
  intro j
  apply Bool.eq_iff_iff.mpr
  exact (cellTestRuns90 C s j).symm.trans
    ((Iff.of_eq (congrFun e ⟨gTwo,cellTest90 j⟩)).trans (cellTestRuns90 C t j))

end Seeker.Prediction312
