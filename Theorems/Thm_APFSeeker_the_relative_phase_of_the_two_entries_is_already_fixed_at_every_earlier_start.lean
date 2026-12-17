/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_relative_phase_of_the_two_entries_is_already_fixed_at_every_earlier_start
title: The complex comparison at the earlier corner supplies the required residue before the first knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: The complex comparison at the earlier corner supplies the required residue before the first knock. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_blank_book_and_an_earlier_common_phase_are_exactly_necessary_and_sufficient
import Theorems.Thm_APFSeeker_one_fixed_earlier_field_allows_at_most_one_of_the_two_incoming_signs

set_option autoImplicit false

namespace Seeker.Origin248

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open APFPaper6.TwoWaysGrid (JField)

theorem signStep (F : JField) : earlierSign (turnField F) = earlierSign F := by
  apply Bool.eq_iff_iff.mpr
  simp [earlierSign,turnField,turnJ,uTurn,turnInPlace,qmul,and_comm]

theorem signTurns (n : ℕ) (F : JField) :
    earlierSign ((turnField^[n]) F) = earlierSign F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',signStep,ih]

theorem initialSign {g : Ctx} (w : Word Fr g gTwo) {x : St g} {m : Memory} {i : Bool}
    (a : Executes step w x (entrance m i)) :
    earlierSign x.1.2 = i := by
  have h := (fromStart w a).2.2
  rw [← signTurns (counts w).1 x.1.2,h]
  cases i <;> rfl

/-- Read the residue on the earlier raw field without a reference to
the delivered mark, an answer of the writer or a choice of common phase. -/
theorem initialDelay {g : Ctx} (w : Word Fr g gTwo) {x : St g} {m : Memory} {i : Bool}
    (a : Executes step w x (entrance m i)) (n : ℕ) (z : D) :
    fitsInput (pairRead (J^[n] z) z) i ↔
      n % 4 = if earlierSign x.1.2 then 0 else 2 := by
  rw [initialSign w a]
  exact waitIff n z i

theorem everyDelay (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x : Room} {m : Memory} {i : Bool} (w : Word Fr gTwo gTwo)
    (a : Executes step w x (entrance m i)) (n : ℕ) :
    trial C hr x w m i ∧ ∃ u z : Room,
      Executes step (w.append (pause n)) x u ∧ stable u ∧
      Executes step twiceHere u z ∧ stable z ∧
      (fitsInput (pairOf (native u.2) (native z.2)) i ↔
        n % 4 = if earlierSign x.1.2 then 0 else 2) ∧
      InClass C gTwo x ⟨gTwo,w.append (cycleWord n)⟩ ∧
      history C hr x (w.append (cycleWord n)) (ready (launch (factors i i))) keys 3 := by
  obtain ⟨_,_,_,r,u,z,p,b,q,d,_,k,_,_,_,hh⟩ := allDelays n C hc hr m i
  have t := (prepend C hc hr _ _ a hh).2
  refine ⟨fullTrial C hc hr _ a,u,z,(executes_append step w _ _ _).mpr ⟨_,a,p⟩,b,q,d,?_,
    t.2.2.2.2.1.mpr (Fork240.capacity C hc),t⟩
  rw [initialSign w a]
  rw [r] at k
  exact k

end Seeker.Origin248
