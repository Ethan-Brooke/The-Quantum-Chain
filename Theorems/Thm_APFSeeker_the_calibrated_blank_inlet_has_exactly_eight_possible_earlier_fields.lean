/-
APF Foundation Ledger — private research, Seeker 253
name: APFSeeker_the_calibrated_blank_inlet_has_exactly_eight_possible_earlier_fields
title: The exact packet family is closed under following any earlier executed arrival backwards
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200, Contact249, Ancestry250, Side251 and Reference252.
statement: The exact packet family is closed under following any earlier executed arrival backwards. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheEarlierFieldAndTheValuesOfTheTwentyIncomingCells

set_option autoImplicit false

namespace Seeker.Origins253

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

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
open Seeker.Ancestry250
open APFOccupant.RingWordsSpread (RMove)
open APFSib.K2OnTallies (sMove sRun)
open APFOccupant APFSib.FormInSteps
open Seeker.Side251 (reading rawPair nativeRound)
open APFMark.Inside (modulator knockIn cellIn ringWireIn feedBack)
open APFMark.Wired (a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part)
open Seeker.Reference252 (saved localRing contactReadings named252)
open APFMark.Inside (knockFirstWire knockSecondWire)

theorem turnsInjective : Function.Injective turnField := by
  intro a b e
  funext p q
  have h := congrFun (congrFun e p) q
  simp only [turnField,turnJ,turnInPlace,uTurn,qmul,Prod.mk.injEq,Num4.ext_iff] at h
  simp [Prod.ext_iff,Num4.ext_iff] at h ⊢
  tauto

theorem fromLabel (p : Label) :
    let z := feed p site bottom
    (((decide (z.1.r < 0),decide (z.1.x < 0)),earlierSign (feed p)) : Label) = p := by
  rcases p with ⟨⟨a,b⟩,i⟩
  cases a <;> cases b <;> cases i <;> rfl

theorem feedInjective : Function.Injective feed := by
  intro p q h
  have a := fromLabel p
  rw [h] at a
  exact a.symm.trans (fromLabel q)

theorem beforeTurns (F : JField) (n : ℕ) (d : D) (i : Bool)
    (a : (turnField^[n]) F = feed (d,i)) :
    ∃ p, F = feed p := by
  obtain ⟨z,e⟩ := (show Function.Surjective (J^[n]) from
    Function.Surjective.iterate (show Function.Surjective J from
      fun b => ⟨reverseD b,(show ∀ x : D, J (reverseD x) = x by decide) _⟩) n) d
  refine ⟨(z,i),turnsInjective.iterate n ?_⟩
  rw [a]
  have k := orbitStep z i n
  rw [e] at k
  exact k.symm

theorem origin {x : Room} {m : Memory} {i : Bool} {w : W}
    (a : Executes step w x (cutAt m i)) : possible x := by
  refine ⟨fun r => Bool.eq_false_iff.mpr fun hy =>
    Bool.false_ne_true ((First224.bookLaw w a r).mpr (Or.inl hy)),?_⟩
  exact beforeTurns _ (counts w).1 (headRead (entrance m i)) i (earlier a).2.2.1

end Seeker.Origins253
