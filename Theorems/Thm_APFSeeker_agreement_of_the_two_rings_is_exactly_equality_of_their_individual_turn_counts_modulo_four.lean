/-
APF Foundation Ledger — private research, Seeker 251
name: APFSeeker_agreement_of_the_two_rings_is_exactly_equality_of_their_individual_turn_counts_modulo_four
title: The two outputs stay paired to their copy exactly at equal residues of independent turns
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 144, 182, 193, 200 and Ancestry250.
statement: The two outputs stay paired to their copy exactly at equal residues of independent turns. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoOutputsOfOneRingAndTwoRingsOfOneRoom

set_option autoImplicit false

namespace Seeker.Side251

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
theorem agreement (u v : ℕ) (d : D) :
    Ancestry250.along v d = Ancestry250.along u d ↔ u % 4 = v % 4 := by
  unfold Ancestry250.along
  rw [rotation v,rotation u]
  exact (show ∀ x : D, ∀ a b : Fin 4, J^[b.val] x = J^[a.val] x ↔ a.val = b.val by
    decide +kernel) d ⟨u % 4,Nat.mod_lt _ (by decide)⟩ ⟨v % 4,Nat.mod_lt _ (by decide)⟩

theorem sameResidue {s : Room} {i : Bool} {d : D} {u v : ℕ} (h : chart i d u v s) :
    linked s ↔ u % 4 = v % 4 := by
  change (view s).2.1 = (view s).1 ↔ _
  rw [h.2.2.2.1,h.2.2.2.2,agreement]

theorem calibratedLink {s : Room} {i : Bool} {d : D} {u v : ℕ}
    (h : chart i d u v s) (a : Agree (0,0) site bottom (startRow s)) :
    linked s ↔ v % 4 = 0 := by
  rw [sameResidue h, (firstIff h).1.mp a,eq_comm]

end Seeker.Side251
