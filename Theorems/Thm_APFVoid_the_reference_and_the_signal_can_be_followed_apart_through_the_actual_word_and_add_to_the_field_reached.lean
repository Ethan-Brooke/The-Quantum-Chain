/-
name: APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached
title: The reference and the signal can be followed apart through the actual word, and add to the field reached
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every native fragment, and so every native word, acts on a sum of two fields term by term.
 2. On an executed word from the 093 start, the field reached is the sum of what the word does to the reference and to the
    signal. Only the whole history need be allowed.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

namespace Astra.FieldSummands093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (JField zeroJ swapJ gainPair tickFirst tickSecond madeF madePairF)

open APFOne.WriterBoundary (addField)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Astra.PortFlight093 Astra.PortDelivery093

private theorem fragment {g h : Ctx} (f : Fr g h) {x a b : St g}
    (part : x.1.2 = addField a.1.2 b.1.2) :
    (act f x).1.2 = addField (act f a).1.2 (act f b).1.2 := by
  cases f with
  | marks => exact part
  | knockBoth =>
    change turnField x.1.2 = addField (turnField _) (turnField _)
    rw [part]; funext p q
    apply Prod.ext <;> apply Num4.ext <;> simp [turnField,addField,turnJ,turn_eq,TwoWays.jadd,nadd] <;> abel
  | grid _ op =>
    cases op with
    | rd | rdPair => exact part
    | tick1 =>
      change tickFirst _ x.1.2 = addField (tickFirst _ _) (tickFirst _ _)
      rw [part]; funext p q
      apply Prod.ext <;> apply Num4.ext <;>
        simp [tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,addField,TwoWays.jadd,nadd] <;> abel
    | tick2 =>
      change tickSecond _ x.1.2 = addField (tickSecond _ _) (tickSecond _ _)
      rw [part]; funext p q
      apply Prod.ext <;> apply Num4.ext <;>
        simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,addField,TwoWays.jadd,nadd] <;> abel
    | mk w p s =>
      change madeF w p s x.1.2 = addField (madeF w p s _) (madeF w p s _)
      rw [part]; funext v y
      cases w <;> cases s <;> by_cases e : v=p <;> by_cases j : y=p <;>
        simp [madeF,TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,TwoWays.gainFirst,
          TwoWays.gainSecond,MarkWorld.partOn,addField,TwoWays.jadd,nadd,e,j,zeroJ]
    | mkPair p s =>
      change madePairF p s x.1.2 = addField (madePairF p s _) (madePairF p s _)
      rw [part]; funext v y
      by_cases e : v=p ∧ y=p <;> cases s <;>
        simp [madePairF,TwoWaysGrid.onlyAtJ,gainPair,addField,TwoWays.jadd,nadd,e,zeroJ]

theorem throughWord {g h : Ctx} (w : Word Fr g h) (x a b : St g)
    (part : x.1.2 = addField a.1.2 b.1.2) :
    (FieldContinuation.terminal w x).1.2 = addField
      (FieldContinuation.terminal w a).1.2 (FieldContinuation.terminal w b).1.2 := by
  induction w with
  | nil => exact part
  | cons f rest ih => exact ih _ _ _ (fragment f part)

/-- Only the full history is required to execute. Applying its field transformations
    separately to the reference and the signal gives the actual reached field. -/
theorem sourceTrace {g : Ctx} (m : Seeker.Contact.Memory) (w : Word Fr gTwo g) {y : St g}
    (go : Executes step w (start m) y) :
    y.1.2 = addField (FieldContinuation.terminal w (FirstPairRecord.start site false m)).1.2
      (FieldContinuation.terminal w (packetRoom m)).1.2 := by
  rw [← Seeker.Pair083.reached83 w go]
  exact throughWord w _ _ _ rfl

end Astra.FieldSummands093
