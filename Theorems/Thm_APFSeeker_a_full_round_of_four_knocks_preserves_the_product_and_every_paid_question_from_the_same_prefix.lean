/-
APF Foundation Ledger — private research, Seeker 311
name: APFSeeker_a_full_round_of_four_knocks_preserves_the_product_and_every_paid_question_from_the_same_prefix
title: The four-knock alternative preserves every paid distinction without requiring literal raw return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, compact 097, 222–233, 307, Sib 618, master 35114ec.
statement: The four-knock alternative preserves every paid distinction without requiring literal raw return. The original world is supplied. Current presentations do not change a past launch.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheFullRoundOfFourActualKnocksAtTheFirstHeldPlace

set_option autoImplicit false

namespace Seeker.Product311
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

theorem lapPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) :
    paid C hr x (w.append lap) (lapEnd s) ∧ reading (lapEnd s) = reading s ∧
      future C x (w.append lap) = future C x w := by
  have a := turnPaid p 0
  have b := turnPaid a 0
  have c := turnPaid b 0
  have d := turnPaid c 0
  simp only [Word.append_assoc] at d
  have q : paid C hr x (w.append lap) (lapEnd s) := d
  have left : signAt (lapEnd s) 0 = signAt s 0 := by
    unfold lapEnd
    rw [signTurn _ c.2.2.1.2.2 0,signTurn _ b.2.2.1.2.2 0,
      signTurn _ a.2.2.1.2.2 0,signTurn _ p.2.2.1.2.2 0]
    simp [spin]
  have right : signAt (lapEnd s) 1 = signAt s 1 := by
    unfold lapEnd
    simp only [signOther _ 0 1 (by decide)]
  have prod : reading (lapEnd s) = reading s := by
    rw [multiply,multiply,left,right]
  exact ⟨q,prod,(complete q p rfl).mpr ⟨prod,(two q p).mpr left⟩⟩

end Seeker.Product311
