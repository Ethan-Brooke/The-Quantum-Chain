/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_entire_delayed_home_entry_is_supplied_by_the_complement
title: All four incoming entries at the successful delayed home cut come from the omitted field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: All four incoming entries at the successful delayed home cut come from the omitted field. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_free_ticks_transport_the_sum_of_the_two_parts
import Theorems.Thm_APFSeeker_one_continuation_distinguishes_the_two_actual_inputs_to_the_same_writer

set_option autoImplicit false

namespace Seeker.Remainder269

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem sourceOfDelay (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let x := start m true false
    let y := start m true true
    let v := incoming m false false
    let w := written (start m false false)
    Executes step Write259.make x y ∧ y.1.2 = kept x.1.2 ∧
    here (six (afterLap true y)) = zeroJ ∧
    here v = late (rest x.1.2) site site ∧
    gainPair false (late (rest x.1.2) site site) ≠ zeroJ ∧
    w.1.2 = onlyAtJ site site (gainPair false (late (rest x.1.2) site site)) := by
  intro x y v w
  have e : Executes step Write259.make x y := ⟨y,⟨Home263.earlyOpen m true,rfl⟩,rfl⟩
  have h : here v = late (rest x.1.2) site site := by
    rw [(apart x).2]
    unfold x v incoming
    rw [Balance268.toOther]
  have stepW : step gTwo gTwo (TurnWriter.writer site) v w :=
    (Home263.service C hc hr m false false).2.2
  have live : gainPair false (here v) ≠ zeroJ := ((WriterBoundary.writer_rule site v w).mp stepW).1
  refine ⟨e,rfl,Balance268.emptyAfter y (gainPair false (here x)) rfl,h,h ▸ live,?_⟩
  rw [← h]
  exact Raw267.writerAction _

end Seeker.Remainder269
