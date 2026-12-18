/-
APF Foundation Ledger — private research, Seeker 271
name: APFSeeker_both_actual_contacts_run_and_deliver_the_computed_slice_to_the_original_service
title: Both contacts execute from the common source and deliver the two actual receiving slices
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Home263, Raw267, Remainder269 and Persistence270.
statement: Both contacts execute from the common source and deliver the two actual receiving slices. Supplied original world, source and schedules.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_lower_side_uses_only_the_original_home_slice_after_one_tick
import Theorems.Thm_APFSeeker_five_more_ticks_take_the_selected_row_back_to_the_two_home_rows
import Theorems.Thm_APFSeeker_the_same_lower_contact_opens_on_both_inputs_but_changes_the_opposed_sum

set_option autoImplicit false

namespace Seeker.Witness271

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

open Seeker.Raw267 (here reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Home263 (sectionAt toStart)
open Seeker.Fork240 (pos seed extra joined hit echo probe endRoom)
open Seeker.Write259 (make)
open Seeker.Past245 (W)

open Seeker.Pre128 (t0 t1 t2)

theorem crossingField (x : Room) :
    (crossed x).1.2 = Home263.lapOne (tickFirst 0 (tickFirst 2
      (TwoWaysGrid.madeFirstF (pos false) false (tickFirst 1 x.1.2)))) := by
  simp only [crossed,afterLap,t0,t1,t2,lower,act,TiedGrid.act,TiedGrid.made,
    TwoWaysGrid.madeF,Home263.lapOne]
  rfl

theorem physical (m : Memory) (e : Bool) :
    let x := start m true e
    let j := inlet (reference m) e
    let y := atGate m e
    (act t0 x).1.1 slot = false ∧ runs lower (act t0 x) ∧
    Executes step carry x y ∧ y.1.1 slot = true ∧
    y.1.2 site = onlyAtJ site site (back j) site ∧
    Executes step (launch m e) (src m) y := by
  intro x j y
  have loc : x.1.2 site = onlyAtJ site site j site := located m e
  have atH : here x = j := by rw [here,loc,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  have go := openLow x (atH.symm ▸ (picked (reference m) e).1)
  have run : Executes step carry x y :=
    ⟨_,⟨trivial,rfl⟩,_,⟨go,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  refine ⟨Home263.clean m true e slot (by decide),go,run,?_,?_,
    (executes_append step _ _ _ _).mpr ⟨x,Home263.toLaunch m true e,run⟩⟩
  · change Function.update x.1.1 slot true slot = true
    exact Function.update_self ..
  · change (crossed x).1.2 site = _
    rw [crossingField,filterSlice _ j loc,homeReturn]

theorem serves (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool) :
    let x := atGate m e
    let j := back (inlet (reference m) e)
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (written x).1.2 = Home263.outputField j ∧ (ready x).1.2 = Home263.outputField j := by
  intro x j
  obtain ⟨go,h⟩ := Home263.serviceAtSlice x j false (physical m e).2.2.2.2.1
    (picked (reference m) e).2
  obtain ⟨a,b,c⟩ := Source241.fullRun C hc hr x go
  have eq := h.trans (Source241.fieldAtWrite _ j rfl)
  exact ⟨a,b,c,eq,eq⟩

end Seeker.Witness271
