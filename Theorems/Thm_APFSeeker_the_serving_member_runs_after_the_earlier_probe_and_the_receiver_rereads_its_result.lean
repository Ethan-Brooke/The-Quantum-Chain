/-
APF Foundation Ledger — private research, Seeker 262
name: APFSeeker_the_serving_member_runs_after_the_earlier_probe_and_the_receiver_rereads_its_result
title: The admitted preparation retains the original service and full task and pays four keys including the reread
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on paid continuation words, Paper 5 Supplement v7.33 on sign synchronization, TiedGrid, APFOne, Arrival255, Gate258 and Write259.
statement: The admitted preparation retains the original service and full task and pays four keys including the reread. Supplied original world and source. The earlier field test keeps its own address.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_six_ticks_and_writer_preserve_the_full_held_task_after_the_probe
import Theorems.Thm_APFSeeker_any_retained_lower_probe_rules_out_the_old_carrier_even_after_more_steps
import Theorems.Thm_APFSeeker_executing_a_proposed_word_fixes_the_held_answer_and_the_field_answer_separately

set_option autoImplicit false

namespace Seeker.Probe262

open APFPaper1.Continuation APFPaper6 APFOne
open APFPaper6.TurnRule3 (Num4 V3)
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField onlyAtJ zeroJ tickFirst tickSecond swapJ madeFirstF)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (ready history seed)
open Seeker.Source241 (written)
open Seeker.Loader244 (inlet)
open Seeker.Past245 (W)
open Seeker.Origin248 (bottom)
open Seeker.Arrival255 (src loadField rightSource)
open Seeker.Start256 (savedBit watch pause atTime remaining)
open Seeker.Write259 (cleared heading toReset)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.Contact249 (packetAt)
open Seeker.Ancestry250 (gainFor)
open Seeker.Pair083 (named83)
open Seeker.Match128 (six)
open Seeker.Return (cls satisfies)

theorem freshPair (m : Memory) (i : Bool) :
    (six (start m i)).1.1 Write259.key = false ∧
    (written (start m i)).1.1 Write259.key = true := by
  constructor
  · change Function.update (cleared m i).1.1 (address i) true Write259.key = false
    rw [Function.update_of_ne (by intro h; cases h)]
    cases i <;> rfl
  · change Function.update (six (start m i)).1.1 Write259.key true Write259.key = true
    exact Function.update_self ..

theorem receipt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := src m
    let y := ready (start m i)
    history C hr x (route m i) y (spent i) 4 ∧
    Executes step (ask i) y y ∧ history C hr x (checked m i) y (spent i) 4 := by
  intro x y
  obtain ⟨_,p,_⟩ := service C hc hr m i
  obtain ⟨c,d⟩ := bill C hc hr m i
  have r : Executes step (route m i) x y :=
    (executes_append step _ _ _ _).mpr ⟨_,toLaunch m i,p.1⟩
  have on : y.1.1 (address i) = true := by
    apply (First224.bookLaw (route m i) r _).mpr
    rw [c]
    exact Or.inr (Finset.mem_insert_self _ _)
  have askOn := (read y y i).mpr ⟨on,rfl⟩
  have f : Executes step (checked m i) x y :=
    (executes_append step _ _ _ _).mpr ⟨_,r,askOn⟩
  exact ⟨⟨r,p.2.1,c,Relative225.price C x y _ r _ c _ (amount i)⟩,askOn,
    ⟨f,p.2.1,d,Relative225.price C x y _ f _ d _ (amount i)⟩⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let x := start m i
    let y := ready x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toStart m i) (src m) x ∧ InClass C gTwo x sameWord.val ∧
    history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (six x) (written x) ∧
    (six x).1.1 Write259.key = false ∧ (written x).1.1 Write259.key = true ∧
    history C hr (src m) (route m i) y (spent i) 4 ∧
    Executes step (ask i) y y ∧ history C hr (src m) (checked m i) y (spent i) 4 := by
  intro x y
  have o := Arrival255.original C hc hr m i
  obtain ⟨a,b,c⟩ := service C hc hr m i
  obtain ⟨e,f⟩ := freshPair m i
  exact ⟨o.1,o.2.1,o.2.2.1,toLaunch m i,a,b,c,e,f,receipt C hc hr m i⟩

end Seeker.Probe262
