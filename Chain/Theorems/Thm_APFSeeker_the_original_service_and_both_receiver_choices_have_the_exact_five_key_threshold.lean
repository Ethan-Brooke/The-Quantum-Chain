/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_original_service_and_both_receiver_choices_have_the_exact_five_key_threshold
title: The original service and both receiver choices give the exact threshold on the matched histories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The original service and both receiver choices give the exact threshold on the matched histories. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_full_task_and_every_spent_key_survive_the_single_way_readout
import Theorems.Thm_APFSeeker_the_fifth_contact_is_sharp_for_the_two_actual_service_outcomes
import Theorems.Thm_APFSeeker_the_lower_contact_rules_out_any_later_restoration_of_the_designated_class

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e again : Bool) :
    let x := atGate m e
    let y := ready x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial y keys 3 ∧
    step gTwo gTwo (TurnWriter.writer site) (Match128.six x) (written x) ∧
    cls C (written x) ≠ (alignTwo C hr site).carrier ∧
    history C hr (src m) (matched m e) y four 4 ∧
    charge (completed m e again) = Fork240.five false false ∧
    (InClass C gTwo (src m) ⟨gTwo,completed m e again⟩ ↔
      (again = false ∨ e = false) ∧ 5 ≤ cap C gTwo) ∧
    ((again = false ∨ e = false) →
      history C hr (src m) (completed m e again) (reached m e again)
        (Fork240.five false false) 5) := by
  intro x y
  obtain ⟨a,b,c,d,k,t,_⟩ := Witness271.fourService C hc hr m e
  exact ⟨a,b,c,d,k,t,Witness271.changedCarrier C hc hr m e,bothOrders C hc hr m e,
    allFive C hc hr m e again,admitted C hc hr m e again,
    fun ok => (live C hc hr m e again ok).2.2.2⟩

theorem exactlyWhen (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    (∃ (g : Ctx) (v : Word Fr gTwo g),
      ¬ (InClass C gTwo (src m) ⟨g,(matched m true).append v⟩ ↔
        InClass C gTwo (src m) ⟨g,(matched m false).append v⟩)) ↔
    (InClass C gTwo (src m) ⟨gTwo,completed m false true⟩ ∧
      ¬ ∃ z, Executes step (completed m true true) (src m) z) := by
  constructor
  · rintro ⟨g,v,d⟩
    have hi : 5 ≤ cap C gTwo := le_of_not_gt (fun h => d ((sharp C hc hr m).mpr h v))
    rw [admitted C hc hr,executed C hc hr]
    exact ⟨⟨Or.inr rfl,hi⟩,by decide⟩
  · rintro ⟨h,no⟩
    exact ⟨gTwo,sequence true,fun e => no (e.mpr h).1⟩

end Seeker.Contact272
