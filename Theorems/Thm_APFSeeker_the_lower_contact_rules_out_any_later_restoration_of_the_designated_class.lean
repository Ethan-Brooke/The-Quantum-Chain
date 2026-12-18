/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_lower_contact_rules_out_any_later_restoration_of_the_designated_class
title: No further native continuation can restore the old carrier after the fourth contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: No further native continuation can restore the old carrier after the fourth contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_common_carrier_and_the_same_spent_union_fix_every_remaining_admission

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

theorem noReturn (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y : Room} {u : W} (e : Executes step u x y)
    (paid : ¬ charge u ⊆ keys) (v : W) (z : Room) (r : Executes step v y z) :
    cls C z ≠ (alignTwo C hr site).carrier := by
  intro h
  have en := (executes_append step u v x z).mpr ⟨y,e,r⟩
  have sub := Source241.noExtra C hc hr (u.append v) en h
  rw [charge_append] at sub
  exact paid (Finset.Subset.trans Finset.subset_union_left sub)

theorem permanent (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e : Bool)
    (v : W) (z : Room) (r : Executes step v (ready (atGate m e)) z) :
    z.1.1 slot = true ∧ cls C z ≠ (alignTwo C hr site).carrier := by
  have h := Witness271.bothOrders C hc hr m e
  have present : Sum.inl slot ∈ charge (matched m e) := by
    rw [h.2.2.1,four]
    exact Finset.mem_insert_self ..
  have live := (First224.bookLaw _ h.1 slot).mpr (Or.inr present)
  exact ⟨(First224.bookLaw v r slot).mpr (Or.inl live),
    noReturn C hc hr h.1 (fun sub => Witness271.fresh.1 (sub present)) v z r⟩

end Seeker.Contact272
