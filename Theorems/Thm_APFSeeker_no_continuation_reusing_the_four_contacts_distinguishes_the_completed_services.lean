/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_no_continuation_reusing_the_four_contacts_distinguishes_the_completed_services
title: First way contacts alone cannot separate either cut even with additional first way addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: First way contacts alone cannot separate either cut even with additional first way addresses. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_finite_word_on_these_contacts_runs_on_both_fields_or_neither
import Theorems.Thm_APFSeeker_the_two_actual_outputs_differ_by_the_mixed_field_at_both_cuts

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

theorem included : inside four := by
  intro r h
  rw [four,keys,ServingMotion.original_records] at h
  rcases Finset.mem_insert.mp h with h | h
  · subst r
    rfl
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨s,p,rfl⟩ := Finset.mem_map.mp h
    have q := Finset.mem_singleton.mp p
    subst s
    rfl
  · obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp h
    trivial

theorem fromCuts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) (ok : inside (charge v)) :
    let x := atGate m true
    let y := atGate m false
    ((∃ z, Executes step v (written x) z) ↔ ∃ z, Executes step v (written y) z) ∧
    ((∃ z, Executes step v (ready x) z) ↔ ∃ z, Executes step v (ready y) z) ∧
    ∀ u t, Executes step v (ready x) u → Executes step v (ready y) t →
      u.1.1 = t.1.1 ∧ u.2 = t.2 ∧ mix g.1.2 u.1.2 = t.1.2 := by
  intro x y
  obtain ⟨a,b⟩ := actual C hc hr m
  exact ⟨(allWords v _ _ ok a).1,allWords v _ _ ok b⟩

theorem fromStart (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) (ok : inside (charge v)) :
    InClass C gTwo (src m) ⟨g,(matched m true).append v⟩ ↔
    InClass C gTwo (src m) ⟨g,(matched m false).append v⟩ := by
  rw [(Witness271.bothOrders C hc hr m true).2.2.2.2.2 v,
      (Witness271.bothOrders C hc hr m false).2.2.2.2.2 v,
      (fromCuts C hc hr m v ok).2.1]

theorem oldFour (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    {g : Ctx} (v : Word Fr gTwo g) (h : charge v ⊆ four) :
    InClass C gTwo (src m) ⟨g,(matched m true).append v⟩ ↔
    InClass C gTwo (src m) ⟨g,(matched m false).append v⟩ :=
  fromStart C hc hr m v (fun r p => included r (h p))

end Seeker.Contact272
