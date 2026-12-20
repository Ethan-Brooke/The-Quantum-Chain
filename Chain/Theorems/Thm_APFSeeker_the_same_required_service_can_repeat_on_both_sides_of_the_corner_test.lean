/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_same_required_service_can_repeat_on_both_sides_of_the_corner_test
title: Both approaches repeat the original service and any required successful continuation answers transfer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: Both approaches repeat the original service and any required successful continuation answers transfer. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_designated_branch_has_strictly_fewer_paid_futures_exactly_at_four_addresses
import Theorems.Thm_APFSeeker_any_finite_number_of_original_services_keeps_the_full_task_and_the_three_keys

set_option autoImplicit false

namespace Seeker.Next265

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

theorem again (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) (n : ℕ) :
    let q := (cornerPath m i t).append (copies n)
    ∃ z, Executes step (copies n) (finish m t) z ∧ history C hr (src m) q z keys 3 ∧
      InClass C gTwo (src m) ⟨gTwo,q⟩ ∧ InClass C gTwo z = InClass C gTwo (finish m t) ∧
      ∀ {g : Ctx} (v : Word Fr gTwo g),
        InClass C gTwo (src m) ⟨g,q.append v⟩ ↔ paid C m i t v := by
  obtain ⟨_,_,_,_,base,h,_⟩ := served C hc hr m i t
  exact stable C hc hr base.1 _ h n

/-- Each required offer may have its own ending context and its own condition
on all installed distinctions. This quantifies successful offers individually. -/
theorem demands (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i j : Bool) (required : WordFrom Fr gTwo → Prop)
    (answer : (u : WordFrom Fr gTwo) → (Dist u.1 → Bool) → Prop)
    (a : ∀ u, required u → paid C m i true u.2 ∧
      ∃ x, Executes step u.2 (finish m true) x ∧ answer u (fun d => d.val x)) :
    ∀ u, required u → paid C m j false u.2 ∧
      ∃ y, Executes step u.2 (finish m false) y ∧ answer u (fun d => d.val y) := by
  intro u p
  obtain ⟨ok,x,run,met⟩ := a u p
  obtain ⟨y,other⟩ := forward m u.2 ⟨x,run⟩
  have e : (fun d : Dist u.1 => d.val x) = (fun d : Dist u.1 => d.val y) :=
    funext (sameAnswer m u.2 run other).2
  exact ⟨inclusion C hc hr m i j _ ok,y,other,e ▸ met⟩

end Seeker.Next265
