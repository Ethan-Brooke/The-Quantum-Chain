/-
name: APFSeeker_The_nine_deliveries_of_035_keep_the_registered_trial_and_its_whole_task_and_if_a_seat_may_be_empty_no_function_of_the_room_and_its_records_gives_the_product_of_the_two
title: The nine deliveries of 035 keep the registered trial and its whole task, and if a seat may be empty no function of the room and its records gives the product of the two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. registered, extend, delivered, later: the original trial, the task and the bill.
 2. lost: opposite signs and two empty seats end alike.
note: P11 stays counted. P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_A_finished_total_keeps_a_question_of_its_own_old_port_open_through_every_paid_word_so_no_later_word_makes_it_like_another_and_one_bill_for_all_five_needs_nine_records

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open UnitSeats096 (Seat index)

open UnitInlet096 (selected readPort)

open UnitReturn096 (fees twice)

open UnitTests096 (ask)

open Seeker.Derivation (sameWord flatCut flatWrite)

open Seeker.Pair083 (named83)

open Seeker.Return (satisfies)

/-- Original admission and the full family at the registered launch. -/
theorem registered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ⟨gTwo, alignTwo C hr site⟩ ∈ actualJointTwo C hr site ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨_,Seeker.Coupling.trial⟩ ∧
    Executes step Seeker.Coupling.trial source kept ∧
    InClass C gTwo source sameWord.val ∧
    (flatCut false named83).1.1 (TurnWriter.pairKey site) = false ∧
    (flatWrite named83).1.1 (TurnWriter.pairKey site) = true ∧
    WriterBoundary.ServesAt C hr (flatCut false named83) (flatWrite named83) ∧
    satisfies C hr kept ∧
    resource gTwo sameWord.val = keys ∧ calibration gTwo (resource gTwo sameWord.val) = 3 ∧
    ∀ S : Finset (SignRequirement.Task C hr),
      sameWord ∈ Retarget.joints C hr gTwo S ↔ S ⊆ (alignTwo C hr site).carried := by
  obtain ⟨go,paid,off,on,serves,met,_⟩ := Seeker.Derivation.originalRun C hc hr false named83
  exact ⟨(Seeker.Domain089.namedFirst89 C hc hr false).1,
    (Seeker.Derivation.exactTask C hr).1,rfl,go,paid,off,on,serves,met,
    (Seeker.Derivation.exactTask C hr).2⟩

theorem extend {C : NNReal} {hr : Respects C} {s t : Room} (w : W)
    (go : Executes step w s t) (h : satisfies C hr s) (marks : t.2 = s.2) :
    satisfies C hr t := by
  intro d hd
  have old := h d hd
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hf with eq | inside
  · subst f
    exact UnitHistory096.carries _ _ _ go (TiedGrid.pairRec (0,0) site false) old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    have e : t = (t.1,s.2) := Prod.ext rfl marks
    rw [e]
    exact old

theorem delivered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a b : Seat) :
    Executes step (selected a b) source (twice (index a b)) ∧
    (InClass C gTwo source ⟨_,selected a b⟩ ↔ 5 ≤ cap C gTwo) ∧
    charge (selected a b) = fees (index a b) ∧ (fees (index a b)).card = 5 ∧
    satisfies C hr (twice (index a b)) := by
  have met : satisfies C hr kept := (Seeker.Derivation.originalRun C hc hr false named83).2.2.2.2.2.1
  have m (k : Fin 5) : (twice k).2 = kept.2 := by fin_cases k <;> rfl
  have route := UnitReturn096.run (index a b)
  refine ⟨(UnitInlet096.exits _ _ _ _).mpr ⟨rfl,rfl⟩,?_,UnitInlet096.price _ _ _,
    (UnitReturn096.prices _).2,extend (Word.append _ _)
      ((executes_append step _ _ _ _).mpr ⟨_,route.1,route.2⟩) met (m _)⟩
  rw [UnitInlet096.selected,UnitInlet096.billed,and_iff_right rfl]

/-- Continuations start at the actual endpoint and inherit the entire original prefix. -/
theorem later (C : NNReal) {w : W} {s : Room} (go : Executes step w source s)
    {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨_,w.append u⟩ ↔
      (∃ y, Executes step u s y) ∧ ((charge w ∪ charge u).card:NNReal) ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card:NNReal) ≤ _) ↔ _
  rw [charge_append]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨y,run⟩
    obtain ⟨z,cut,tail⟩ := (executes_append step _ _ _ _).mp run
    have e := (Pair083.reached83 _ cut).symm.trans (Pair083.reached83 _ go)
    exact ⟨_,e ▸ tail⟩
  · rintro ⟨y,tail⟩
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,tail⟩⟩

/-- An absent bank has a different status from an ordinary negative sign. -/
theorem lost :
    (∀ (C : NNReal) {g : Ctx} (u : Word Fr gTwo g),
      InClass C gTwo source ⟨_,(selected 0 2).append u⟩ ↔
      InClass C gTwo source ⟨_,(selected 1 1).append u⟩) ∧
    ¬ ∃ f : Room → Finset (Rec gTwo) → ℤ, ∀ a b : Seat,
      f (twice (index a b)) (charge (selected a b)) = UnitSeats096.val a * UnitSeats096.val b := by
  refine ⟨fun C _ u => UnitHistory096.sameAtEveryCapacity 0 2 1 1 rfl C u,?_⟩
  rintro ⟨f,h⟩
  have a := h 0 2
  have b := h 1 1
  rw [UnitInlet096.selected,UnitInlet096.price] at a b
  rw [show index 0 2 = index 1 1 by decide] at a
  have absurd : UnitSeats096.val 0 * UnitSeats096.val 2 =
      UnitSeats096.val 1 * UnitSeats096.val 1 := a.symm.trans b
  revert absurd
  decide

end Seeker.Link371
