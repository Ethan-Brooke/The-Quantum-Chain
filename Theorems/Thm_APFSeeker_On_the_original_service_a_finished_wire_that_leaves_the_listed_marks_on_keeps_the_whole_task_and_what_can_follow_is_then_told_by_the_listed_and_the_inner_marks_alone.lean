/-
name: APFSeeker_On_the_original_service_a_finished_wire_that_leaves_the_listed_marks_on_keeps_the_whole_task_and_what_can_follow_is_then_told_by_the_listed_and_the_inner_marks_alone
title: On the original service a finished wire that leaves the listed marks on keeps the whole task, and what can follow is then told by the listed and the inner marks alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 active, receipt, original, extend, profiles: for two complete histories at the same place of the grid and book.
note: P11 is not claimed derived and stays counted. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_WhatCanFollowAWordOfTheOriginalServiceAtABudget
import Theorems.Thm_APFSeeker_One_fixed_wire_of_the_original_room_takes_the_marks_of_two_members_that_are_loaded_there_to_one_at_least_and_both_at_each_place
import Definitions.Def_APFSeeker_ThePlacesOfTwoMembersInTheOriginalRoomHowTheyAreLoadedAndTheWireThatCountsThem

set_option autoImplicit false

noncomputable section

namespace Seeker.Delivery376

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open Astra

open EmissionMultiplicity (W source kept)

open Seeker.Dispatch (Room keys)

open APFMark.Inside (Wire twoModulators)

open HeldPortGate (applyWire acted resetWire initial)

open LawsOfForm

open Seeker.Trial150 (Complete)

open Seeker.Cells151 (fromPrefix sameGrid residual)

variable {B : NNReal} {hr : Respects B}

theorem active (s t : Room) (g : t.1 = s.1)
    (on : ∀ i, value (t.2.1 i) = true) (h : Seeker.Return.satisfies B hr s) :
    Seeker.Return.satisfies B hr t := by
  intro d hd
  have old := h d hd
  obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hf with eq | inside
  · subst f
    change gridSide gTwo (.inr (site,false)) t = true
    change gridSide gTwo (.inr (site,false)) s = true at old
    unfold gridSide
    rwa [g]
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change marksSide gTwo i t = true
    unfold marksSide APFMark.Inside.sideAt
    rw [on]
    rfl

theorem receipt (B : NNReal) (hc : 1 ≤ B) (hr : Respects B) (w : W) (s : Room)
    (r : Executes step w source s) (h : Seeker.Return.satisfies B hr s)
    (ch : charge w = keys) : Complete B hr false w s := by
  obtain ⟨budget,card⟩ := Seeker.Link371.firstPrice B hc hr
  refine ⟨r,⟨⟨_,r⟩,?_⟩,h,ch,?_,?_⟩
  · change ((charge w).card:NNReal) ≤ cap B gTwo
    rwa [ch]
  · intro ε
    unfold Seeker.Price086.bill86
    rw [ch]
    change ε * ((keys.card : ℕ) : NNReal) = _
    rw [card,mul_comm]
    norm_num
  · intro k u
    rw [show Seeker.Trial150.launch false = source from rfl,Seeker.Link371.later B r,ch]
    rfl

theorem original (B : NNReal) (hc : 1 ≤ B) (hr : Respects B) :
    Complete B hr false Seeker.Coupling.trial kept := by
  have h := Seeker.Link371.registered B hc hr
  exact receipt B hc hr _ _ h.2.2.2.1 h.2.2.2.2.2.2.2.2.1 (Seeker.Derivation.exactTask B hr).2.1

theorem extend (hc : 1 ≤ B) {w : W} {s : Room} (p : Complete B hr false w s) (f : Lead)
    (on : ∀ i, value ((acted f s).2.1 i) = true) :
    Complete B hr false (w.append (applyWire f)) (acted f s) := by
  apply receipt B hc hr
  · exact (executes_append _ _ _ _ _).mpr ⟨_,p.1,_,⟨trivial,rfl⟩,rfl⟩
  · exact active s _ rfl on p.2.2.1
  · rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr (Seeker.Guard374.cheap f)]

theorem profiles (hc : 1 ≤ B) {w v : W} {s t : Room}
    (p : Complete B hr false w s) (q : Complete B hr false v t) (g : s.1 = t.1) :
    profile B w = profile B v ↔
      (∀ i, value (s.2.1 i) = value (t.2.1 i)) ∧ (∀ j, value (s.2.2 j) = value (t.2.2 j)) := by
  unfold profile
  rw [fromPrefix B source s w p.1 p.2.2.2.1,fromPrefix B source t v q.1 q.2.2.2.1]
  exact sameGrid B s t g (Seeker.Link371.firstPrice B hc hr).1

end Seeker.Delivery376
