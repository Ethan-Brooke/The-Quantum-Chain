/-
name: APFSEO_Every_such_run_is_done_on_the_paid_service_by_free_wires_one_for_each_gate_change_and_one_for_the_contact_with_the_task_kept_at_each_cut
title: Every such run is done on the paid service by free wires, one for each gate change and one for the contact, with the task kept at each cut
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. left_read, wire_step, next_cut: one step.
 2. execute_all, throughout, settled: the whole run, paid when both rings are settled.
note: The guard on the contact and when it is tried are supplied. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARunOfSingleGateChangesAsARunOfWires
import Theorems.Thm_APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined
import Definitions.Def_APFSEO_OneGateChangeAtATimeOnTwoRingsWithTheContactAfterIt

set_option autoImplicit false

namespace SerialContact

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open ContactStudy (rings guardedContact guardedPut guarded_action live_guarded pre before_contact)
-- First-bank counterpart of CausalOrder.mask and masked.

theorem left_read (p : Active C hr x w s) (q : Fin 8 → Bool) :
    let t := runAt (gate (leftMask q)) s
    let z := bank s.2 0
    bank t.2 1 = bank s.2 1 ∧
    bank t.2 0 = (z.1,fun i => if q i then eightStep z.1 z.2 i else z.2 i) := by
  change bank (runWire WireCheck.G.dims (gate (leftMask q)) s.2) 1 = _ ∧
    bank (runWire WireCheck.G.dims (gate (leftMask q)) s.2) 0 = _
  rw [guarded_reads _ _ p.2,guarded_reads _ _ p.2]
  constructor
  · apply Prod.ext
    · rfl
    · funext k
      fin_cases k <;> rfl
  · apply Prod.ext
    · rfl
    · funext k
      have eq : (bank (runWire WireCheck.G.dims (leftMask q) s.2) 0).2 k =
          (bank (runWire WireCheck.G.dims (leftPart (q k)) s.2) 0).2 k := by
        fin_cases k <;> rfl
      rw [eq]
      dsimp only
      cases q k
      · rw [show leftPart false = idle from rfl,idle_reads]; rfl
      · rw [show leftPart true = refreshAt 0 from rfl,refresh_reads]; rfl

theorem wire_step (p : Active C hr x w s) (c : Click) :
    rings (runAt (gate (tap c)) s) = localStep (rings s) c := by
  let q := fun i : Fin 8 => decide (i = c.2.1)
  have same (a : St) : (a.1,fun j => if q j then eightStep a.1 a.2 j else a.2 j) =
      changeOne a c.2.1 := by simp [q,changeOne]
  by_cases h : c.1 = 0
  · obtain ⟨e,f⟩ := left_read p q
    rw [localStep,if_pos h]
    have t : tap c = leftMask q := if_pos h
    rw [t]
    exact Prod.ext (f.trans (same _)) e
  · obtain ⟨e,f⟩ := masked p q
    rw [localStep,if_neg h]
    have t : tap c = mask q := if_neg h
    rw [t]
    exact Prod.ext e (f.trans (same _))

theorem next_cut (p : Active C hr x w s) (c : Click) :
    let t := tick (w,s) c
    Active C hr x t.1 t.2 ∧ rings t.2 = advance (rings s) c := by
  have h := one_active p (tap c)
  have q := wire_step p c
  cases d : c.2.2
  · simp only [tick,advance,d,Bool.false_eq_true,if_false]
    exact ⟨live_guarded h,(guarded_action _).trans (congrArg checkedRoute q)⟩
  · simp only [tick,advance,d,if_true]
    exact ⟨h,q⟩

theorem execute_all (p : Active C hr x w s) (l : List Click) :
    let t := l.foldl tick (w,s)
    Active C hr x t.1 t.2 ∧ rings t.2 = run (rings s) l := by
  induction l generalizing w s with
  | nil => exact ⟨p,rfl⟩
  | cons c l ih =>
    obtain ⟨a,b⟩ := next_cut p c
    obtain ⟨u,v⟩ := ih a
    rw [b] at v
    exact ⟨u,v⟩

theorem throughout (p : paid C hr x w s) (l : List Click) :
    let t := trial w s l
    Active C hr x t.1 t.2 ∧ rings t.2 = run (fire (rings s)) l := by
  have r := start_active p
  have q : rings (actW s (pre 0 0)) = fire (rings s) :=
    before_contact r 0 0 (by decide) (by decide)
  obtain ⟨a,b⟩ := execute_all (all_prefixes r (pre 0 0)).2 l
  rw [q] at b
  exact ⟨a,b⟩

theorem settled (p : paid C hr x w s) (l : List Click) {y z : St}
    (hy : held y) (hz : held z) (e : run (fire (rings s)) l = (y,z)) :
    let t := trial w s l
    paid C hr x t.1 t.2 ∧ rings t.2 = (y,z) ∧ charge t.1 = keys ∧
      (∀ ε, bill86 ε t.1 = 3*ε) ∧
      (answer C x t.1 ↔ z.2 3 = true) ∧
      ∀ ε, bill86 ε (t.1.append Blank362.screen) = 3*ε := by
  obtain ⟨a,b⟩ := throughout p l
  have g := b.trans e
  have u : bank (trial w s l).2.2 0 = y := congrArg Prod.fst g
  have v : bank (trial w s l).2.2 1 = z := congrArg Prod.snd g
  have h := (paid_iff a).mpr ⟨by rw [u]; exact hy,by rw [v]; exact hz⟩
  obtain ⟨o,_,k⟩ := Blank362.reading h
  rw [v] at o
  exact ⟨h,g,h.2.2.2.1,h.2.2.2.2.1,o,k⟩

end SerialContact
