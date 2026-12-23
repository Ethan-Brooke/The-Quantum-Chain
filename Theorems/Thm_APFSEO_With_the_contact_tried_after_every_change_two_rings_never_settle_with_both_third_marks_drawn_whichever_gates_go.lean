/-
name: APFSEO_With_the_contact_tried_after_every_change_two_rings_never_settle_with_both_third_marks_drawn_whichever_gates_go
title: With the contact tried after every change two rings never settle with both third marks drawn, whichever gates go
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. first_pair, gate_local, gate_pair, phase_valid, through, invariant: kept at every step.
 2. required_here, no_gap: where the contact may be missed and where not.
 3. obstruction: the shut out ends.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_RunsThatMissTheContactOnlyWhereNothingWaitsAndTheEndsThatAreShutOut
import Theorems.Thm_APFSEO_If_a_ring_with_its_third_mark_drawn_and_its_drive_in_agreement_never_faces_a_ring_that_is_asking_then_no_step_brings_both_rings_to_that_state_together
import Theorems.Thm_APFSEO_Two_rings_that_change_one_gate_at_a_time_with_the_guarded_contact_tried_after_each_change_as_runs_that_can_be_joined
import Definitions.Def_APFSEO_ARingThatIsHighAndTwoRingsThatAreClearOfEachOther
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

theorem first_pair {a b : St} (ha : held a) (hb : held b) :
    localPair (fire (a,b)) ∧ clearPair (fire (a,b)) ∧ exclusive (fire (a,b)) := by
  have d (z : St) (h : held z) : ¬ high (trigger z) := by
    intro e
    have p := e.1
    rw [ContactStudy.change_flag,at_rest _ h] at p
    contradiction
  exact ⟨⟨⟨_,_,ContactStudy.launch a ha 0 (by decide)⟩,
      ⟨_,_,ContactStudy.launch b hb 0 (by decide)⟩⟩,
    ⟨fun e => False.elim (d _ ha e),fun e => False.elim (d _ hb e)⟩,fun p => d _ ha p.1⟩

theorem gate_local {a : St} {i : Fin 8} (h : reached a)
    (t : TurnsSome a.1 a.2 (changeOne a i).2) : reached (changeOne a i) := by
  obtain ⟨u,n,m⟩ := h
  exact ⟨u,n,Motion.gate m t⟩

theorem gate_pair {u : Rings} {c : Click} (h : localPair u) (e : moves u c = true) :
    localPair (localStep u c) ∧ (clearPair u → exclusive u → exclusive (localStep u c)) := by
  rcases step_local e with ⟨k,t⟩|⟨k,t⟩
  · rw [localStep,if_pos k]
    exact ⟨⟨gate_local h.1 t,h.2⟩,fun d r => one_side h.1 d.2 r t⟩
  · rw [localStep,if_neg k]
    refine ⟨⟨h.1,gate_local h.2 t⟩,?_⟩
    intro d r w
    exact one_side h.2 d.1 (fun j => r ⟨j.2,j.1⟩) t ⟨w.2,w.1⟩

theorem phase_valid {u : Rings} {c : Click} (h : localPair u) (e : moves u c = true) :
    localPair (advance u c) := by
  have a := (gate_pair h e).1
  unfold advance
  split
  · exact a
  · exact (after_contact a.1 a.2).1

theorem through {u : Rings} {l : List Click} (h : localPair u) (e : valid u l = true) :
    localPair (run u l) := by
  induction l generalizing u with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
    exact ih (phase_valid h a) b

/-- A successful phase-preserving transfer is mandatory at a boundary
    where a high output is waiting on a pending opposite request if the
    next cut is required to be clear. The claim concerns these two choices. -/
theorem required_here {u : Rings} (h : localPair u) (r : ¬ clearPair u) (skip : Bool) :
    clearPair (if skip then u else checkedRoute u) ↔ skip = false := by
  cases skip
  · exact iff_of_true (after_contact h.1 h.2).2.1 rfl
  · exact iff_of_false r (by decide)

theorem invariant {u : Rings} {l : List Click} (h : localPair u) (d : clearPair u)
    (f : exclusive u) (e : valid u l = true) (g : covered u l) :
    exclusive (run u l) := by
  induction l generalizing u with
  | nil => exact f
  | cons c l ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
    obtain ⟨k,t⟩ := gate_pair h a
    have v := t d f
    have r : clearPair (advance u c) ∧ exclusive (advance u c) := by
      unfold advance
      split
      · rename_i s
        exact ⟨g.1 s,v⟩
      · have m := after_contact k.1 k.2
        exact ⟨m.2.1,m.2.2 v⟩
    exact ih (phase_valid h a) r.1 r.2 b g.2

theorem no_gap (u : Rings) (l : List Click) (q : misses l = 0) : covered u l := by
  induction l generalizing u with
  | nil => trivial
  | cons c l ih =>
    cases e : c.2.2 with
    | true => simp [misses,e] at q
    | false => exact ⟨fun a => by simp [e] at a,ih _ (by simpa [misses,e] using q)⟩

theorem obstruction {a b y z : St} (ha : held a) (hb : held b) (hy : held y) (hz : held z)
    (r : path (fire (a,b)) (y,z) 0) : ¬ forbidden y z := by
  obtain ⟨l,v,m,e⟩ := r
  obtain ⟨h,c,f⟩ := first_pair ha hb
  have t := invariant h c f v (no_gap _ _ m)
  rw [e] at t
  exact fun k => t ⟨⟨at_rest _ hy,k.1⟩,⟨at_rest _ hz,k.2⟩⟩

end SerialContact
