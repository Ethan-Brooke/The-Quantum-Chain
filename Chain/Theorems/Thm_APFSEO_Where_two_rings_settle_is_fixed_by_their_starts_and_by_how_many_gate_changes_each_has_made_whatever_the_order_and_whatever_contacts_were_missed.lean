/-
name: APFSEO_Where_two_rings_settle_is_fixed_by_their_starts_and_by_how_many_gate_changes_each_has_made_whatever_the_order_and_whatever_contacts_were_missed
title: Where two rings settle is fixed by their starts and by how many gate changes each has made, whatever the order and whatever contacts were missed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 length_eq, contact_meter, credit, counts, clock_reading, same_counts: both counts are fours.
note: An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheChangesMadeOnEachOfTheTwoRings
import Theorems.Thm_APFSEO_Four_gate_changes_make_one_knock_however_crossings_overlap_so_the_number_of_changes_made_on_a_ring_that_has_settled_is_four_times_its_knocks
import Definitions.Def_APFSEO_TheGatesThatStillDifferFromTheEndAndTheCountOfChanges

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

theorem length_eq (l : List Click) : countA l + countB l = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [countA,countB,List.length_cons]
    split <;> omega

theorem contact_meter {u t : Rings} {i j : ℕ} (h : bothMeters u t i j) (pause : Bool) :
    bothMeters u (if pause then t else checkedRoute t) i j := by
  cases pause
  · exact ⟨meter_relay h.1 t.2,meter_relay h.2 t.1⟩
  · exact h

theorem credit {u t : Rings} {i j : ℕ} {l : List Click}
    (h : bothMeters u t i j) (q : valid t l = true) :
    bothMeters u (run t l) (i + countA l) (j + countB l) := by
  induction l generalizing i j t with
  | nil => exact h
  | cons c l ih =>
    obtain ⟨e,r⟩ := (Bool.and_eq_true _ _).mp q
    have a : bothMeters u (localStep t c) (i + if c.1 = 0 then 1 else 0)
        (j + if c.1 = 0 then 0 else 1) := by
      by_cases d : c.1 = 0
      · rw [localStep,if_pos d,if_pos d,if_pos d]
        exact ⟨meter_gate h.1 _ (by simpa [moves,d] using e),h.2⟩
      · rw [localStep,if_neg d,if_neg d,if_neg d]
        exact ⟨h.1,meter_gate h.2 _ (by simpa [moves,d] using e)⟩
    rw [countA,countB,← Nat.add_assoc,← Nat.add_assoc j]
    exact ih (contact_meter a c.2.2) r

theorem counts {a b : St} {l : List Click} (ha : held a) (hb : held b)
    (e : valid (fire (a,b)) l = true) :
    bothMeters (a,b) (run (fire (a,b)) l) (countA l) (countB l) := by
  have h : bothMeters (a,b) (fire (a,b)) 0 0 := ⟨meter_launch ha,meter_launch hb⟩
  simpa only [Nat.zero_add] using credit h e

/-- No restriction on omitted samples. The settled phases depend only on
    the initial phases and the two counts of actual changes. -/
theorem clock_reading {a b y z : St} {l : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (r : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z) :
    countA l % 4 = 0 ∧ countB l % 4 = 0 ∧
    y = knock^[countA l / 4] a ∧ z = knock^[countB l / 4] b := by
  have h := counts ha hb v
  rw [r] at h
  obtain ⟨m,e⟩ := meter_end h.1 hy
  obtain ⟨n,f⟩ := meter_end h.2 hz
  exact ⟨m,n,e,f⟩

theorem same_counts {a b y z y' z' : St} {l r : List Click} (ha : held a) (hb : held b)
    (v : valid (fire (a,b)) l = true) (e : run (fire (a,b)) l = (y,z))
    (hy : held y) (hz : held z)
    (v' : valid (fire (a,b)) r = true) (e' : run (fire (a,b)) r = (y',z'))
    (hy' : held y') (hz' : held z') (i : countA l = countA r) (j : countB l = countB r) :
    y = y' ∧ z = z' := by
  obtain ⟨_,_,p,q⟩ := clock_reading ha hb v e hy hz
  obtain ⟨_,_,p',q'⟩ := clock_reading ha hb v' e' hy' hz'
  rw [i] at p
  rw [j] at q
  exact ⟨p.trans p'.symm,q.trans q'.symm⟩

end SerialContact
