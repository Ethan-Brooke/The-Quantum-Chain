/-
name: APFSeeker_Both_rings_can_go_one_round_in_one_free_wire_and_the_same_is_had_by_the_one_and_then_the_other_if_nothing_looks_between
title: Both rings can go one round in one free wire, and the same is had by the one and then the other if nothing looks between
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. both_read, together, settled_together: at once, and paid if both end settled.
 2. serial_same: one after the other.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_OneRoundOfBothRingsAtOnce
import Theorems.Thm_APFSeeker_One_free_wire_exchanges_the_two_rings_whole_and_where_they_agree_no_yes_or_no_that_goes_by_the_later_words_alone_can_pick_one_of_them
import Definitions.Def_APFSeeker_TheWireThatExchangesTheTwoRings

set_option autoImplicit false

namespace Balance365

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem both_read (p : Active C hr x w s) (i : Fin 2) :
    bank (put s bothBanks).2 i = update (bank s.2 i) := by
  change bank (runWire G.dims (gate bothBanks) s.2) i = _
  rw [guarded_reads _ _ p.2]
  have eq : bank (runWire G.dims bothBanks s.2) i =
      bank (runWire G.dims (refreshAt i) s.2) i := by
    fin_cases i <;> apply Prod.ext <;> first | rfl | (funext k; fin_cases k <;> rfl)
  rw [eq,refresh_reads,if_pos rfl]
  rfl

theorem together (p : Active C hr x w s) :
    Active C hr x (pass w bothBanks) (put s bothBanks) ∧
    charge (wireAt (gate bothBanks)) = ∅ ∧
    (put s bothBanks).1 = s.1 ∧
    (put s bothBanks).2.1 = s.2.1 ∧
    pair (put s bothBanks) = (update (bank s.2 0), update (bank s.2 1)) := by
  exact ⟨one_active p _,empty_alone _,rfl,listed_fixed _ _,Prod.ext (both_read p 0) (both_read p 1)⟩

theorem settled_together (p : Active C hr x w s)
    (h : ∀ i, held (update (bank s.2 i))) :
    paid C hr x (pass w bothBanks) (put s bothBanks) := by
  refine (paid_iff (together p).1).mpr ⟨?_,?_⟩
  · rw [both_read p]
    exact h 0
  · rw [both_read p]
    exact h 1

/-- Serial and joint refresh coincide in paid futures if no other
    interaction samples the gap between the two local updates. -/
theorem serial_same (p : Active C hr x w s) (i j : Fin 2) (ne : i ≠ j) :
    let u := pass (pass w (refreshAt i)) (refreshAt j)
    let y := put (put s (refreshAt i)) (refreshAt j)
    Active C hr x u y ∧ Future C x u x (pass w bothBanks) := by
  have a := one_active p (refreshAt i)
  have b := one_active a (refreshAt j)
  refine ⟨b,(profile_iff b (together p).1 rfl).mpr ?_⟩
  have r (k : Fin 2) :
      bank (put (put s (refreshAt i)) (refreshAt j)).2 k =
      bank (put s bothBanks).2 k := by
    rw [both_read p]
    change bank (runAt (gate (wire j false)) (runAt (gate (wire i false)) s)).2 k = _
    have on : ReentryStudy.lit (runAt (gate (wire i false)) s).2 = true := a.2
    rw [bank_step _ on,bank_step _ p.2]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact (ne rfl).elim
  exact Prod.ext (r 0) (r 1)

end Balance365
