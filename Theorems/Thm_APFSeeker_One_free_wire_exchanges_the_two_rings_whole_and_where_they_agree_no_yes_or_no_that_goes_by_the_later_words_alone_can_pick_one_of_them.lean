/-
name: APFSeeker_One_free_wire_exchanges_the_two_rings_whole_and_where_they_agree_no_yes_or_no_that_goes_by_the_later_words_alone_can_pick_one_of_them
title: One free wire exchanges the two rings whole, and where they agree no yes or no that goes by the later words alone can pick one of them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exchanged, sees_swap, undo: the exchange, which shows exactly when the rings differ.
 2. no_serial, both_or_neither: a rule that goes with the exchange picks both or neither.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheWireThatExchangesTheTwoRings
import Theorems.Thm_APFSeeker_Two_cuts_of_the_live_service_on_one_grid_allow_the_same_later_words_exactly_when_all_eighteen_cells_of_the_two_rings_agree_settled_or_not
import Definitions.Def_APFSeeker_AllTheLaterWordsOfTwoHistoriesAndThePairOfRingsAtACut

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

theorem exchanged (p : Active C hr x w s) :
    Active C hr x (pass w switchBanks) (put s switchBanks) ∧
    charge (wireAt (gate switchBanks)) = ∅ ∧
    (put s switchBanks).1 = s.1 ∧
    (put s switchBanks).2.1 = s.2.1 ∧
    pair (put s switchBanks) = (pair s).swap := by
  refine ⟨one_active p _,empty_alone _,rfl,listed_fixed _ _,?_⟩
  change (bank (runWire G.dims (gate switchBanks) s.2) 0,
    bank (runWire G.dims (gate switchBanks) s.2) 1) = _
  rw [guarded_reads _ _ p.2,guarded_reads _ _ p.2]
  apply Prod.ext <;> apply Prod.ext <;> first | rfl | (funext k; fin_cases k <;> rfl)

theorem sees_swap (p : Active C hr x w s) :
    Future C x w x (pass w switchBanks) ↔ bank s.2 0 = bank s.2 1 := by
  obtain ⟨q,_,g,_,h⟩ := exchanged p
  rw [profile_iff p q g.symm,h]
  constructor
  · intro e
    have a := congrArg Prod.fst e
    exact a
  · intro a
    exact Prod.ext a a.symm

theorem undo (p : Active C hr x w s) :
    Future C x w x (pass (pass w switchBanks) switchBanks) := by
  obtain ⟨q,_,g,_,h⟩ := exchanged p
  obtain ⟨r,_,j,_,m⟩ := exchanged q
  apply (profile_iff p r (j.trans g).symm).mpr
  rw [m,h,Prod.swap_swap]

/-- At a tied cut no Boolean observation of the paid future can reverse
    under actual exchange. It may consistently keep a fixed bank label. -/
theorem no_serial (p : Active C hr x w s) (h : bank s.2 0 = bank s.2 1)
    (choose : Local → Bool)
    (depends : ∀ v, Future C x w x v → choose w = choose v) :
    choose (pass w switchBanks) ≠ !(choose w) := by
  rw [← depends _ ((sees_swap p).mpr h)]
  cases choose w <;> decide

theorem both_or_neither (p : Active C hr x w s) (h : bank s.2 0 = bank s.2 1)
    (choose : Local → Bool × Bool)
    (depends : ∀ v, Future C x w x v → choose w = choose v)
    (exchange : choose (pass w switchBanks) = (choose w).swap) :
    choose w = (false,false) ∨ choose w = (true,true) := by
  have r := (depends _ ((sees_swap p).mpr h)).trans exchange
  exact (show ∀ u : Bool × Bool, u = u.swap → u = (false,false) ∨ u = (true,true) from by decide) _ r

end Balance365
