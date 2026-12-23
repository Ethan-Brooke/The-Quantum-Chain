/-
name: APFSeeker_For_every_table_that_sends_the_eighteen_cells_to_new_ones_there_is_one_free_wire_on_the_live_service_that_does_it_with_the_listed_cells_and_the_grid_as_they_were
title: For every table that sends the eighteen cells to new ones there is one free wire on the live service that does it, with the listed cells and the grid as they were
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. unpack_pair, unpack_pack, tree_reads, reads: cells as a table, and a table as an expression.
 2. writes, universal: the wire.
note: So whatever rule the rings might follow, the service allows a wire for it. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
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

open WireCheck (see)

theorem unpack_pair (s : Room) : unpack (bits s.2) = pair s := by
  rfl

theorem unpack_pack (u : St × St) : unpack (pack u) = u := by
  apply Prod.ext <;> apply Prod.ext <;> first | rfl | (funext i; fin_cases i <;> rfl)

theorem tree_reads (m : Mem) (P : Data → Bool) (l : List (Fin 18)) (v : Data)
    (h : ∀ j, j ∉ l → v j = bits m j) : see m (tree P l v) = P (bits m) := by
  induction l generalizing v with
  | nil =>
    have e : v = bits m := funext fun j => h j (by simp)
    rw [e,tree]
    cases P (bits m) <;> rfl
  | cons j l ih =>
    rw [tree,WireCheck.mux]
    have e : see m (.var (2+j.val)) = bits m j := by fin_cases j <;> rfl
    rw [e]
    apply ih
    intro i hi
    by_cases d : i = j
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne d]
      exact h i (by simp [d,hi])

theorem reads (m : Mem) (P : Data → Bool) : see m (formula P) = P (bits m) :=
  tree_reads m P _ _ (by intro j hj; simp at hj)

theorem writes (F : Policy) (p : Active C hr x w s) :
    bits (put s (control F)).2 = pack (F (pair s)) := by
  funext j
  change value ((runWire G.dims (gate (control F)) s.2).2 j) = _
  have h := gate_values (control F) s.2 j
  rw [p.2,if_pos rfl] at h
  refine h.trans ?_
  exact (reads s.2 (fun v => pack (F (unpack v)) j)).trans
    (congrArg (fun u => pack (F u) j) (unpack_pair s))

theorem universal (F : Policy) (p : Active C hr x w s) :
    Active C hr x (pass w (control F)) (put s (control F)) ∧
    charge (wireAt (gate (control F))) = ∅ ∧
    (put s (control F)).1 = s.1 ∧ (put s (control F)).2.1 = s.2.1 ∧
    pair (put s (control F)) = F (pair s) := by
  refine ⟨one_active p _,empty_alone _,rfl,listed_fixed _ _,?_⟩
  rw [← unpack_pair, writes F p,unpack_pack]

end Balance365
