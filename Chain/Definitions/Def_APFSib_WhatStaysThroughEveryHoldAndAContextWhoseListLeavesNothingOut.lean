/-
name: APFSib_WhatStaysThroughEveryHoldAndAContextWhoseListLeavesNothingOut
title: What stays through every hold and a context whose list leaves nothing out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Stays, KeepsNoRecordAnywhere, NothingLeftOut, NoPartyCanTell, alone, withAFlag. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Definitions.Def_APFSib_TheFormDrawnInMarksAsAContext
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Theorems.Thm_APFSib_The_drawn_form_with_two_movers_is_one_piece_and_reached_at_every_size_and_with_no_mover_it_is_not_one_piece_from_two_rings_up

set_option autoImplicit false

namespace APFSib.NoRecord

open APFSib.EveryContext APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread Matrix

variable {n : ℕ} (F : Context n)

/-- a mark somewhere in what is present, that no hold undoes once it is there -/
def Stays (q : F.X → Prop) : Prop := ∀ v, IsHold F (F.run v) → ∀ x, q x → q (F.run v x)

/-- **The clause.** Whatever party is asked, a mark that is there after the run and stays was there before it. -/
def KeepsNoRecordAnywhere (u : List F.Step) : Prop := ∀ q, Stays F q → ∀ x, q (F.run u x) → q x

/-- **The list leaves nothing out:** a run of holds that brings back what is listed brings back everything that is present. So every difference the holds can make is in the list. -/
def NothingLeftOut : Prop := ∀ u, IsHold F (F.run u) → ∀ x, F.reads (F.run u x) = F.reads x → F.run u x = x

/-- **No party can tell** which run of holds was taken, past what the list tells -/
def NoPartyCanTell : Prop := ∀ q : F.X → Prop, ∀ u v, IsHold F (F.run u) → IsHold F (F.run v) → ∀ x,
  F.reads (F.run u x) = F.reads (F.run v x) → (q (F.run u x) ↔ q (F.run v x))

/-- what one side reads alone of ways merged, each way with what the party beside then reads -/
noncomputable def alone {ι : Type*} [Fintype ι] {m : ℕ} (x : ι → Fin n → ℂ) (p : ι → Fin m → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => ∑ r, (∑ i, x i a * p i r) * star (∑ i, x i b * p i r)

/-- a context with something beside it that its one step sets, or turns, while the readings stand -/
def withAFlag (n : ℕ) (f : Bool → Bool) : Context n where
  X := Outs n × Bool
  reads x := x.1
  every o := ⟨(o, false), rfl⟩
  Step := Unit
  does _ x := (x.1, f x.2)

end APFSib.NoRecord
