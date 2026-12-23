/-
name: APFBuilder_ATurnOfASideAsAHoldOfTheContextAndARunOfTurnsOfEitherSide
title: A turn of a side as a hold of the context and a run of turns of either side
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, a ring that both sides turn on the rebuilt occupant (Closet builder/653), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: side, stands, steps, after, seenAt. And how a ring is read against ring 0.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round
import Theorems.Thm_APFBuilder_the_rebuilt_occupant_meets_B06s_nine_sentences_holds_every_distinction_of_its_context_and_has_K1s_typed_form_on_its_own_records_at_a_whole_bill_of_two_n_k_epsilon

set_option autoImplicit false

namespace APFBuilder.ARingBothTurn653

open APFPaper1.Continuation APFBuilder.OccupantRebuilt APFSib.HeldRingWorld APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings

open APFBuilder.TheCommonKnock651 APFSib.PutTogether APFSib.TheCalculussRing APFAuditor.Paths300

/-- a turn of a side, as a hold of the context: each ring of the side is knocked once, and no ring changes its place -/
def side {n : ℕ} (K : Fin n → Bool) : Hold n := ⟨1, K, K⟩

/-- how the rings stand, by their two outputs -/
def stands {n : ℕ} (o : Outs n) : Rings (Fin n) := fun r => (o (r, false), o (r, true))

variable (m : Made) (eps : NNReal) (C : ℕ → NNReal) {g : ℕ}

/-- the word of a run of turns of either side, the newest first in the list and last in the word -/
def steps (mine yours : Fin (g + 1) → Bool) : Hist → Word Fr g g
  | [] => Word.nil g
  | true :: h => (steps mine yours h).append (Word.single (Fr.hold (side mine)))
  | false :: h => (steps mine yours h).append (Word.single (Fr.hold (side yours)))

/-- what the rings are after it -/
def after (mine yours : Fin (g + 1) → Bool) (x : m.X g) : Hist → m.X g
  | [] => x
  | true :: h => m.act g (side mine) (after mine yours x h)
  | false :: h => m.act g (side yours) (after mine yours x h)

/-- how ring `i + 1` is read against ring 0 -/
def seenAt (o : Outs (g + 1)) (i : Fin g) : Bool × Bool := (readAgainst o (i, false), readAgainst o (i, true))

variable (hC : ∀ g, eps * (2 * g : ℕ) ≤ C g)

end APFBuilder.ARingBothTurn653
