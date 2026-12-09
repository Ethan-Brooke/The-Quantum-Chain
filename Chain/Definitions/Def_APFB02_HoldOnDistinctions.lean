/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_HoldOnDistinctions
title: What a map of a region's states does to its distinctions: what they read after it, "nothing is drawn", and B02's second sentence said of the states it leads to
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-14 11:33 HST, "They are correct", on NothingDrawn and StillHeldAfter as readings of a
 hold (RULING_hold_readings_2026-11-14). From that time both are ADOPTED READINGS. They remain hypotheses of
 the Lean theorems that use them, and FOUNDATION_INPUTS is unchanged. Where this header says they are put to
 the author, that was their standing before the ruling.
source: Paper 1 Supplement v9.28:2168-2172 (a filter is an induced quotient map of contexts; it "may not invent
 distinctions"), 2175-2180 (coarse-graining: every distinction of the image context pulls back to a distinction
 of the source context, (F*d')([x]) = d'(F[x])). FOUNDATION_INPUTS.json revision 2026-11-14.1, declared input
 B02, current_wording, second sentence, and the scope recorded in its amendment block (each distinction counted
 once; a reading made from distinctions is not claimed to be a member of the domain). The author, 2026-11-13
 15:43 HST ("Under a hold, distinctions aren't drawn or erased, just rearranged."), 2026-11-13 23:32 HST
 ("reading is an action, a distinction is a thing"), 2026-11-14 02:51 HST ("There are no new distinctions").
standing: three predicates. They state no input and are not adopted readings. NothingDrawn is this seat's typed
 reading of "aren't drawn" and of the Supplement's pull-back clause on the domain as B02 now scopes it: the
 pull-back of a distinction is a member of the domain, read on one side or the other. A reading made from
 several members does not count. StillHeldAfter is B02's second sentence said of the region after the map, with
 the states of that region taken to be the states the map leads to (the Supplement's quotient map is onto).
 Whether a hold is such a map, and whether the region after a hold is a context of B02 with the same
 distinctions, are put to the author; nothing here settles either.
fidelity exposure: the Supplement's coarse-graining clause asks only that the pull-back be a distinction of the
 source context. Reading "a distinction of the source context" as "a member of the listed domain, either way
 round" is the step that excludes a reading made from several distinctions, and it rests on the amendment's
 scope, not on the Supplement's words.
-/
import Definitions.Def_APFB02_EachTakesBothSides

set_option autoImplicit false
namespace APFB02

/-- What each distinction reads once the map `h` has acted. -/
def readsAfter {X D : Type*} (reads : D → X → Bool) (h : X → X) : D → X → Bool :=
  fun d x => reads d (h x)

/-- Nothing is drawn by `h`: each distinction, read after `h`, is one of the region's distinctions read
before `h`, on one side or the other. -/
def NothingDrawn {X D : Type*} (reads : D → X → Bool) (h : X → X) : Prop :=
  ∀ d : D, ∃ (e : D) (b : Bool), ∀ x : X, reads d (h x) = xor b (reads e x)

/-- B02's second sentence said of the states `h` leads to: every combination of sides of every finite
family of the distinctions is held after `h` by some state. -/
def StillHeldAfter {X D : Type*} (reads : D → X → Bool) (h : X → X) : Prop :=
  EveryCombinationHeld (readsAfter reads h)

end APFB02
