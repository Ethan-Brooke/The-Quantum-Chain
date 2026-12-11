/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_every_ring_at_a_place_is_held_follows_from_a_context_is_held_rings_and_a_place_is_the_family_of_contexts_at_a_point_the_fields_end_without_call_26
title: Every ring at a place is held follows from "a context is held rings" and "a place is the family of contexts at
 a point"; the field's end without call 26
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 17:04 Pacific: "proceed" (records 147 and 148: the list
 of inputs comes down only by proof). Call 26 (FOUNDATION_INPUTS 2026-12-08.1, input 5 of BASIS 41): "every ring at a
 place is held". Call 8 as restated in record 141 (input 8): "A context is held rings. ..." Record 107 (input 11): "A
 place is the family of contexts at a point." Imported: the field's end (APFOccupant.AnyRings, row 528, statement 9),
 whose hypothesis hs is call 26 said of a field of families.
status: PROVED.
statement: in words. Of a field FF giving each point its family of contexts of n rings.
 1. If whatever is a context has every ring held (call 8: a context is held rings), and every member of the family
    at each point is a context (record 107: a place is the family of contexts at a point), then every ring at every
    place is held (call 26, as the field's end takes it).
 2. (The field's end without call 26.) Under those two, knocking every ring of every context at a place multiplies
    the place's number by i, ring by ring.
note: What it changes. Call 26 is no longer needed beside call 8 and record 107, both already on the list: its
 sentence follows from theirs (1). The field's end is restated with the two in place of call 26 (2); its conclusion
 is the same. For the Auditor: whether "a context is held rings" types as h8 and "a place is the family of contexts
 at a point" as h107. Call 26 stays in FOUNDATION_INPUTS and is parked, as record 148 says. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFOccupant.AnyRings

open APFPaper5.K1.SideAndRing

variable {n : ℕ}

/-- **1. Every ring at a place is held, from "a context is held rings" and "a place is the family of contexts at a
point".** -/
theorem every_ring_at_a_place_is_held_from_call_8_and_record_107 {Pt : Type*} (IsCtx : CtxN n → Prop)
    (h8 : ∀ c, IsCtx c → ∀ k, held (c k)) (FF : Pt → FamilyN n) (h107 : ∀ p, ∀ c ∈ FF p, IsCtx c) :
    ∀ p, ∀ c ∈ FF p, ∀ k, held (c k) :=
  fun p c hc k => h8 c (h107 p c hc) k

/-- **2. The field's end without call 26.** -/
theorem the_fields_end_under_call_8_and_record_107 {Pt : Type*} (IsCtx : CtxN n → Prop)
    (h8 : ∀ c, IsCtx c → ∀ k, held (c k)) (FF : Pt → FamilyN n) (h107 : ∀ p, ∀ c ∈ FF p, IsCtx c) :
    ∀ p, numN (tallyN ((FF p).map knockCtx)) = fun k => ⟨0, 1⟩ * numN (tallyN (FF p)) k :=
  the_fields_end_on_the_places_own_number FF (every_ring_at_a_place_is_held_from_call_8_and_record_107 IsCtx h8 FF h107)

end APFOccupant.AnyRings
