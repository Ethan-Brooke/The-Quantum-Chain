/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_a_family_is_its_members_superposed_one_number_per_ring_what_its_number_fixes_agrees_on_one_tally_and_the_two_families_superposed_are_one_state_mixed_two
title: A family is its members superposed, one number per ring; what its number fixes agrees on one tally; and the two
 families, superposed, are one state, taken member by member, two
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 14:23 Pacific: "Derive answer and check against physics",
 of this seat's question: is a context of rings one occupant over several rings, or several parts? Rulings read:
 call 8 as restated in record 141 ("A context is held rings. Whatever holds or carries held ways, a context or a
 link, is read as the number of those ways, a ring's ways being what tells its held states apart"); the basement,
 2026-12-09.1 (marks drawn side by side add, and a mark beside its reverse leaves nothing, said of records).
 Imported: row 541 (the two families, one tally); row 528 (statement 2, the members' sum).
status: PROVED. A check, not an end.
statement: in words.
 1. A family is its members superposed: its number, one Gaussian number per ring, is the sum of its members'.
 2. Whatever a family's number fixes agrees on families of one tally: in particular every product of one ring's
    number, mirrored, with another's.
 3. The two families of row 541 (H3 with H3 and H2 with H2; H3 with H2 and H2 with H3): superposed, each has the
    number 2 on each ring and the mirrored product 4 of ring 0 with ring 1, so they are one state. Summed member by
    member, that product is 4 for the first and 0 for the second.
note: What it settles. Row 541's statement 4 found a product across rings (0 against 4) that the ends do not read.
 That product is summed member by member: in physics, the cross term of a mixture's density matrix. A superposition
 has one cross term, fixed by its summed number, and the two families share it (statement 3). Under call 8 as ruled
 and the basement's side-by-side sentence, a family's members add (statement 1), so the family is a superposition
 and the ends read all it has. The tensor product belongs to two or more occupants, which no end of record treats.
 WHAT IT DOES NOT SHOW. That the family is a superposition physically, beyond what any record can tell: that is what
 the basement's sentence says of records. Any normalization or probability: Born is barred. No lane. No claim that
 the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5,
 or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_against_gauge_and_quantum_form_a_loops_number_is_unchanged_by_a_change_of_frame_the_circle_holds_on_loops_and_tallies_read_ring_by_ring_miss_what_rings_share

set_option autoImplicit false

namespace APFOccupant.OneOccupant

open APFOccupant.AnyRings APFOccupant.HeldRing APFPaper5.K1.SideAndRing

/-- **1. A family is its members superposed:** its number, one Gaussian number per ring, is the sum of its members'
numbers (row 528, statement 2, restated). -/
theorem a_family_is_its_members_superposed {n : ℕ} (fam : FamilyN n) :
    numN (tallyN fam) = (fam.map fun c => numN (waysN c)).sum :=
  a_familys_number_is_its_members_sum fam

/-- **2. Whatever a family's number fixes agrees on families of one tally.** In particular every product of one ring's
number, mirrored, with another's: the quantities of one system's state on its rings. -/
theorem what_the_number_fixes_agrees_on_one_tally {n : ℕ} {β : Type*} (F : (Fin n → GaussianInt) → β)
    (fam fam' : FamilyN n) (h : tallyN fam = tallyN fam') : F (numN (tallyN fam)) = F (numN (tallyN fam')) := by
  rw [h]

/-- **3. The two families of row 541, superposed, are one state; taken member by member, they are two.** Both
families' numbers are 2 on each ring, so the mirrored product of ring 0 with ring 1 is 4 for both. Summed member by
member instead, that product is 4 for the first family and 0 for the second. -/
theorem superposed_one_state_member_by_member_two :
    numN (tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2)) = numN (tallyN ([![H3, H2], ![H2, H3]] : FamilyN 2)) ∧
      numN (tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2)) 0 = 2 ∧
      numN (tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2)) 1 = 2 ∧
      star (numN (tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2)) 0) *
        numN (tallyN ([![H3, H3], ![H2, H2]] : FamilyN 2)) 1 = 4 ∧
      star (numN (tallyN ([![H3, H2], ![H2, H3]] : FamilyN 2)) 0) *
        numN (tallyN ([![H3, H2], ![H2, H3]] : FamilyN 2)) 1 = 4 ∧
      (([![H3, H3], ![H2, H2]] : FamilyN 2).map fun c => star (numN (waysN c) 0) * numN (waysN c) 1).sum = 4 ∧
      (([![H3, H2], ![H2, H3]] : FamilyN 2).map fun c => star (numN (waysN c) 0) * numN (waysN c) 1).sum = 0 := by
  have ht := (APFOccupant.GaugeCheck.tallies_read_ring_by_ring_miss_what_the_rings_share).1
  refine ⟨by rw [ht], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end APFOccupant.OneOccupant
