/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-09; not gated, not reviewed)
name: APFOccupant_the_ends_at_one_tally_and_at_K3_in_the_installed_sentences_own_scope_families_that_keep_no_record_of_their_members
title: The ends at one tally and at K3, in the installed sentence's own scope: families that keep no record of their
 members
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-09 17:28 Pacific: "Yes" (record 149: way C of the TEE-UP of
 17:17, which closes, meanwhile, the gap of BASIS 40 section 4: hrec typed the installed sentence without its
 condition). FOUNDATION_INPUTS 2026-12-09.1, the sentence said of records: "A record of a family that keeps no record
 of its members reads the family's ways ... only through their oriented multiplicity". Imported: the ends at one tally
 and at K3 for contexts of any number of held rings (row 528, statements 13 and 5).
status: PROVED, on the named hypotheses of each statement.
statement: in words. Let keepsNoMemberRecord pick out the families that keep no record of their members (the
 sentence's own condition; not defined here).
 1. (One tally, in scope.) If objects every record reads alike are one, and a record of a family in scope reads it only
    through its oriented multiplicity, then two families in scope with one tally are one object.
 2. (K3 at a place, in scope.) The same, for two families in scope with one number.
 3. (Nothing is lost.) With every family in scope, 1 and 2 are row 528's statements 13 and 5.
note: What it changes. The installed sentence is now typed with its condition: hrec is asked only of families that keep
 no record of their members, and the ends speak only of such families. In physics, a superposition reads only its net
 amplitude while nothing records its parts. The count does not change: the condition is the ends' antecedent, not an
 input. What it does not do. Say which of the original occupant's families keep no record of their members: that is
 D-OM's test (record 149). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two

set_option autoImplicit false

namespace APFOccupant.AnyRings

open APFOriented

variable {n : ℕ}

/-- **1. The end at one tally, in the sentence's own scope.** -/
theorem families_of_one_tally_are_one_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : FamilyN n → Prop) (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
      omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (hf : keepsNoMemberRecord fam) (hf' : keepsNoMemberRecord fam')
    (h : tallyN fam = tallyN fam') : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' hf hf' (by rw [h])

/-- **2. K3's end at a place, in the sentence's own scope.** -/
theorem k3s_end_at_a_place_in_the_sentences_scope {O ι : Type*}
    (keepsNoMemberRecord : FamilyN n → Prop) (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', keepsNoMemberRecord fam → keepsNoMemberRecord fam' →
      omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) (hf : keepsNoMemberRecord fam) (hf' : keepsNoMemberRecord fam')
    (h : numN (tallyN fam) = numN (tallyN fam')) : obj fam = obj fam' :=
  hB01 _ _ fun k => hrec k fam fam' hf hf' ((one_number_exactly_when_one_oriented_multiplicity _ _).1 h)

/-- **3. Nothing is lost: with every family in scope, these are row 528's statements 13 and 5.** -/
theorem with_every_family_in_scope_these_are_the_ends_as_before {O ι : Type*}
    (obj : FamilyN n → O) (ρ : ι → O → Bool)
    (hB01 : ∀ o o', (∀ k, ρ k o = ρ k o') → o = o')
    (hrec : ∀ k fam fam', omult oppN (tallyN fam) = omult oppN (tallyN fam') → ρ k (obj fam) = ρ k (obj fam'))
    (fam fam' : FamilyN n) :
    (tallyN fam = tallyN fam' → obj fam = obj fam') ∧ (numN (tallyN fam) = numN (tallyN fam') → obj fam = obj fam') :=
  ⟨families_of_one_tally_are_one_in_the_sentences_scope (fun _ => True) obj ρ hB01
      (fun k f f' _ _ e => hrec k f f' e) fam fam' trivial trivial,
    k3s_end_at_a_place_in_the_sentences_scope (fun _ => True) obj ρ hB01
      (fun k f f' _ _ e => hrec k f f' e) fam fam' trivial trivial⟩

end APFOccupant.AnyRings
