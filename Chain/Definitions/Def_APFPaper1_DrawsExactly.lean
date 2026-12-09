/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-18; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_DrawsExactly
title: A protocol draws exactly a family; every part of a family can be drawn alone
inputs_revision: 2026-11-17.4
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the dig into B06 the author asked for on 2026-11-17
 (RULING_to_draw_a_distinction_is_to_keep_its_record_2026-11-17), with his rulings of 2026-11-18 05:29 and
 05:48 HST. B06's sentence 2 ("let S be its entire nonempty carried family") and sentences 7, 8 and 10.
 Consulted before typing: FOUNDATION_INPUTS revision 2026-11-17.4, B06's thirteen sentences as installed;
 RULING_occupant_and_its_parts_2026-11-15 and Thm_APFPaper1_occupant_and_its_parts (every nonempty part
 of what the occupant holds is held exactly by some protocol: the typed form of sentence 8 on file);
 Def_APFPaper1_OccupantOf (EveryFamilyOccupied, the availability sentence, an adopted reading in its scoped
 wording, 2026-11-14 17:29 HST); Paper 1 Supplement v9.28:1850 (a structural alignment is what the substrate
 is actually holding); the author's usage, on record: "The occupant is everything".
standing: DEFINITIONS ONLY. Candidates of this seat, NOT RULED. Nothing here is an input, and nothing is
 proposed for the inputs by this file.
fidelity:
 (a) "Draws exactly" says two things of a protocol and a family: it draws every member, and every tested
     distinction it draws is a member. The second is this seat's reading of "entire carried family". The
     installed sentence says it of the alignment; whether the protocol of sentence 3 draws nothing else is
     not said there.
 (b) "Every part can be drawn alone" is an existence claim about which protocols there are, like
     instantiation. It is stronger than the form of sentence 8 on file (some protocol keeps exactly what
     the part needs): a protocol may keep exactly what a part needs and still draw a distinction outside
     the part, where that distinction rides the same records (Supplement v9.28:3612).
 (c) The empty part is included: some protocol draws no tested distinction.
not_claimed: that either holds of the physical data. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFPaper1_OneRecordEach

set_option autoImplicit false

open APFPaper5.K1

namespace APFPaper1.Source

section
variable {D P Record : Type*}
variable (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)

/-- A protocol draws exactly a family, among the tested distinctions: it draws every member, and every
tested distinction it draws is a member. -/
def DrawsExactly (tested : D → Prop) (p : P) (S : Finset D) : Prop :=
  SourceServes maintained sufficient usesToRealize p S ∧
    ∀ d : D, tested d →
      (∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) → d ∈ S

/-- Every part of a family, the empty part included, can be drawn alone: some protocol draws exactly
it. -/
def EveryPartDrawnAlone (tested : D → Prop) (S0 : Finset D) : Prop :=
  ∀ S : Finset D, S ⊆ S0 →
    ∃ q : P, DrawsExactly maintained sufficient usesToRealize tested q S

end

end APFPaper1.Source
