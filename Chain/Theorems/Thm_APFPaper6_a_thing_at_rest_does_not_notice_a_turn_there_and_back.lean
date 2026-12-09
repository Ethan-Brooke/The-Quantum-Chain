/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_thing_at_rest_does_not_notice_a_turn_there_and_back
title: A thing with a steady turn in place, at no wave number, in a place that also holds there and back: two cycles are what they would be with no holding there, times a whole number
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 53c7fa48cbfd802a0b50028d9fbc0a25aa4efc2716adb23063570ea584ca0c42), kept in Old/ as
 Thm_APFPaper6_a_thing_at_rest_does_not_notice_a_turn_there_and_back_pre-restating_v189_2026-11-21.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed,
 not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands (pass 77). The author's "OK, let’s do that." of 2026-11-19 18:55 HST, to
 this seat's "Next I would send a thing with mass through a there-and-back patch".
consumes_inputs: none.
statement: a steady turn is stood for by whole numbers cm and sm, a there-and-back turn by cg and sg. The
 two turns taken together one way are stood for by cm cg less sm sg, and sm cg and cm sg; together the
 other way, by cm cg and sm sg, and sm cg less cm sg. Take a wave of no wave number (its cycle's number
 has only a plain part a) joined to its mirror partner. A cycle with the two turns together one way, then
 a cycle with them together the other way, gives both numbers what two cycles with the steady turn alone
 give, times cg squared and sg squared.
reading: beside something that holds there and back, a thing at rest turns exactly as it would far from
 it. Its clock is not slowed, so it is not drawn in from rest. By machine it is not (pass 80).
not_claimed: anything for a wave with a wave number: there the holding is noticed (by machine and by hand,
 pass 80). That a thing with mass is a wave with a steady turn in place: that is the lead of pass 77.
 Anything about gravity.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem at_rest_a_turn_there_and_back_is_not_noticed (cm sm cg sg a : ℤ) (ψ : Num4 × Num4) :
    joinPair (cm * cg + sm * sg) (sm * cg - cm * sg) ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
        (joinPair (cm * cg - sm * sg) (sm * cg + cm * sg) ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ) =
      (nscale (cg ^ 2 + sg ^ 2)
          (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
            (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ)).1,
        nscale (cg ^ 2 + sg ^ 2)
          (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
            (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ)).2) := by
  ext <;> simp only [joinPair, mirrorZ, qmul, nadd, nscale] <;> ring

end APFPaper6.TurnRule3
