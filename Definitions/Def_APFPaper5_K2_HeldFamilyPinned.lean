/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper5_K2_HeldFamilyPinned
title: A record pins its side, said of K2's own held family: no closed word that keeps no record runs from a state to one where a member of the state's held family reads on its other side
inputs_revision: 2026-11-17.4
restated: 2026-11-17 20:13 HST, for bundle v52, at the author's word of 20:04 HST, "yes, thats perect", to this
 seat's question "Shall I push those two now and then build v52 with them aboard?"
 (RULING_push_the_two_then_build_v52_2026-11-17). HEADER ONLY. Every line after this comment is the file as
 in bundle v51 (sha256 526b3774956a366b9a0d293dbae426e17bc2914f57be77ec28347881523bc5cc), kept in Old/ as
 Def_APFPaper5_K2_HeldFamilyPinned_pre-restating_v52_2026-11-17.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED.
 Changed in this header: the revision named on the inputs_revision line, and this entry. Nothing else.
 WHAT HAPPENED: FOUNDATION_INPUTS revision 2026-11-17.4 was installed on 2026-11-17 at 19:11 HST (sha256
 641cb7725112dc24168d4b5342e8ab94feb8f7cb8803ded1fbb8ac1daf6316c8;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-17.4_2026-11-17). Two sentences were added to the end of B06's
 current wording: "A process that keeps no record changes nothing that is recorded. Every record a protocol
 keeps is the record of some tested distinction or family of tested distinctions, and is used for it." It
 changes no other wording and no declared Lean form. There is no installed revision 2026-11-17.3.
 HOW TO READ THE REST OF THIS HEADER: it was written before that install and is left as written. Where it
 says of either of those two sentences, or of what this seat's drafts call a record pinning its side, no
 free gain, the still recorded side (HeldFamilyPinned, NoFreeGain, RecordedSideStill), or of the sentence
 that every record a protocol keeps is some tested distinction's and used for it, that it is proposed, a
 ruling carried as a named hypothesis, NOT RULED, not installed or not an input: that is no longer so. The
 sentence is in the inputs at revision 2026-11-17.4. In the second sentence joint records count, by the
 author's ruling of 18:25 HST; the typing the inputs file names for it, as proposed and NOT RULED, is the
 family reading of pass 113 (EveryRecordIsNeededForATestedFamily), not the typings of passes 110, 111 or
 112. NOTHING ELSE that this header calls a candidate, a reading, a ruling or a hypothesis was installed:
 "every word of a context is a process", "a protocol maintains what its fragments keep" and the bill as a
 sum are the author's rulings and not inputs; SufficientSupportIsUsed, the clause "within capacity", and
 this seat's two conditions (the empty set of records is sufficient for no distinction; a positive lower
 bound on the costs of single distinctions) are this seat's and not ruled. The new text has no declared Lean
 form; definition nodes are the builder seat's. So everything here stands as before, each theorem on its
 named hypotheses or on its supplied world, and the Lean forms this seat typed for the new text are
 candidates: the inputs file marks their fidelity as proposed, not certified. A supplied world that breaks
 either new sentence is not a world of the inputs at revision 2026-11-17.4, whatever this header says of an
 earlier revision.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-17 11:41 HST: "A and all you can that's open", in answer to
 TEE_UP_does_a_record_pin_its_side_2026-11-17 and to this seat's "A, B, or open?"
 (RULING_a_record_pins_its_side_2026-11-17). Option A of that tee-up: "Yes. A record pins its side."
 And, under it: "What is held, from your rulings: on the recorded side, the distinctions that read true;
 on a raw mark, nothing of that mark." The held family of a state is the author's ruling of 2026-11-15
 (RULING_C_for_what_is_recorded_2026-11-15), as defined in the released Def_APFPaper5_K2_RecordedClass.
 The papers, the codebank and the existing Lean consulted are listed in
 Def_APFPaper1_NarrowFloorOnWords (pass 107) and in the tee-up; nothing further was opened for this file.
standing: A DEFINITION ONLY. Pinning is a RULED READING of the narrow floor, which is an adopted reading
 of a named hypothesis (P4) of the Paper 1 Supplement. It is NOT one of the eight declared inputs and it
 does not follow from them (APFB06.MovingWorld.held_family_is_not_pinned). Every theorem that uses it
 names it as a hypothesis.
fidelity:
 (a) This is pass 107's HeldSidesPinned with "what is held where" no longer supplied: at a raw
     possibility x of a context, a distinction is held when it is in K2's heldFamily of x, that is, when
     it is listed and reads true on x.
 (b) `listed` is the list of distinctions of each context, as a finite set. It is supplied.
 (c) A mark on which the occupant is in raw form has no held side. Raw form is not in the word data
     typed here: every raw possibility has a side on every listed distinction (B02). So this definition
     speaks of the recorded side only.
 (d) Closed words only, as in pass 107.
not_claimed: that pinning holds of the physical data; that it is or should be an input; anything about a
 mark on which the occupant is in raw form. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFPaper1_NarrowFloorOnWords
import Definitions.Def_APFPaper5_K2_RecordedClass

set_option autoImplicit false
namespace APFPaper5.K2
open APFPaper1.Continuation APFPaper1.NarrowOnWords

universe uC uF uX uK uD
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)] {Dn : Context → Type uD}

/-- A record pins its side, on the recorded side: no closed word that keeps no record, with keeping
taken fragment by fragment, runs from a raw possibility to one where a member of its held family reads
on its other side. The held family of a raw possibility is K2's: the listed distinctions that read true
on it. -/
def HeldFamilyPinned (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (reads : (g : Context) → Dn g → Raw g → Bool) (listed : (g : Context) → Finset (Dn g)) : Prop :=
  HeldSidesPinned step keptFrag reads (fun g x d => d ∈ heldFamily (reads g) (listed g) x)

end APFPaper5.K2
