/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_OrderCone
title: The cone of a record read from an order of records alone, what it is to be inside it, and what it is for a placing of one order in another to hold everything between
inputs_revision: 2026-11-20.2 (no declared input is consumed; the three predicates are said of any partial order)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 a3494b058bfe3390108bbda004e5e7e09e0141b579f9e551acc0929ebfa2a4ca), kept in Old/ as
 Def_APFPaper6_OrderCone_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
 ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON: it imports Mathlib only. Its code uses no declared form of an input and
 none of B03 or B05.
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
source: the author, 2026-11-18 23:14 to 23:24 PST: "time is realted to the speed of light. thats why its so
 constant - its an artifact of the refresh rate of distinction"; "moving observers get the same c is special
 relativity"; "yes, density is going to fall out of this"; "full throttle attack". Paper 6 v3.20:536-552 (the
 order of irreversible records is to fix the cones; Hawking-King-McCarthy and Malament imported). Paper 3
 v3.23:1693 ("the order in which commitments are made is time itself"). Codebank apf/extensions.py,
 check_L_HKM_causal_geometry (its docstring asks the order to be dense) and apf/spacetime.py,
 check_Delta_ordering (three supplied events; denseness is not among its checks).
standing: three predicates, typed by this seat so that the author's idea can be tested. They state no input
 and adopt no reading. That the order of records is the order of cause is Paper 6's identification and is
 not made here.
statement: OnCone x y says x is before y and any two records between them are ordered. InsideCone x y says
 x is before y and some two records between them are not ordered. HoldsAllBetween e says of a placing e of
 one order in another that every record of the larger order lying between two placed records is itself a
 placed record.
reading: no observer and no speed is named. The cone is read from which records are before which.
-/
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Interval.Set.Defs

set_option autoImplicit false
namespace APFPaper6.OrderCone

/-- `y` is on the cone of `x`: `x` is before `y`, and any two records between them are ordered. -/
def OnCone {E : Type*} [PartialOrder E] (x y : E) : Prop :=
  x ≤ y ∧ IsChain (· ≤ ·) (Set.Icc x y)

/-- `y` is inside the cone of `x`: `x` is before `y`, and some two records between them are not
ordered. -/
def InsideCone {E : Type*} [PartialOrder E] (x y : E) : Prop :=
  x ≤ y ∧ ¬ IsChain (· ≤ ·) (Set.Icc x y)

/-- A placing of one order in another holds everything between: every record of the larger order
lying between two placed records is a placed record. -/
def HoldsAllBetween {E F : Type*} [PartialOrder F] (e : E → F) : Prop :=
  ∀ (x y : E) (p : F), e x ≤ p → p ≤ e y → ∃ z : E, e z = p

end APFPaper6.OrderCone
