/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_JointRecordOrder
title: Joint records between neighbouring contexts on a line: what it is for two of them to share a context, for a context to be party to one, and for one to follow another by a given number of steps; the regular pattern in which every context makes one joint record at a time, alternately with each neighbour; and, for contexts on a grid, being at most a number of hops away, handing on, and the quarter turn of the grid
inputs_revision: 2026-11-20.2 (no declared input is consumed)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 613026a94a461654c2901783b9690008f3acf0dabfbffca40035da524c78f7bb), kept in Old/ as
 Def_APFPaper6_JointRecordOrder_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: the author, 2026-11-19 05:21 HST: "Proceed - read paper 6 first, and paper 3 also". Paper 3 v3.23,
 the lemma on irreversibility (1622-1650: an interaction commits capacity at both interfaces at once, and no
 observer at one of them can free it) and 1456-1470 ("A joint line billed at two or more interfaces ... is
 one fact spanning billing loci: L_irr's simultaneity object, a record"); 1693 ("the order in which
 commitments are made is time itself. Each selection event adds one step to that order"). Paper 6
 Supplement v2.26, 1076-1080 (capacity overflow gives multiple loci; "the independent interfaces are the
 spatial points"; the order of irreversible records gives the cones) and 372-374 (the imported monogamy
 lemma: at saturation each anchor carries at most one independent obligation). Paper 0 v6.3.2, 3492
 ("a finite coordination throughput ... and an irreversible record order"). The author, 2026-11-14:
 "jointness stops at pairs" (RULING_jointness_stops_at_pairs_2026-11-14).
standing: SUPPLIED. Bare data. It meets no declared form and is not derived from the eight. This seat's
 choices: the contexts stand on a line; a joint record is between two neighbouring contexts and no more;
 in the regular pattern each context is party to exactly one joint record at each layer, alternately with
 its left and right neighbour. That a record of the papers is joint between two interfaces is the papers'.
 That it is between neighbours, and the regular pattern, are not.
statement: for records with a bond (the record is joint between the context numbered by its bond and the
 next one): SharesContext says two records' bonds are the same or next to each other. PartyTo c e says the
 context c is one of the two of e. ChainOf step n e f says f is reached from e in n steps of the relation
 step. In the regular pattern a record is a pair of whole numbers; layer is their sum, bond their
 difference, and next e f says f is the next record of one of the two contexts of e. For contexts on a
 grid (pairs of whole numbers): AtMostHops n a b says b is reached from a in at most n steps along rows and
 columns, written as four inequalities; HandsOn a b says b is a or next to a; gridTurn is the quarter turn.
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.JointRecords

/-- Two joint records on a line share a context: their bonds are the same or next to each other. -/
def SharesContext {E : Type*} (bond : E → ℤ) (e f : E) : Prop :=
  bond f = bond e ∨ bond f = bond e + 1 ∨ bond f + 1 = bond e

/-- The context `c` is one of the two contexts the record `e` is joint between. -/
def PartyTo {E : Type*} (bond : E → ℤ) (c : ℤ) (e : E) : Prop :=
  c = bond e ∨ c = bond e + 1

/-- `f` is reached from `e` in `n` steps. -/
inductive ChainOf {E : Type*} (step : E → E → Prop) : ℕ → E → E → Prop
  | refl (e : E) : ChainOf step 0 e e
  | tail {n : ℕ} {e f g : E} : ChainOf step n e f → step f g → ChainOf step (n + 1) e g

/-- The layer of a record of the regular pattern. -/
def layer (e : ℤ × ℤ) : ℤ := e.1 + e.2

/-- The bond of a record of the regular pattern: it is joint between this context and the next. -/
def bond (e : ℤ × ℤ) : ℤ := e.1 - e.2

/-- `f` is the next record of one of the two contexts of `e`. -/
def next (e f : ℤ × ℤ) : Prop :=
  f = (e.1 + 1, e.2) ∨ f = (e.1, e.2 + 1)

/-- `b` is at most `n` hops from `a` on a grid of contexts, stepping along rows and columns. -/
def AtMostHops (n : ℤ) (a b : ℤ × ℤ) : Prop :=
  (b.1 - a.1) + (b.2 - a.2) ≤ n ∧ (b.1 - a.1) - (b.2 - a.2) ≤ n ∧
    (a.1 - b.1) + (b.2 - a.2) ≤ n ∧ (a.1 - b.1) - (b.2 - a.2) ≤ n

/-- A joint record on a grid hands on from a context to the same context or one next to it. -/
def HandsOn (a b : ℤ × ℤ) : Prop := AtMostHops 1 a b

/-- A quarter turn of the grid of contexts. -/
def gridTurn (a : ℤ × ℤ) : ℤ × ℤ := (-a.2, a.1)

end APFPaper6.JointRecords
