/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TwoWaysWorld
title: Two ways at a place as a world with records: a making or a reading for either way, a turn of either way onto its next axis, the bill by the number of records kept, and the continuation class
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 a92495180f883a80fdf01eded3f2011704494b18ad22ca767a084d9f805a3abf), kept in Old/ as
 Def_APFPaper6_TwoWaysWorld_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 25 modules of the two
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
source: CONSULTED FIRST. This seat's Def_APFPaper6_TwoWaysAtAPlace (pass 87: the joint, supplied and not
 ruled) and Def_APFPaper6_MarkAndMaking (pass 86). The pull-back seat's record of the author's ruling of
 2026-11-19 06:53 HST, read by search: it is said of "ways that differ only by holds on that mark", and
 lists "Three alternatives. Two objects." among what it does not settle. NOTE_derivation_pass_87,
 section 9 ("Two ways: words, records and bills"). The author's word of 2026-11-20 00:09 HST: "We are on
 the right path. Let's continue." A direction; not a ruling on the joint.
status: SUPPLIED. The joint is supplied and NOT RULED. Supplied besides: each way has its own three
 marks at the place and its own records; each way is turned onto its next axis on its own; a making by
 one way leaves the joint as the making leaves that way's part of it; a record costs one unit and the
 capacity is twelve.
statement: Rc is a record: which way, a mark and a side. Ctx is a context: the axis each way's number is
 laid along. St is a raw state: how the twelve records read, and the joint. gainSecond is the joint
 after the second way gains a side; turnFirst and turnSecond turn one way onto its next axis. axisOf and
 recOf name the mark and the record of a way in a context. sideOpen and gained say a way can gain a
 side, and what the joint is afterwards. Fr is the fragments: a reading, a making, and the two turns.
 made, runs, act, step, kf, keptFrag, resource, calibration, cap and InClass are as at the place with
 three marks. readSide reads a record; gain is the one-making word.
-/
import Definitions.Def_APFPaper6_TwoWaysAtAPlace

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- A record: which way (true for the first), a mark and a side. -/
abbrev Rc : Type := Bool × Fin 3 × Bool

/-- A context: the axis each way's number is laid along. -/
abbrev Ctx : Type := Fin 3 × Fin 3

/-- A raw state: how the twelve records read, and the joint. -/
abbrev St : Type := (Rc → Bool) × Joint2

abbrev Raw : Ctx → Type := fun _ => St

/-- The joint after the second way gains a side. -/
def gainSecond (s : Bool) (J : Joint2) : Joint2 := (MarkWorld.partOn s J.1, MarkWorld.partOn s J.2)

/-- The first way turned onto its next axis. -/
def turnFirst (J : Joint2) : Joint2 := actFirst ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J

/-- The second way turned onto its next axis. -/
def turnSecond (J : Joint2) : Joint2 := (MarkWorld.relay J.1, MarkWorld.relay J.2)

/-- The axis a way's number is laid along, in a context. -/
def axisOf : Bool → Ctx → Fin 3
  | true, c => c.1
  | false, c => c.2

/-- The record of a side of a way's present mark. -/
def recOf (w : Bool) (c : Ctx) (s : Bool) : Rc := (w, axisOf w c, s)

/-- A way can gain a side of its present mark. -/
def sideOpen : Bool → Bool → Joint2 → Prop
  | true, s, J => firstOpen s J
  | false, s, J => secondOpen s J

/-- The joint after a way gains a side. -/
def gained : Bool → Bool → Joint2 → Joint2
  | true, s, J => gainFirst s J
  | false, s, J => gainSecond s J

/-- The fragments: a reading of a record, a making by a way, and a turn of either way. -/
inductive Fr : Ctx → Ctx → Type
  | rd (c : Ctx) (w : Bool) (s : Bool) : Fr c c
  | mk (c : Ctx) (w : Bool) (s : Bool) : Fr c c
  | turn1 (c : Ctx) : Fr c (c.1 + 1, c.2)
  | turn2 (c : Ctx) : Fr c (c.1, c.2 + 1)

def made (c : Ctx) (w : Bool) (s : Bool) (x : St) : St :=
  (Function.update x.1 (recOf w c s) true, gained w s x.2)

def runs : {g h : Ctx} → Fr g h → St → Prop
  | _, _, .rd c w s, x => x.1 (recOf w c s) = true
  | _, _, .mk _ w s, x => sideOpen w s x.2
  | _, _, .turn1 _, _ => True
  | _, _, .turn2 _, _ => True

def act : {g h : Ctx} → Fr g h → St → St
  | _, _, .rd _ _ _, x => x
  | _, _, .mk c w s, x => made c w s x
  | _, _, .turn1 _, x => (x.1, turnFirst x.2)
  | _, _, .turn2 _, x => (x.1, turnSecond x.2)

def step : (g h : Ctx) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Ctx} → Fr h k → Finset Rc
  | _, _, .rd c w s => {recOf w c s}
  | _, _, .mk c w s => {recOf w c s}
  | _, _, .turn1 _ => ∅
  | _, _, .turn2 _ => ∅

def keptFrag : (g h k : Ctx) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Ctx → Type := fun _ => Finset Rc

def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

def cap : Ctx → NNReal := fun _ => 12

abbrev InClass : (g : Ctx) → Raw g → WordFrom Fr g → Prop := Cont step resource calibration cap

/-- A record read: the side `d.2` of the present mark of the way `d.1`. -/
def readSide : (g : Ctx) → Bool × Bool → Raw g → Bool := fun g d x => x.1 (recOf d.1 g d.2)

/-- The one-making word. -/
def gain (c : Ctx) (w : Bool) (s : Bool) : WordFrom Fr c := ⟨c, Word.single (Fr.mk c w s)⟩

end APFPaper6.TwoWays
