/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TwoWaysOnTheGrid
title: Two ways on the grid: what the two hold for each pair of places, a record of the rule for each way, a making by each way at a place, the records and the bill, the pair of two fields, and the mirror image of a field
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 f69d913bdfdb95dc183551d0ec937fcd78f7f73cdfbc119836bacf2603673d4f), kept in Old/ as
 Def_APFPaper6_TwoWaysOnTheGrid_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 29 modules of the two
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
source: The author's words of 2026-11-20 07:36 HST: "Proceed are we building this out in our world? Can
 we keep building the world?" His ruling of 2026-11-20 00:55 HST on what two things at a place hold.
 Def_APFPaper6_MarksOnTheGrid (pass 87: one way on the grid with marks) and
 Def_APFPaper6_TwoWaysWorld (pass 88: two ways at one place), which this joins.
status: SUPPLIED. The joint at each pair of places is the joint the author ruled for one place; that
 two things at two different places hold such a joint is this seat's step and is NOT RULED. Each way
 moves by the one-axis rule on its own; a making by a way at a place leaves that way at that place; a
 record costs one unit; the capacity is given.
statement: JField gives a joint for each pair of places, the first way's and the second way's. swapJ
 exchanges the two ways in a joint. tickSecond and tickFirst are one record of the rule for the second
 way and for the first. pairF is the pair of two ways' fields. madeFirstF and madeSecondF are what a
 making by a way at a place leaves; openFirstAt and openSecondAt say a side can be gained there. Fr
 has readings, makings and a record of the rule for each way. negP is the opposite place and
 mirrorField the mirror image of a field seen from the opposite place.
-/
import Definitions.Def_APFPaper6_TwoWaysWorld
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWaysGrid

/-- What two ways hold on the grid: a joint for each pair of places. -/
abbrev JField : Type := V3 → V3 → TwoWays.Joint2

/-- The axis each way's number is laid along. -/
abbrev Ctx : Type := Fin 3 × Fin 3

/-- A record: which way, a place, a mark and a side. -/
abbrev Rc : Type := Bool × V3 × Fin 3 × Bool

abbrev St : Type := (Rc → Bool) × JField

abbrev Raw : Ctx → Type := fun _ => St

/-- The joint that holds nothing. -/
def zeroJ : TwoWays.Joint2 := (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)

/-- A joint with the two ways exchanged. -/
def swapJ (J : TwoWays.Joint2) : TwoWays.Joint2 :=
  (⟨J.1.r, J.1.x, J.2.r, J.2.x⟩, ⟨J.1.y, J.1.z, J.2.y, J.2.z⟩)

/-- One record of the rule for the second way, onto its axis `k`. -/
def tickSecond (k : Fin 3) (Ψ : JField) : JField := fun p q =>
  (MarkGrid.tickField k (fun q' => (Ψ p q').1) q, MarkGrid.tickField k (fun q' => (Ψ p q').2) q)

/-- One record of the rule for the first way, onto its axis `k`. -/
def tickFirst (k : Fin 3) (Ψ : JField) : JField := fun p q =>
  swapJ (MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).1) p,
    MarkGrid.tickField k (fun p' => (swapJ (Ψ p' q)).2) p)

/-- The pair of two ways' fields. -/
def pairF (ψ φ : V3 → Num4) : JField := fun p q => TwoWays.pairOf (ψ p) (φ q)

/-- What a making by the first way at a place leaves: the first way is at that place, on the side
gained. -/
def madeFirstF (p : V3) (s : Bool) (Ψ : JField) : JField := fun p' q =>
  if p' = p then TwoWays.gainFirst s (Ψ p q) else zeroJ

/-- What a making by the second way at a place leaves. -/
def madeSecondF (q : V3) (t : Bool) (Ψ : JField) : JField := fun p q' =>
  if q' = q then TwoWays.gainSecond t (Ψ p q) else zeroJ

/-- The first way can gain a side at a place: somewhere the second way may be, the joint has a part
there. -/
def openFirstAt (p : V3) (s : Bool) (Ψ : JField) : Prop := ∃ q : V3, TwoWays.firstOpen s (Ψ p q)

/-- The second way can gain a side at a place. -/
def openSecondAt (q : V3) (t : Bool) (Ψ : JField) : Prop := ∃ p : V3, TwoWays.secondOpen t (Ψ p q)

def openAt : Bool → V3 → Bool → JField → Prop
  | true, p, s, Ψ => openFirstAt p s Ψ
  | false, q, t, Ψ => openSecondAt q t Ψ

def madeF : Bool → V3 → Bool → JField → JField
  | true, p, s, Ψ => madeFirstF p s Ψ
  | false, q, t, Ψ => madeSecondF q t Ψ

/-- The record of a side of a way's present mark at a place. -/
def recAt (w : Bool) (c : Ctx) (p : V3) (s : Bool) : Rc := (w, p, TwoWays.axisOf w c, s)

/-- The fragments: a reading of a record, a making by one way at a place, and a record of the rule for
each way. -/
inductive Fr : Ctx → Ctx → Type
  | rd (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | mk (c : Ctx) (w : Bool) (p : V3) (s : Bool) : Fr c c
  | tick1 (c : Ctx) : Fr c (c.1 + 1, c.2)
  | tick2 (c : Ctx) : Fr c (c.1, c.2 + 1)

def made (c : Ctx) (w : Bool) (p : V3) (s : Bool) (x : St) : St :=
  (Function.update x.1 (recAt w c p s) true, madeF w p s x.2)

def runs : {g h : Ctx} → Fr g h → St → Prop
  | _, _, .rd c w p s, x => x.1 (recAt w c p s) = true
  | _, _, .mk _ w p s, x => openAt w p s x.2
  | _, _, .tick1 _, _ => True
  | _, _, .tick2 _, _ => True

def act : {g h : Ctx} → Fr g h → St → St
  | _, _, .rd _ _ _ _, x => x
  | _, _, .mk c w p s, x => made c w p s x
  | _, _, .tick1 c, x => (x.1, tickFirst (c.1 + 1) x.2)
  | _, _, .tick2 c, x => (x.1, tickSecond (c.2 + 1) x.2)

def step : (g h : Ctx) → Fr g h → Raw g → Raw h → Prop := fun _ _ f x y => runs f x ∧ y = act f x

def kf : {h k : Ctx} → Fr h k → Finset Rc
  | _, _, .rd c w p s => {recAt w c p s}
  | _, _, .mk c w p s => {recAt w c p s}
  | _, _, .tick1 _ => ∅
  | _, _, .tick2 _ => ∅

def keptFrag : (g h k : Ctx) → Fr h k → Finset Rc := fun _ _ _ f => kf f

abbrev Res : Ctx → Type := fun _ => Finset Rc

def resource : (g : Ctx) → WordFrom Fr g → Res g := fun g w =>
  keptByFragments (Rec := fun _ => Rc) keptFrag g w.2

def calibration : (g : Ctx) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- One capacity for the whole patch, to be given. -/
def cap (C : NNReal) : Ctx → NNReal := fun _ => C

abbrev InClass (C : NNReal) : (g : Ctx) → Raw g → WordFrom Fr g → Prop :=
  Cont step resource calibration (cap C)

/-- A record read: a way, a place and a side of that way's present mark. -/
def readSide : (g : Ctx) → Bool × V3 × Bool → Raw g → Bool := fun g d x =>
  x.1 (recAt d.1 g d.2.1 d.2.2)

/-- The one-making word. -/
def gain (c : Ctx) (w : Bool) (p : V3) (s : Bool) : WordFrom Fr c :=
  ⟨c, Word.single (Fr.mk c w p s)⟩

/-- The opposite place. -/
def negP (p : V3) : V3 := ⟨-p.x, -p.y, -p.z⟩

/-- The mirror image of a field, seen from the opposite place. -/
def mirrorField (φ : V3 → Num4) : V3 → Num4 := fun p => MarkWorld.flipNum (φ (negP p))

end APFPaper6.TwoWaysGrid
