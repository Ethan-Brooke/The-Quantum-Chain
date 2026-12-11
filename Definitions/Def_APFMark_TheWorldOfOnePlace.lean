/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldOfOnePlace
title: The source data of a world made of Spencer-Brown's arrangements at one place: a state is an arrangement, a process is an arrangement with one place left open, a protocol is an arrangement set beside what it is given, and it keeps one record when a mark is left once it is simplified
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-26, 05:41 Pacific time ("Yes, make the world"). The page that
 session EthanBrooke-01WrrBvt filed for this seat on 2026-11-25
 (TEE_UP_for_the_builder_seat_a_mark_world_that_meets_the_declared_forms_what_exists_what_is_asked_and_what_may_not_be_said),
 which asks for marks as the archive types them, a protocol as an arrangement, what it keeps as the marks
 left when it is simplified, a bill of epsilon for each, a capacity, and each declared form met or failed.
 CONSULTED FIRST. Def_APFPaper6_MarkWorldSourceData (this seat's, 2026-11-20), whose pattern of source
 data this file follows: the distinctions, the record a distinction needs, the protocols, what a
 protocol keeps, the occupant's alignment, the joint class set to the extensional one, and one statement
 of the forms. Def_APFMark_MarksDrawnAndArrangementsWithAHole (this seat's, pass 191) for the count of
 marks and for an arrangement with a place left open. Def_LawsOfForm_Arithmetic, the archive's file,
 carried unchanged. Def_APFB07a_ProtocolBinding (this seat's) for A2 said of protocols, after this
 seat's records RULING_A2_ranges_over_the_protocols_and_two_that_keep_the_same_records_are_one_configuration_2026-11-20
 and RULING_a_configuration_is_what_is_kept_2026-11-20. The declared forms are the ledger's own files:
 Def_APF_B01_DeclaredInput, Def_APF_B02_DeclaredInput, Def_APF_B03_DeclaredInput_r2,
 Def_APF_B04_DeclaredInput, Def_APF_B05_DeclaredInput_r2, Def_APF_B06_DeclaredInput,
 Def_APF_B07a_DeclaredInput, Def_APF_B07b_DeclaredInput, with Def_APFB06_ExtensionalJoint and
 Def_APFB06_PhysicalDomain. Def_APF_B02_DeclaredInput_r2_proposed is this seat's proposed form of B02
 with its second sentence; it is a proposal and not a live node.
status: SUPPLIED. Every item of the data is a TYPING CHOICE of this seat and none is ruled. Supplied:
 that there is one context; that a state is an arrangement; that a process is an arrangement with one
 place left open, and is in the profile of a state when what it makes of the state is marked; that the
 one distinction is whether an arrangement is marked; that a protocol is an arrangement set beside what
 it is given; that it keeps one record when a mark is left once it is simplified with nothing given, and
 none otherwise; that the bill is one unit for each record kept, so that epsilon is one; that the
 capacity is one; that the occupant sits at the mark and carries the one distinction; that the joint
 class is the extensional one; that A2 ranges over the protocols that serve the occupant's family.
 NOT SAID: that any input is derived from the mark, that this world is the world of the inputs, or that a
 form met here is thereby true. B03 and B05 are recorded in the inputs file as retired as inputs and kept
 as derived statements; their forms are among those stated here.
statement: definitions only, and no claim.
contents: follows: what can follow a state. Delta, Dist, theDistinction: the distinction domain.
 DeltaWithCrossing: the same domain with the crossing of the distinction listed beside it. setBeside,
 protocols, Pr, pOf: the protocols. kept, maint, suff, uses, Res, wholeRes, calibration, cap, fcost: the
 source data of the cost forms. Respects, heldD, alignA, actualJoint: the occupant's alignment.
 UpToRearranging, valueUpTo, marksUpTo: arrangements counted as the same when one rearranges to the
 other, with the value and the count of marks read on them. TheFormsHold: the declared forms said of
 these data.
note: A2 (B07a) is among the forms. Its formal fidelity is NOT CERTIFIED. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFMark_MarksDrawnAndArrangementsWithAHole
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput_r2_proposed
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B05_DeclaredInput_r2
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_PhysicalDomain
import Definitions.Def_APFB07a_ProtocolBinding

set_option autoImplicit false
namespace APFMark.OnePlace

open LawsOfForm

/-- What can follow a state. A process is an arrangement with one place left open; it is in the profile
of a state when what it makes of the state is marked. -/
def follows : (g : Unit) → Form → Hole → Prop := fun _ x c => value (fill c x) = true

/-- The distinction domain: the one distinction of a place, whether what is drawn there is marked. -/
abbrev Delta : (g : Unit) → (Form → Bool) → Prop := fun _ d => d = value

/-- The same domain with the crossing of the distinction listed beside it. -/
abbrev DeltaWithCrossing : (Form → Bool) → Prop := fun d => d = value ∨ d = fun x => !(value x)

abbrev Dist (g : Unit) : Type := {d : Form → Bool // Delta g d}

instance instDecEqDist (g : Unit) : DecidableEq {d : Form → Bool // Delta g d} :=
  fun a b => isTrue (Subtype.ext (a.property.trans b.property.symm))

/-- The one distinction. -/
def theDistinction (g : Unit) : Dist g := ⟨value, rfl⟩

/-- An arrangement set beside what is given. -/
def setBeside (a : Form) : Hole := Hole.after a Hole.here

/-- Protocols: the arrangements, each set beside what it is given. -/
def protocols : (g : Unit) → Set Hole := fun _ => {c | ∃ a : Form, c = setBeside a}

abbrev Pr (g : Unit) : Type := {c : Hole // c ∈ protocols g}

/-- The protocol of an arrangement. -/
def pOf (g : Unit) (a : Form) : Pr g :=
  ⟨setBeside a, show ∃ b : Form, setBeside a = setBeside b from ⟨a, rfl⟩⟩

/-- What a protocol keeps: one record when a mark is left once it is simplified with nothing given,
and none otherwise. -/
def kept (g : Unit) (p : {c : Hole // c ∈ protocols g}) : Finset Unit :=
  if value (fill p.val Form.blank) = true then {()} else ∅

def maint (g : Unit) (p : {c : Hole // c ∈ protocols g}) : Set Unit := ↑(kept g p)

def suff (g : Unit) (_ : {c : Hole // c ∈ protocols g}) (s : Set Unit)
    (_ : {d : Form → Bool // Delta g d}) : Prop := () ∈ s

def uses (g : Unit) (_ : {c : Hole // c ∈ protocols g})
    (_ : {d : Form → Bool // Delta g d}) (_ : Set Unit) : Prop := True

abbrev Res : Unit → Type := fun _ => Finset Unit

/-- A protocol's resource: the records it keeps. -/
def wholeRes (g : Unit) (p : {c : Hole // c ∈ protocols g}) : Res g := kept g p

/-- Its bill: one unit a record. -/
def calibration : (g : Unit) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- The capacity: one. -/
def cap : Unit → NNReal := fun _ => 1

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (g : Unit) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- That the distinction is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Unit) (d : {d : Form → Bool // Delta g d}) (x y : Form),
    follows g x = follows g y → d.val x = d.val y

/-- What the occupant carries: the one distinction. -/
def heldD : Finset (Dist ()) := {theDistinction ()}

/-- The occupant's alignment: it sits at the mark and carries the one distinction. -/
def alignA (hr : Respects) : APFB06.OriginalAlignment (follows ())
    (APFB06.physicalDomain (follows ()) (Delta ()) (hr ())) where
  carrier := APFB01.physicalClass (follows ()) marked
  carried := heldD.map (APFB06.taskEquiv (follows ()) (Delta ()) (hr ())).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    rw [Finset.mem_singleton.mp hd]
    rfl

def actualJoint (hr : Respects) : Set (Sigma fun g : Unit =>
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g))) :=
  {⟨(), alignA hr⟩}

/-- Arrangements counted as the same when one rearranges to the other. -/
abbrev UpToRearranging : Type := Quot ArrangementEq

/-- The value, read on arrangements up to rearranging. -/
def valueUpTo : UpToRearranging → Bool :=
  Quot.lift value (fun a b h => by
    induction h with
    | refl a => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | assoc a b c =>
      show ((value a || value b) || value c) = (value a || (value b || value c))
      exact Bool.or_assoc _ _ _
    | comm a b =>
      show (value a || value b) = (value b || value a)
      exact Bool.or_comm _ _
    | unit a =>
      show (false || value a) = value a
      exact Bool.false_or _
    | cross _ ih =>
      simp only [value, ih]
    | left c _ ih =>
      simp only [value, ih]
    | right a _ ih =>
      simp only [value, ih])

/-- The number of marks drawn, read on arrangements up to rearranging. -/
def marksUpTo : UpToRearranging → Nat :=
  Quot.lift marksDrawn (fun a b h => by
    induction h with
    | refl a => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | assoc a b c =>
      show marksDrawn a + marksDrawn b + marksDrawn c = marksDrawn a + (marksDrawn b + marksDrawn c)
      omega
    | comm a b =>
      show marksDrawn a + marksDrawn b = marksDrawn b + marksDrawn a
      omega
    | unit a =>
      show 0 + marksDrawn a = marksDrawn a
      omega
    | cross _ ih =>
      simp only [marksDrawn]
      omega
    | left c _ ih =>
      simp only [marksDrawn]
      omega
    | right a _ ih =>
      simp only [marksDrawn]
      omega)

/-- The declared forms on the supplied data. B02 is said with its second sentence, in this seat's
proposed form. A2 ranges over the protocols that serve what the occupant carries; the one minimum is
said of what is kept. -/
def TheFormsHold (hr : Respects) : Prop :=
  (∀ g : Unit, APF_B01_DeclaredInput (follows g)
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Form) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Form) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Form) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Form) =>
        f (APFB01.physicalClass (follows g) x))) ∧
    APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => Form) (Q := fun _ => Hole)
      (P := fun g => {c : Hole // c ∈ protocols g}) (Record := fun _ => Unit)
      follows Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Unit) (D := fun g => {d : Form → Bool // Delta g d})
      (P := fun g => {c : Hole // c ∈ protocols g}) (R := fun _ => Finset Unit)
      (Record := fun _ => Unit) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Unit) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Unit) (D := fun g => {d : Form → Bool // Delta g d})
      (P := fun g => {c : Hole // c ∈ protocols g}) (R := fun _ => Finset Unit)
      (Record := fun _ => Unit) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (follows g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (follows g) (Delta g) (hr g) t) s))
      wholeRes calibration cap (actualJoint hr) ∧
    APFB07a.A2Selection (Interface := Unit)
      (Configuration := fun g => {c : Hole // c ∈ protocols g})
      (fun _ p => APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) ((cap () : NNReal) : ℝ) heldD p)
      (fun _ p => APFB07a.protocolBill (wholeRes ()) (calibration ()) p)
      (fun _ => pOf () marked) ∧
    APFB07b.BWUniqueMinimum (Interface := Unit) (Configuration := fun _ => Finset Unit)
      (fun _ K => ∃ p : {c : Hole // c ∈ protocols ()},
        APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
          (uses ()) ((cap () : NNReal) : ℝ) heldD p ∧ kept () p = K)
      (fun _ K => (K.card : ℝ))

end APFMark.OnePlace
