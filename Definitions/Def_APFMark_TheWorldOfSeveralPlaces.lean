/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldOfSeveralPlaces
title: The source data of a world made of rows of Spencer-Brown's arrangements: a context is a row of places kept apart, a state is an arrangement at each place, the distinctions are one for each place, a protocol is an arrangement set beside what is given at each place, and it keeps the record of each place where a mark is left
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:20 Pacific time ("Yes"), given to this seat's question "Shall I
 build the world of several places next?" A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldOfOnePlace (this seat's, pass 196), which this file follows item
 for item with a row of places where that file has one. Def_APFPaper6_MarkWorldSourceData (this seat's,
 2026-11-20). Def_APFB07a_ProtocolBinding and Def_APF_B06_DeclaredInput_r2_proposed (this seat's; the
 second is a proposal and not a live node). The ledger's declared forms, as named in the header of
 Def_APFMark_TheWorldOfOnePlace. Def_LawsOfForm_Arithmetic, the archive's file, carried unchanged.
status: SUPPLIED. Every item of the data is a TYPING CHOICE of this seat and none is ruled. Supplied
 above all: THAT THE PLACES ARE KEPT APART. A row is a function from places to arrangements and is not
 itself an arrangement; Spencer-Brown's arithmetic does not give it, since marks set side by side in one
 arrangement condense. Supplied besides: that a context is a row of g+1 places, one context for each
 number g; that a process is an arrangement with one place left open at each place, and is in the
 profile of a state when what it makes of every place is marked; that the distinctions are one for each
 place, whether what is drawn there is marked; that a protocol is an arrangement set beside what is
 given at each place; that it keeps the record of each place where a mark is left once it is simplified
 with nothing given; that a distinction needs the record of its own place and no other; that the bill is
 one unit for each record kept, so that epsilon is one; that the capacity of a context is the number of
 its places; that an interface is a context together with a set of its places, and the occupant there
 sits at the row marked at those places and carries their distinctions; that the joint class is the
 extensional one; that A2 ranges over the protocols that serve what the occupant carries.
 NOT SAID: that any input is derived from the mark, that this world is the world of the inputs, or that a
 form met here is thereby true. B03 and B05 are recorded in the inputs file as retired as inputs and kept
 as derived statements; their forms are among those stated here.
statement: definitions only, and no claim.
contents: Row, Proc, follows, probeAt: states, processes, what can follow, and the process that reads one
 place. Delta, Dist, dd, placeOf: the distinctions and the place of each. single, rowOf: the row marked
 at one place, and at the places of a set. protocols, Pr, pOf: the protocols. kept, maint, suff, uses,
 Res, wholeRes, calibration, cap, fcost: the source data of the cost forms. Respects, heldOf, alignOf,
 actualJoint: what the occupant carries at an interface and its alignment. Iface: the interfaces.
 TheFormsHold: the declared forms said of these data.
note: A2 (B07a) is among the forms. Its formal fidelity is NOT CERTIFIED. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfOnePlace
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm
open APFMark.OnePlace (setBeside)

/-- A state of a context of `g + 1` places: an arrangement at each place. -/
abbrev Row (g : Nat) : Type := Fin (g + 1) → Form

/-- A process: an arrangement with one place left open, at each place. -/
abbrev Proc (g : Nat) : Type := Fin (g + 1) → Hole

/-- What can follow a state: a process is in its profile when what it makes of every place is
marked. -/
def follows : (g : Nat) → Row g → Proc g → Prop :=
  fun _ x c => ∀ i, value (fill (c i) (x i)) = true

/-- The process that reads one place: it leaves that place as given and marks every other. -/
def probeAt (g : Nat) (i : Fin (g + 1)) : Proc g :=
  fun j => if j = i then Hole.here else setBeside marked

/-- The distinction domain: one distinction for each place, whether what is drawn there is marked. -/
abbrev Delta : (g : Nat) → (Row g → Bool) → Prop :=
  fun g d => ∃ i : Fin (g + 1), d = fun x => value (x i)

abbrev Dist (g : Nat) : Type := {d : Row g → Bool // Delta g d}

noncomputable instance instDecEqDist (g : Nat) : DecidableEq {d : Row g → Bool // Delta g d} :=
  Classical.decEq _

/-- The distinction of a place. -/
def dd (g : Nat) (i : Fin (g + 1)) : Dist g := ⟨fun x => value (x i), i, rfl⟩

/-- The place of a distinction. -/
noncomputable def placeOf (g : Nat) (d : {d : Row g → Bool // Delta g d}) : Fin (g + 1) :=
  Classical.choose d.property

/-- The row marked at one place and blank at every other. -/
def single (g : Nat) (i : Fin (g + 1)) : Row g := fun j => if j = i then marked else Form.blank

/-- The row marked at the places of a set and blank at every other. -/
def rowOf (g : Nat) (T : Finset (Fin (g + 1))) : Row g :=
  fun i => if i ∈ T then marked else Form.blank

/-- Protocols: at each place an arrangement set beside what is given there. -/
def protocols : (g : Nat) → Set (Proc g) := fun _ => {c | ∀ i, ∃ a : Form, c i = setBeside a}

abbrev Pr (g : Nat) : Type := {c : Proc g // c ∈ protocols g}

/-- The protocol of a row of arrangements. -/
def pOf (g : Nat) (a : Row g) : Pr g :=
  ⟨fun i => setBeside (a i),
    show ∀ i, ∃ b : Form, setBeside (a i) = setBeside b from fun i => ⟨a i, rfl⟩⟩

/-- What a protocol keeps: the record of each place where a mark is left once it is simplified with
nothing given. -/
def kept (g : Nat) (p : {c : Proc g // c ∈ protocols g}) : Finset (Fin (g + 1)) :=
  Finset.univ.filter (fun i => value (fill (p.val i) Form.blank) = true)

def maint (g : Nat) (p : {c : Proc g // c ∈ protocols g}) : Set (Fin (g + 1)) := ↑(kept g p)

/-- A distinction needs the record of its own place. -/
def suff (g : Nat) (_ : {c : Proc g // c ∈ protocols g}) (s : Set (Fin (g + 1)))
    (d : {d : Row g → Bool // Delta g d}) : Prop := placeOf g d ∈ s

def uses (g : Nat) (_ : {c : Proc g // c ∈ protocols g})
    (_ : {d : Row g → Bool // Delta g d}) (_ : Set (Fin (g + 1))) : Prop := True

abbrev Res : Nat → Type := fun g => Finset (Fin (g + 1))

/-- A protocol's resource: the records it keeps. -/
def wholeRes (g : Nat) (p : {c : Proc g // c ∈ protocols g}) : Res g := kept g p

/-- Its bill: one unit a record. -/
def calibration : (g : Nat) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- The capacity of a context: the number of its places. -/
def cap : Nat → NNReal := fun g => ((g + 1 : ℕ) : NNReal)

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (g : Nat) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Nat) (d : {d : Row g → Bool // Delta g d}) (x y : Row g),
    follows g x = follows g y → d.val x = d.val y

/-- The distinctions of the places of a set. -/
noncomputable def heldOf (g : Nat) (H : Finset (Fin (g + 1))) : Finset (Dist g) := H.image (dd g)

/-- The occupant's alignment at an interface: it sits at the row marked at the places of `H` and
carries their distinctions. -/
noncomputable def alignOf (hr : Respects) (g : Nat) (H : Finset (Fin (g + 1))) :
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g)) where
  carrier := APFB01.physicalClass (follows g) (rowOf g H)
  carried := (heldOf g H).map (APFB06.taskEquiv (follows g) (Delta g) (hr g)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    show value (if i ∈ H then marked else Form.blank) = true
    rw [if_pos hi]
    rfl

/-- The alignments: one for each context and each set of its places. -/
def actualJoint (hr : Respects) : Set (Sigma fun g : Nat =>
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g))) :=
  {o | ∃ (g : Nat) (H : Finset (Fin (g + 1))), o = ⟨g, alignOf hr g H⟩}

/-- An interface: a context together with the set of its places whose distinctions the occupant
carries there. -/
abbrev Iface : Type := Sigma fun g : Nat => Finset (Fin (g + 1))

/-- The declared forms on the supplied data. B02 is said with its second sentence, in this seat's
proposed form. A2 ranges, at each interface, over the protocols that serve what the occupant carries
there; the one minimum is said of what is kept. -/
def TheFormsHold (hr : Respects) : Prop :=
  (∀ g : Nat, APF_B01_DeclaredInput (follows g)
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Row g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Row g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Row g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : Row g) =>
        f (APFB01.physicalClass (follows g) x))) ∧
    APFB02.B02SourceMeaning_r2 (Context := Nat) (X := fun g => Row g) (Q := fun g => Proc g)
      (P := fun g => {c : Proc g // c ∈ protocols g}) (Record := fun g => Fin (g + 1))
      follows Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Nat) (D := fun g => {d : Row g → Bool // Delta g d})
      (P := fun g => {c : Proc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g + 1)))
      (Record := fun g => Fin (g + 1)) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Nat) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Nat) (D := fun g => {d : Row g → Bool // Delta g d})
      (P := fun g => {c : Proc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g + 1)))
      (Record := fun g => Fin (g + 1)) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (follows g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (follows g) (Delta g) (hr g) t) s))
      wholeRes calibration cap (actualJoint hr) ∧
    APFB07a.A2Selection (Interface := Iface)
      (Configuration := fun k => {c : Proc k.1 // c ∈ protocols k.1})
      (fun k p => APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
        (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p)
      (fun k p => APFB07a.protocolBill (wholeRes k.1) (calibration k.1) p)
      (fun k => pOf k.1 (rowOf k.1 k.2)) ∧
    APFB07b.BWUniqueMinimum (Interface := Iface)
      (Configuration := fun k => Finset (Fin (k.1 + 1)))
      (fun k K => ∃ p : {c : Proc k.1 // c ∈ protocols k.1},
        APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
          (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p ∧ kept k.1 p = K)
      (fun _ K => (K.card : ℝ))

end APFMark.Places
