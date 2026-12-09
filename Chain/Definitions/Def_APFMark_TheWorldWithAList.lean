/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldWithAList
title: The world with a list: a context has listed places, which are its distinctions, and places off the list, which are no distinction of it; the data on which the declared forms are checked
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 07:54 Pacific time ("Let’s do that and continue to use this
 opportunity to derive any inputs and definitions"), given to this seat's question "Shall I rebuild the
 world with a list, some places recorded and some off it, and check every form there next?" A
 direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldOfSeveralPlaces (this seat's, pass 197), which this file follows
 item for item: the same names in a new namespace, with a context now a pair. FOUNDATION_INPUTS revision
 2026-11-20.2, B02, the reading of 2026-11-14 as scoped on 2026-11-18: "They may differ in what they
 hold unrecorded. Then what can follow them tells them apart, and no side does."
status: SUPPLIED. Every item is supplied data of a world and a TYPING CHOICE of this seat; none is
 ruled. Supplied in particular: that a state has places that are no distinction of its context; that a
 protocol does nothing at them; that what can follow reads them; that the occupant may sit at any
 arrangement of the places off the list.
statement: definitions only, and no claim.
contents: a context is a pair (g, m): g + 1 listed places and m + 1 places off the list. St, Pc,
 follows, probeAt, probeOff, Delta, Dist, dd, placeOf, marksAt, single, rowOf, protocols, Pr, pOf,
 kept, maint, suff, uses, Res, wholeRes, calibration, cap, fcost, Respects, heldOf, alignOf,
 actualJoint, Iface, TheFormsHold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldOfSeveralPlaces

set_option autoImplicit false
namespace APFMark.Listed

open LawsOfForm
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-- A state of a context: an arrangement at each listed place and at each place off the list. -/
abbrev St (g : Nat × Nat) : Type := Row g.1 × Row g.2

/-- A process: an arrangement with one place left open, at each place on and off the list. -/
abbrev Pc (g : Nat × Nat) : Type := Proc g.1 × Proc g.2

/-- What can follow a state: a process is in its profile when what it makes of every place, on and off
the list, is marked. -/
def follows : (g : Nat × Nat) → St g → Pc g → Prop :=
  fun _ z c => (∀ i, value (fill (c.1 i) (z.1 i)) = true) ∧
    ∀ j, value (fill (c.2 j) (z.2 j)) = true

/-- The process that reads one listed place: it leaves that place as given and marks every other. -/
def probeAt (g : Nat × Nat) (i : Fin (g.1 + 1)) : Pc g :=
  (fun j => if j = i then Hole.here else setBeside marked, fun _ => setBeside marked)

/-- The process that reads one place off the list. -/
def probeOff (g : Nat × Nat) (j : Fin (g.2 + 1)) : Pc g :=
  (fun _ => setBeside marked, fun k => if k = j then Hole.here else setBeside marked)

/-- The distinction domain: one distinction for each LISTED place, whether what is drawn there is
marked. A place off the list is no distinction of the context. -/
abbrev Delta : (g : Nat × Nat) → (St g → Bool) → Prop :=
  fun g d => ∃ i : Fin (g.1 + 1), d = fun z => value (z.1 i)

abbrev Dist (g : Nat × Nat) : Type := {d : St g → Bool // Delta g d}

noncomputable instance instDecEqDist (g : Nat × Nat) :
    DecidableEq {d : St g → Bool // Delta g d} := Classical.decEq _

/-- The distinction of a listed place. -/
def dd (g : Nat × Nat) (i : Fin (g.1 + 1)) : Dist g := ⟨fun z => value (z.1 i), i, rfl⟩

/-- The place of a distinction. -/
noncomputable def placeOf (g : Nat × Nat) (d : {d : St g → Bool // Delta g d}) :
    Fin (g.1 + 1) := Classical.choose d.property

/-- Marks at the listed places of a set and nothing at the other listed places. -/
def marksAt (g : Nat × Nat) (T : Finset (Fin (g.1 + 1))) : Row g.1 :=
  fun i => if i ∈ T then marked else Form.blank

/-- The state marked at one listed place, blank at the other listed places, marked off the list. -/
def single (g : Nat × Nat) (i : Fin (g.1 + 1)) : St g :=
  (fun j => if j = i then marked else Form.blank, fun _ => marked)

/-- The state marked at the listed places of a set, blank at the other listed places, marked off the
list. -/
def rowOf (g : Nat × Nat) (T : Finset (Fin (g.1 + 1))) : St g := (marksAt g T, fun _ => marked)

/-- Protocols: at each listed place an arrangement set beside what is given there; off the list,
nothing. -/
def protocols : (g : Nat × Nat) → Set (Pc g) :=
  fun _ => {c | (∀ i, ∃ a : Form, c.1 i = setBeside a) ∧ ∀ j, c.2 j = Hole.here}

abbrev Pr (g : Nat × Nat) : Type := {c : Pc g // c ∈ protocols g}

/-- The protocol of a row of arrangements at the listed places. -/
def pOf (g : Nat × Nat) (a : Row g.1) : Pr g :=
  ⟨(fun i => setBeside (a i), fun _ => Hole.here),
    show (∀ i, ∃ b : Form, setBeside (a i) = setBeside b) ∧ ∀ _ : Fin (g.2 + 1), Hole.here = Hole.here
      from ⟨fun i => ⟨a i, rfl⟩, fun _ => rfl⟩⟩

/-- What a protocol keeps: the record of each listed place where a mark is left once it is simplified
with nothing given. -/
def kept (g : Nat × Nat) (p : {c : Pc g // c ∈ protocols g}) : Finset (Fin (g.1 + 1)) :=
  Finset.univ.filter (fun i => value (fill (p.val.1 i) Form.blank) = true)

def maint (g : Nat × Nat) (p : {c : Pc g // c ∈ protocols g}) : Set (Fin (g.1 + 1)) :=
  ↑(kept g p)

/-- A distinction needs the record of its own place. -/
def suff (g : Nat × Nat) (_ : {c : Pc g // c ∈ protocols g}) (s : Set (Fin (g.1 + 1)))
    (d : {d : St g → Bool // Delta g d}) : Prop := placeOf g d ∈ s

def uses (g : Nat × Nat) (_ : {c : Pc g // c ∈ protocols g})
    (_ : {d : St g → Bool // Delta g d}) (_ : Set (Fin (g.1 + 1))) : Prop := True

abbrev Res : Nat × Nat → Type := fun g => Finset (Fin (g.1 + 1))

/-- A protocol's resource: the records it keeps. -/
def wholeRes (g : Nat × Nat) (p : {c : Pc g // c ∈ protocols g}) : Res g := kept g p

/-- Its bill: one unit a record. -/
def calibration : (g : Nat × Nat) → Res g → NNReal := fun _ s => ((s.card : ℕ) : NNReal)

/-- The capacity of a context: the number of its listed places. -/
def cap : Nat × Nat → NNReal := fun g => ((g.1 + 1 : ℕ) : NNReal)

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (g : Nat × Nat) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Nat × Nat) (d : {d : St g → Bool // Delta g d}) (x y : St g),
    follows g x = follows g y → d.val x = d.val y

/-- The distinctions of the listed places of a set. -/
noncomputable def heldOf (g : Nat × Nat) (H : Finset (Fin (g.1 + 1))) : Finset (Dist g) :=
  H.image (dd g)

/-- The occupant's alignment at an interface: it sits at the state marked at the listed places of `H`,
with the places off the list drawn as `u`, and carries the distinctions of `H`. -/
noncomputable def alignOf (hr : Respects) (g : Nat × Nat) (H : Finset (Fin (g.1 + 1)))
    (u : Row g.2) :
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g)) where
  carrier := APFB01.physicalClass (follows g) ((marksAt g H, u) : St g)
  carried := (heldOf g H).map (APFB06.taskEquiv (follows g) (Delta g) (hr g)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    show value (if i ∈ H then marked else Form.blank) = true
    rw [if_pos hi]
    rfl

/-- The alignments: one for each context, each set of its listed places and each arrangement of the
places off the list. -/
def actualJoint (hr : Respects) : Set (Sigma fun g : Nat × Nat =>
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g))) :=
  {o | ∃ (g : Nat × Nat) (H : Finset (Fin (g.1 + 1))) (u : Row g.2), o = ⟨g, alignOf hr g H u⟩}

/-- An interface: a context together with the set of its listed places whose distinctions the occupant
carries there. -/
abbrev Iface : Type := Sigma fun g : Nat × Nat => Finset (Fin (g.1 + 1))

/-- The declared forms on the supplied data, as at pass 197: B02 with its second sentence in this
seat's proposed form; A2 at each interface over the protocols that serve what the occupant carries
there; the one minimum said of what is kept. -/
def TheFormsHold (hr : Respects) : Prop :=
  (∀ g : Nat × Nat, APF_B01_DeclaredInput (follows g)
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))) ∧
    APFB02.B02SourceMeaning_r2 (Context := Nat × Nat) (X := fun g => St g) (Q := fun g => Pc g)
      (P := fun g => {c : Pc g // c ∈ protocols g}) (Record := fun g => Fin (g.1 + 1))
      follows Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Nat × Nat) (D := fun g => {d : St g → Bool // Delta g d})
      (P := fun g => {c : Pc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g.1 + 1)))
      (Record := fun g => Fin (g.1 + 1)) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Nat × Nat) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Nat × Nat) (D := fun g => {d : St g → Bool // Delta g d})
      (P := fun g => {c : Pc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g.1 + 1)))
      (Record := fun g => Fin (g.1 + 1)) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (follows g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (follows g) (Delta g) (hr g) t) s))
      wholeRes calibration cap (actualJoint hr) ∧
    APFB07a.A2Selection (Interface := Iface)
      (Configuration := fun k => {c : Pc k.1 // c ∈ protocols k.1})
      (fun k p => APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
        (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p)
      (fun k p => APFB07a.protocolBill (wholeRes k.1) (calibration k.1) p)
      (fun k => pOf k.1 (marksAt k.1 k.2)) ∧
    APFB07b.BWUniqueMinimum (Interface := Iface)
      (Configuration := fun k => Finset (Fin (k.1.1 + 1)))
      (fun k K => ∃ p : {c : Pc k.1 // c ∈ protocols k.1},
        APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
          (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p ∧ kept k.1 p = K)
      (fun _ K => (K.card : ℝ))

end APFMark.Listed
