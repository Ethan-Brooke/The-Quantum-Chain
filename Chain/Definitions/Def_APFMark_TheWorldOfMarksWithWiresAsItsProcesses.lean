/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldOfMarksWithWiresAsItsProcesses
title: The world of marks with anything inside, with wires as its processes: what can follow a state is every wire whose drawing leaves every cell marked, and a protocol is the wire of a row
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 13:35 Pacific time: "do it now", to this seat's "Next: build Sib's
 file, then make wires processes of the world and rerun the forms, then put two modulators in one context."
 A direction. No ruling. Target T1 of THE ONE PLAN, first step.
status: SUPPLIED data. The contexts, states, sides, distinctions, capacity and bill are those of
 Def_APFMark_TheWorldOfMarksWithAnythingInside. NEW AND SUPPLIED HERE: a process is a wire (pass 204); a
 wire can follow a state when its drawing leaves every cell marked; a protocol is the wire of a row; what
 a protocol keeps is read off its drawing on the blank state. `uses` is `True`. The text from heldOf to
 TheFormsHold is that definition file's, carried by a script, so the declared forms are asked of this
 world word for word as they were asked of that one. No declared input is consumed.
statement: Pc, follows, protocols, pOf, kept, maint, wholeRes, suff, uses, fcost, Respects, heldOf, stateOf,
 alignOf, actualJoint, TheFormsHold, probeListed, probeOffList; and names of the earlier world carried by
 abbreviation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside

set_option autoImplicit false
namespace APFMark.Wired

open LawsOfForm
open APFMark.Places (Row)

abbrev Ctx : Type := APFMark.Inside.Ctx
abbrev St (g : Ctx) : Type := APFMark.Inside.St g
/-- A process: a wire. -/
abbrev Pc (g : Ctx) : Type := APFMark.Inside.Wire g.dims
/-- What can follow a state: a wire is in its profile when its drawing leaves every cell marked, on the
list and off it. -/
def follows : (g : Ctx) → St g → Pc g → Prop := fun g z w =>
  (∀ i, value ((APFMark.Inside.runWire g.dims w z).1 i) = true) ∧
    ∀ j, value ((APFMark.Inside.runWire g.dims w z).2 j) = true
/-- Protocols: the wires of rows. -/
def protocols : (g : Ctx) → Set (Pc g) :=
  fun g => {w | ∃ a : Row g.dims.1, w = APFMark.Inside.prWire g.dims a}
abbrev Pr (g : Ctx) : Type := {c : Pc g // c ∈ protocols g}
def pOf (g : Ctx) (a : Row g.dims.1) : Pr g := ⟨APFMark.Inside.prWire g.dims a, a, rfl⟩
abbrev marksAt (g : Ctx) (T : Finset (Fin (g.dims.1 + 1))) : Row g.dims.1 :=
  APFMark.Inside.marksAt g T
/-- What a protocol keeps: the record of each place at whose own cell its drawing leaves a mark when
given nothing. -/
def kept (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Finset (Fin (g.dims.1 + 1)) :=
  Finset.univ.filter (fun i => value ((APFMark.Inside.runWire g.dims p.val
    ((fun _ => Form.blank, fun _ => Form.blank) : St g)).1 i) = true)
def maint (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Set (Fin (g.dims.1 + 1)) :=
  ↑(kept g p)
abbrev Res : Ctx → Type := fun g => Finset (Fin (g.dims.1 + 1))
def wholeRes (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Res g := kept g p
abbrev calibration : (g : Ctx) → Res g → NNReal := fun g => APFMark.Inside.calibration g
abbrev cap : Ctx → NNReal := fun g => APFMark.Inside.cap g
abbrev sideAt (dims : Nat × Nat) (content : Fin (dims.1 + 1) → Expr) (i : Fin (dims.1 + 1))
    (z : APFMark.Listed.St dims) : Bool := APFMark.Inside.sideAt dims content i z
abbrev Delta : (g : Ctx) → (St g → Bool) → Prop := fun g => APFMark.Inside.Delta g
abbrev Dist (g : Ctx) : Type := {d : St g → Bool // Delta g d}
abbrev dd (g : Ctx) (i : Fin (g.dims.1 + 1)) : Dist g := APFMark.Inside.dd g i
noncomputable abbrev placeOf (g : Ctx) (d : {d : St g → Bool // Delta g d}) : Fin (g.dims.1 + 1) :=
  APFMark.Inside.placeOf g d
def suff (g : Ctx) (_ : {c : Pc g // c ∈ protocols g}) (s : Set (Fin (g.dims.1 + 1)))
    (d : {d : St g → Bool // Delta g d}) : Prop := placeOf g d ∈ s
def uses (g : Ctx) (_ : {c : Pc g // c ∈ protocols g})
    (_ : {d : St g → Bool // Delta g d}) (_ : Set (Fin (g.dims.1 + 1))) : Prop := True
noncomputable abbrev fcost (g : Ctx) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S
abbrev Respects : Prop :=
  ∀ (g : Ctx) (d : {d : St g → Bool // Delta g d}) (x y : St g),
    follows g x = follows g y → d.val x = d.val y
abbrev plain : Ctx := APFMark.Inside.plain

/-- The distinctions of the places of a set. -/
noncomputable def heldOf (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))) : Finset (Dist g) :=
  H.image (dd g)

/-- A state at which exactly the places of a set read marked. One exists because every combination of
sides is held. -/
noncomputable def stateOf (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))) : St g :=
  Classical.choose (g.free (fun i => decide (i ∈ H)))

/-- The occupant's alignment at an interface: it sits at a state where exactly the places of `H` read
marked, and carries their distinctions. -/
noncomputable def alignOf (hr : Respects) (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))) :
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g)) where
  carrier := APFB01.physicalClass (follows g) (stateOf g H)
  carried := (heldOf g H).map (APFB06.taskEquiv (follows g) (Delta g) (hr g)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have h := Classical.choose_spec (g.free (fun i => decide (i ∈ H))) i
    exact h.trans (decide_eq_true hi)

/-- The alignments: one for each context and each set of its places. -/
def actualJoint (hr : Respects) : Set (Sigma fun g : Ctx =>
    APFB06.OriginalAlignment (follows g) (APFB06.physicalDomain (follows g) (Delta g) (hr g))) :=
  {o | ∃ (g : Ctx) (H : Finset (Fin (g.dims.1 + 1))), o = ⟨g, alignOf hr g H⟩}

/-- An interface: a context together with the set of its places whose distinctions the occupant carries
there. -/
abbrev Iface : Type := Sigma fun g : Ctx => Finset (Fin (g.dims.1 + 1))

/-- The declared forms on the supplied data, as at passes 197 and 201. -/
def TheFormsHold (hr : Respects) : Prop :=
  (∀ g : Ctx, APF_B01_DeclaredInput (follows g)
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))
      (fun (f : APFB01.PhysicalState (follows g) → Prop) (x : St g) =>
        f (APFB01.physicalClass (follows g) x))) ∧
    APFB02.B02SourceMeaning_r2 (Context := Ctx) (X := fun g => St g) (Q := fun g => Pc g)
      (P := fun g => {c : Pc g // c ∈ protocols g}) (Record := fun g => Fin (g.dims.1 + 1))
      follows Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {d : St g → Bool // Delta g d})
      (P := fun g => {c : Pc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g.dims.1 + 1)))
      (Record := fun g => Fin (g.dims.1 + 1)) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Ctx) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Ctx) (D := fun g => {d : St g → Bool // Delta g d})
      (P := fun g => {c : Pc g // c ∈ protocols g}) (R := fun g => Finset (Fin (g.dims.1 + 1)))
      (Record := fun g => Fin (g.dims.1 + 1)) wholeRes calibration maint suff uses (fun _ _ => True)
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
      (Configuration := fun k => Finset (Fin (k.1.dims.1 + 1)))
      (fun k K => ∃ p : {c : Pc k.1 // c ∈ protocols k.1},
        APFB07a.protocolAdmissible (wholeRes k.1) (calibration k.1) (maint k.1)
          (suff k.1) (uses k.1) ((cap k.1 : NNReal) : ℝ) (heldOf k.1 k.2) p ∧ kept k.1 p = K)
      (fun _ K => (K.card : ℝ))

/-- The wire that reads one listed cell: it leaves that cell as given and marks every other. -/
def probeListed (g : Ctx) (i : Fin (g.dims.1 + 1)) : Pc g :=
  (fun k => if k = i then Expr.var i.val else Expr.cross Expr.blank, fun _ => Expr.cross Expr.blank)

/-- The wire that reads one cell off the list. -/
def probeOffList (g : Ctx) (j : Fin (g.dims.2 + 1)) : Pc g :=
  (fun _ => Expr.cross Expr.blank,
    fun l => if l = j then Expr.var (g.dims.1 + 1 + j.val) else Expr.cross Expr.blank)

end APFMark.Wired
