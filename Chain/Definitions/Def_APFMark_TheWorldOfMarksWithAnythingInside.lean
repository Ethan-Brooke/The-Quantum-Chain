/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheWorldOfMarksWithAnythingInside
title: The world of marks with anything inside: a context has cells, one place for each listed cell, and for each place an expression in the cells for what is drawn inside it; the side of a place is marked when its own cell is marked or what is inside reads marked; and every combination of sides is held. The data on which the declared forms are checked, and two contexts
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 08:11 Pacific time ("Yes, let’s continue to build this out -
 save it all to Google Drive."). This seat's reply on its pass 202 said what it would do next ("Next I
 would join the two: one world with a list where a place can sit inside another's mark and can read
 itself, with the forms checked there.") and closed with a question about the bundle; the author
 answered "Yes" at 08:28. That "Yes" answers the question about the bundle. This pass is taken on the
 words of 08:11. A direction. No ruling.
 CONSULTED FIRST. Def_APFMark_TheWorldWithAList (this seat's, pass 201), whose states, processes and
 protocols this file uses as they are. Def_LawsOfForm_Algebra (the archive's): Expr and eval.
 Thm_APFMark_a_distinction_drawn_inside_anothers_mark_... (pass 202). FOUNDATION_INPUTS revision
 2026-11-20.2, B02's second sentence: "Every combination of sides of every finite family of
 distinctions is held by some potential state."
status: SUPPLIED. Every item is supplied data of a world and a TYPING CHOICE of this seat; none is
 ruled. Supplied in particular: that what is drawn inside a place is an expression in the cells; that
 a place has a cell of its own where its protocol keeps its mark; that a distinction needs the record
 of its own place and no other. That every combination of sides is held is a FIELD of a context here:
 it is asked of the data and is not proved of all contents.
statement: definitions only, and no claim.
contents: cellReads, sideAt, Ctx, St, Pc, follows, protocols, Pr, pOf, marksAt, kept, maint, Res,
 wholeRes, calibration, cap, Delta, Dist, dd, placeOf, suff, uses, fcost, Respects, heldOf, stateOf,
 alignOf, actualJoint, Iface, TheFormsHold, runPr, flat, plain, nested, bareContent.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFMark_TheWorldWithAList
import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-- What the cells of a state read, as an assignment for the archive's evaluation. A variable below the
number of listed cells is that listed cell; above it, a cell off the list. -/
def cellReads (dims : Nat × Nat) (z : APFMark.Listed.St dims) : Nat → Bool :=
  fun n => if h : n < dims.1 + 1 then value (z.1 ⟨n, h⟩)
    else if h' : n - (dims.1 + 1) < dims.2 + 1 then value (z.2 ⟨n - (dims.1 + 1), h'⟩) else false

/-- The side of a place at a state: marked when its own cell is marked, or when what is drawn inside it
reads marked. -/
def sideAt (dims : Nat × Nat) (content : Fin (dims.1 + 1) → Expr) (i : Fin (dims.1 + 1))
    (z : APFMark.Listed.St dims) : Bool :=
  value (z.1 i) || eval (cellReads dims z) (content i)

/-- A context: listed cells and cells off the list; one place for each listed cell; for each place an
expression in the cells for what is drawn inside it; and every combination of sides held by some
state. -/
structure Ctx where
  dims : Nat × Nat
  content : Fin (dims.1 + 1) → Expr
  free : ∀ v : Fin (dims.1 + 1) → Bool,
    ∃ z : APFMark.Listed.St dims, ∀ i, sideAt dims content i z = v i

/-- A state: an arrangement at each cell. -/
abbrev St (g : Ctx) : Type := APFMark.Listed.St g.dims

/-- A process: an arrangement with one place left open, at each cell. -/
abbrev Pc (g : Ctx) : Type := APFMark.Listed.Pc g.dims

/-- What can follow a state, as in the world with a list. -/
abbrev follows : (g : Ctx) → St g → Pc g → Prop := fun g => APFMark.Listed.follows g.dims

/-- Protocols, as in the world with a list: an arrangement set beside each listed cell, nothing off the
list. -/
abbrev protocols : (g : Ctx) → Set (Pc g) := fun g => APFMark.Listed.protocols g.dims

abbrev Pr (g : Ctx) : Type := {c : Pc g // c ∈ protocols g}

abbrev pOf (g : Ctx) (a : Row g.dims.1) : Pr g := APFMark.Listed.pOf g.dims a

abbrev marksAt (g : Ctx) (T : Finset (Fin (g.dims.1 + 1))) : Row g.dims.1 :=
  APFMark.Listed.marksAt g.dims T

/-- What a protocol keeps: the record of each place at whose own cell it leaves a mark when given
nothing. -/
abbrev kept (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Finset (Fin (g.dims.1 + 1)) :=
  APFMark.Listed.kept g.dims p

abbrev maint (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Set (Fin (g.dims.1 + 1)) :=
  APFMark.Listed.maint g.dims p

abbrev Res : Ctx → Type := fun g => Finset (Fin (g.dims.1 + 1))

abbrev wholeRes (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) : Res g :=
  APFMark.Listed.wholeRes g.dims p

abbrev calibration : (g : Ctx) → Res g → NNReal := fun g => APFMark.Listed.calibration g.dims

/-- The capacity of a context: the number of its places. -/
abbrev cap : Ctx → NNReal := fun g => APFMark.Listed.cap g.dims

/-- The distinction domain: one distinction for each place, its side. -/
abbrev Delta : (g : Ctx) → (St g → Bool) → Prop :=
  fun g d => ∃ i : Fin (g.dims.1 + 1), d = sideAt g.dims g.content i

abbrev Dist (g : Ctx) : Type := {d : St g → Bool // Delta g d}

noncomputable instance instDecEqDist (g : Ctx) : DecidableEq {d : St g → Bool // Delta g d} :=
  Classical.decEq _

/-- The distinction of a place. -/
def dd (g : Ctx) (i : Fin (g.dims.1 + 1)) : Dist g := ⟨sideAt g.dims g.content i, i, rfl⟩

/-- The place of a distinction. -/
noncomputable def placeOf (g : Ctx) (d : {d : St g → Bool // Delta g d}) : Fin (g.dims.1 + 1) :=
  Classical.choose d.property

/-- A distinction needs the record of its own place. -/
def suff (g : Ctx) (_ : {c : Pc g // c ∈ protocols g}) (s : Set (Fin (g.dims.1 + 1)))
    (d : {d : St g → Bool // Delta g d}) : Prop := placeOf g d ∈ s

def uses (g : Ctx) (_ : {c : Pc g // c ∈ protocols g})
    (_ : {d : St g → Bool // Delta g d}) (_ : Set (Fin (g.dims.1 + 1))) : Prop := True

/-- The family cost of the ledger on this world. -/
noncomputable abbrev fcost (g : Ctx) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Ctx) (d : {d : St g → Bool // Delta g d}) (x y : St g),
    follows g x = follows g y → d.val x = d.val y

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

/-- A protocol run on a state. -/
def runPr (g : Ctx) (p : {c : Pc g // c ∈ protocols g}) (z : St g) : St g :=
  (fun i => fill (p.val.1 i) (z.1 i), fun j => fill (p.val.2 j) (z.2 j))

/-- The context with nothing drawn inside any place: a context of the world with a list. -/
def flat (dims : Nat × Nat) : Ctx where
  dims := dims
  content := fun _ => Expr.blank
  free := fun v =>
    ⟨((fun i => normal (v i), fun _ => marked) : APFMark.Listed.St dims), fun i => by
      show (value (normal (v i)) || false) = v i
      cases v i <;> rfl⟩

/-- Two places with nothing drawn inside either, and one cell off the list: a context of the world
with a list. -/
def plain : Ctx where
  dims := (1, 0)
  content := fun _ => Expr.blank
  free := fun v =>
    ⟨((fun i => normal (v i), fun _ => marked) : APFMark.Listed.St (1, 0)), fun i => by
      show (value (normal (v i)) || false) = v i
      cases v i <;> rfl⟩

/-- Two places, the first drawn inside the mark of the second. Cells 0 and 1 are the places' own; cells
2 and 3 are off the list. The first place has cell 2 inside it. The second has, inside a mark, the
first place's own cell, cell 2 and cell 3. -/
def nested : Ctx where
  dims := (1, 1)
  content := fun i => Fin.cases (motive := fun _ => Expr) (Expr.var 2)
    (fun _ => Expr.cross (Expr.beside (Expr.beside (Expr.var 0) (Expr.var 2)) (Expr.var 3))) i
  free := fun v => by
    cases h0 : v 0 <;> cases h1 : v 1
    · exact ⟨((fun _ => Form.blank,
        fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
          APFMark.Listed.St (1, 1)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩
    · exact ⟨((fun i => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) i,
        fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
          APFMark.Listed.St (1, 1)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩
    · exact ⟨((fun i => Fin.cases (motive := fun _ => Form) marked (fun _ => Form.blank) i,
        fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
          APFMark.Listed.St (1, 1)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩
    · exact ⟨((fun _ => marked,
        fun j => Fin.cases (motive := fun _ => Form) Form.blank (fun _ => marked) j) :
          APFMark.Listed.St (1, 1)), fun i => by
        fin_cases i
        · exact h0.symm
        · exact h1.symm⟩

/-- What is inside two places when the first place's own cell is drawn inside the mark of the second
and nothing else is there. It is NOT the content of a context: see the theorem file. -/
def bareContent : Fin (((1, 0) : Nat × Nat).1 + 1) → Expr :=
  fun i => Fin.cases (motive := fun _ => Expr) Expr.blank (fun _ => Expr.cross (Expr.var 0)) i

end APFMark.Inside
