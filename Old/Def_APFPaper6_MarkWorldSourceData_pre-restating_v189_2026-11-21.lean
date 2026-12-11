/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_MarkWorldSourceData
title: The source data of the place with three marks, for the eight declared forms: its distinctions, its protocols, what a protocol maintains, the occupant's alignment, and the eight forms said of it
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The pull-back seat's Thm_APFB06_two_sided_world_meets_the_forms_and_the_scoped_reading
 (pass 134, not bundled), read on the build machine: this file follows the source data it supplies for
 its two-sided world (the distinctions as the records of a context's own mark, the protocols as the
 words that keep records of that mark only, the alignment placed where a making leaves the occupant, the
 joint class set to the extensional one, and the statement of the eight forms with B01 said in each
 context). Nothing of that file is imported. The declared forms are the ledger's own:
 Def_APF_B01_DeclaredInput, Def_APF_B02_DeclaredInput, Def_APF_B03_DeclaredInput_r2,
 Def_APF_B04_DeclaredInput, Def_APF_B05_DeclaredInput_r2, Def_APF_B06_DeclaredInput,
 Def_APF_B07a_DeclaredInput, Def_APF_B07b_DeclaredInput, with Def_APFB06_ExtensionalJoint and
 Def_APFB06_PhysicalDomain.
status: SUPPLIED. The data are chosen by this seat after the pull-back seat's pattern. Supplied: that the
 distinctions of a context are the two records of its own mark; that a protocol of a context is a word
 that keeps records of its own mark only; that a distinction needs its own record and nothing else; that
 the occupant sits where the making of the first side of the first mark leaves it and carries that
 distinction; that the joint class is the extensional one; that one configuration only is allowed at
 each interface, at a constant cost (so B07a and B07b are met with nothing to choose between).
statement: dOf, Delta, Dist, dd are the distinctions of a context. probe, recOf and fam give the record
 a distinction needs. protocols, Pr, readW, pOf are the protocols and the reading protocols. keptP,
 maint, suff, uses, wholeRes, fcost are the source data of the cost forms. occ, heldD, Respects, alignA,
 actualJoint, pKeep, pBoth are the occupant's alignment and two protocols. EightHold is the eight
 declared forms said of these data, B01 in each context.
note: A2 (B07a) is among the forms. Its formal fidelity is NOT CERTIFIED.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B05_DeclaredInput_r2
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Definitions.Def_APFB06_ExtensionalJoint
import Definitions.Def_APFB06_PhysicalDomain
import Mathlib.Data.Finset.Dedup

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The two distinctions of a context: the record of side `s` of its own mark reads true. -/
def dOf (g : Fin 3) (s : Bool) : St → Bool := fun x => x.1 (g, s)

/-- The distinction domain of each context: the two distinctions of its mark. -/
abbrev Delta : (g : Fin 3) → (St → Bool) → Prop := fun g d => d = dOf g true ∨ d = dOf g false

noncomputable instance instDecEqDomain (g : Fin 3) : DecidableEq {d : St → Bool // Delta g d} :=
  Classical.decEq _

abbrev Dist (g : Fin 3) : Type := {d : St → Bool // Delta g d}

/-- The distinction of side `s` of the mark of context `g`. -/
def dd (g : Fin 3) : Bool → Dist g
  | true => ⟨dOf g true, Or.inl rfl⟩
  | false => ⟨dOf g false, Or.inr rfl⟩

/-- A raw state on which, for each mark, the first record reads true and the second false. The side of
a distinction is read off it. -/
def probe : St := (fun r => r.2, ⟨0, 0, 0, 0⟩)

/-- The record a distinction needs: its own. -/
def recOf (g : Fin 3) (d : Dist g) : Rc := (g, d.val probe)

/-- The records a distinction needs. -/
def fam (g : Fin 3) (d : Dist g) : Finset Rc := {recOf g d}

/-- Protocols: the words of a context that keep records of its own mark only. -/
def protocols : (g : Fin 3) → Set (WordFrom Fr g) := fun g =>
  {w | ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag g w.2, r.1 = g}

abbrev Pr (g : Fin 3) : Type := {p : WordFrom Fr g // p ∈ protocols g}

/-- The word of reading fragments for the listed sides of a context's own mark. -/
def readW (g : Fin 3) : List Bool → Word Fr g g
  | [] => Word.nil g
  | s :: l => Word.cons (Fr.rd g s) (readW g l)

/-- The protocol that reads the listed sides of the context's own mark. -/
def pOf (g : Fin 3) (l : List Bool) : Pr g :=
  ⟨⟨g, readW g l⟩, by
    have key : ∀ l : List Bool,
        ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag g (readW g l), r.1 = g := by
      intro l
      induction l with
      | nil =>
        intro r hr
        exact absurd hr (Finset.notMem_empty r)
      | cons s l ih =>
        intro r hr
        have hr' : r ∈ ({(g, s)} : Finset Rc) ∪
            keptByFragments (Rec := fun _ => Rc) keptFrag g (readW g l) := hr
        rcases Finset.mem_union.mp hr' with h | h
        · rw [Finset.mem_singleton.mp h]
        · exact ih r h
    exact key l⟩

/-- What a protocol keeps: the records its fragments keep. -/
def keptP (g : Fin 3) (p : Pr g) : Finset Rc :=
  keptByFragments (Rec := fun _ => Rc) keptFrag g p.val.2

def maint (g : Fin 3) (p : {p : WordFrom Fr g // p ∈ protocols g}) : Set Rc :=
  ↑(keptByFragments (Rec := fun _ => Rc) keptFrag g p.val.2)

def suff (g : Fin 3) (_ : {p : WordFrom Fr g // p ∈ protocols g}) (s : Set Rc)
    (d : {d : St → Bool // Delta g d}) : Prop := recOf g d ∈ s

def uses (g : Fin 3) (_ : {p : WordFrom Fr g // p ∈ protocols g})
    (_ : {d : St → Bool // Delta g d}) (_ : Set Rc) : Prop := True

def wholeRes (g : Fin 3) (p : {p : WordFrom Fr g // p ∈ protocols g}) : Res g :=
  resource g p.val

/-- The family cost of the ledger on this world, in context `g`. -/
noncomputable abbrev fcost (g : Fin 3) (S : Finset (Dist g)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes g) (calibration g) (maint g) (suff g) (uses g) S

/-- Where the occupant is placed: the first record of the first mark reads true, nothing else is
recorded, and the number held is wholly on the first heading. It is a state the making of the first
side of the first mark leaves. -/
def occ : St := (fun r => decide (r = ((0 : Fin 3), true)), ⟨1, 0, 0, 0⟩)

noncomputable def heldD : Finset (Dist 0) := {dd 0 true}

/-- That each distinction of each context is fixed by what can follow. -/
abbrev Respects : Prop :=
  ∀ (g : Fin 3) (d : {d : St → Bool // Delta g d}) (x y : St),
    InClass g x = InClass g y → d.val x = d.val y

/-- The occupant's alignment, in the first context: it sits at `occ` and carries the distinction of the
first side. -/
noncomputable def alignA (hr : Respects) : APFB06.OriginalAlignment (InClass 0)
    (APFB06.physicalDomain (InClass 0) (Delta 0) (hr 0)) where
  carrier := APFB01.physicalClass (InClass 0) occ
  carried := heldD.map (APFB06.taskEquiv (InClass 0) (Delta 0) (hr 0)).symm.toEmbedding
  active := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    rw [Finset.mem_singleton.mp hd]
    rfl

def actualJoint (hr : Respects) : Set (Sigma fun g =>
    APFB06.OriginalAlignment (InClass g) (APFB06.physicalDomain (InClass g) (Delta g) (hr g))) :=
  {⟨0, alignA hr⟩}

/-- The protocol that keeps the first record of the first mark: its reading fragment. -/
def pKeep : Pr 0 := pOf 0 [true]

/-- The protocol that keeps both records of the context's own mark. -/
def pBoth (g : Fin 3) : Pr g := pOf g [true, false]

/-- The eight declared forms on the supplied data. B01 is stated in each context. -/
def EightHold (hr : Respects) : Prop :=
  (∀ g : Fin 3, APF_B01_DeclaredInput (InClass g)
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))) ∧
    APFB02.B02SourceMeaning (Context := Fin 3) (X := fun _ => St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := fun _ => Rc)
      InClass Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Fin 3) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Fin 3) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Fin 3) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 InClass
      (fun g => APFB06.physicalDomain (InClass g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (InClass g) (Delta g) (hr g) t) s))
      wholeRes calibration cap (actualJoint hr) ∧
    APFB07a.A2Selection (Interface := Fin 3)
      (Configuration := fun g => APFB01.PhysicalState (InClass g))
      (fun g s => s = APFB01.physicalClass (InClass g) occ) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClass g) occ) ∧
    APFB07b.BWUniqueMinimum (Interface := Fin 3)
      (Configuration := fun g => APFB01.PhysicalState (InClass g))
      (fun g s => s = APFB01.physicalClass (InClass g) occ) (fun _ _ => (1 : ℝ))

end APFPaper6.MarkWorld
