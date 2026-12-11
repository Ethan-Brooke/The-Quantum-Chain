/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TiedGridEightForms
title: For the world with the tie: the word and protocol that read a list of records, the records a distinction needs, the family cost, and the statement that the eight declared forms hold on the supplied data
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_MarkWorldSourceData (pass 86), in full, and
 Def_APFPaper6_TwoWaysEightForms (this pass), which this file follows. This seat's
 Def_APFPaper6_TiedGridSourceData (pass 99). The declared-form definition files of the eight inputs
 are imported; the bindings are copied from pass 86.
status: SUPPLIED DATA and one statement, for a consistency world. Nothing here is derived. The
 world's making of the mark of the pair is itself supplied and NOT RULED. THE BINDINGS OF B07a AND
 B07b ARE THIN, as in pass 86: at each interface the one admissible configuration is the occupant's
 physical object, at cost one. They are not the source's.
statement: the definitions rdW, pOfList, fam, fcost and EightHold. EightHold is said for a capacity,
 a proof that the distinctions respect what can follow at that capacity, and a place of the tie: B01
 in each context; B02 at the world's distinctions, protocols and records; B03 and B05 at the family
 cost of the ledger, with every distinction tested, the given capacity and the floor one; B04 at the
 capacity; B06 at the physical domain and the extensional joint class, with the occupant a pair tied
 at the place; B07a and B07b at the thin binding.
not claimed: that the world is the physical one; that there is a making of the mark of the pair. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived.
-/
import Definitions.Def_APFPaper6_TiedGridSourceData
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B05_DeclaredInput_r2
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput
import Mathlib.Data.Finset.Dedup

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TiedGrid

/-- The word that reads the listed records. -/
def rdW (c : Ctx) : List Dn → Word Fr c c
  | [] => Word.nil c
  | d :: l => Word.cons (rdFr c d) (rdW c l)

/-- The protocol that reads the listed records. -/
def pOfList (c : Ctx) (l : List Dn) : Pr c :=
  ⟨⟨c, rdW c l⟩, by
    have key : ∀ l : List Dn,
        ∀ r ∈ keptByFragments (Rec := fun _ => Rc) keptFrag c (rdW c l),
          ∃ d : Dn, r = recOfDn c d := by
      intro l
      induction l with
      | nil =>
        intro r hr
        exact absurd hr (Finset.notMem_empty r)
      | cons d l ih =>
        intro r hr
        have hr' : r ∈ kf (rdFr c d) ∪
            keptByFragments (Rec := fun _ => Rc) keptFrag c (rdW c l) := hr
        rcases Finset.mem_union.mp hr' with h | h
        · cases d with
          | inl d => exact ⟨Sum.inl d, Finset.mem_singleton.mp h⟩
          | inr d => exact ⟨Sum.inr d, Finset.mem_singleton.mp h⟩
        · exact ih r h
    exact key l⟩

/-- The records a distinction needs. -/
noncomputable def fam (c : Ctx) (D : Dist c) : Finset Rc := {recOfD c D}

/-- The family cost of the ledger on this world, in context `c`. -/
noncomputable abbrev fcost (c : Ctx) (S : Finset (Dist c)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes c) (calibration c) (maint c) (suff c) (uses c) S

/-- The eight declared forms on the supplied data, for a capacity and a place of the tie. B01 is
stated in each context. -/
def EightHold (C : NNReal) (hr : Respects C) (p0 : V3) : Prop :=
  (∀ g : Ctx, APF_B01_DeclaredInput (InClass C g)
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass C g) x))
      (fun (f : APFB01.PhysicalState (InClass C g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass C g) x))) ∧
    APFB02.B02SourceMeaning (Context := Ctx) (X := fun _ => St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := fun _ => Rc)
      (InClass C) Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Ctx) (fun g => ((cap C g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Ctx) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 (InClass C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t) s))
      wholeRes calibration (cap C) (actualJoint C hr p0) ∧
    APFB07a.A2Selection (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass C g))
      (fun g s => s = APFB01.physicalClass (InClass C g) (occ p0)) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClass C g) (occ p0)) ∧
    APFB07b.BWUniqueMinimum (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass C g))
      (fun g s => s = APFB01.physicalClass (InClass C g) (occ p0)) (fun _ _ => (1 : ℝ))

end APFPaper6.TiedGrid
