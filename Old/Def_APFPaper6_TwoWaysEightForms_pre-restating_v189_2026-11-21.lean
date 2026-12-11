/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TwoWaysEightForms
title: For two ways at a place: the way and side a distinction reads, the records a distinction needs, the family cost, and the statement that the eight declared forms hold on the supplied data
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Def_APFPaper6_MarkWorldSourceData (pass 86), in full: EightHold
 for the one-place world, which the statement here follows binding for binding. This seat's
 Def_APFPaper6_TwoWaysSourceData (pass 98). The declared-form definition files of the eight inputs
 are imported; their definitions were not read again in this pass, the bindings being copied from
 pass 86.
status: SUPPLIED DATA and one statement, for a consistency world. Nothing here is derived.
 THE BINDINGS OF B07a AND B07b ARE THIN, as in pass 86: at each interface the one admissible
 configuration is the occupant's physical object, at cost one. They are not the source's.
statement: the definitions keyOf, fam, fcost and EightHold. EightHold says: B01 in each context; B02
 at the world's distinctions, protocols and records; B03 and B05 at the family cost of the ledger,
 with every distinction tested, the capacity twelve and the floor one; B04 at the capacity; B06 at
 the physical domain and the extensional joint class; B07a and B07b at the thin binding.
not claimed: that the world is the physical one. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFPaper6_TwoWaysSourceData
import Definitions.Def_APF_B01_DeclaredInput
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B04_DeclaredInput
import Definitions.Def_APF_B05_DeclaredInput_r2
import Definitions.Def_APF_B07a_DeclaredInput
import Definitions.Def_APF_B07b_DeclaredInput

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- The way and the side a distinction reads, read off the two probes. -/
def keyOf (c : Ctx) (D : Dist c) : Bool × Bool := (D.val probeWay, D.val probeSide)

/-- The records a distinction needs. -/
def fam (c : Ctx) (D : Dist c) : Finset Rc := {recOfD c D}

/-- The family cost of the ledger on this world, in context `c`. -/
noncomputable abbrev fcost (c : Ctx) (S : Finset (Dist c)) : ℝ :=
  APFPaper1.Source.familyCost (wholeRes c) (calibration c) (maint c) (suff c) (uses c) S

/-- The eight declared forms on the supplied data. B01 is stated in each context. -/
def EightHold (hr : Respects) : Prop :=
  (∀ g : Ctx, APF_B01_DeclaredInput (InClass g)
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))
      (fun (f : APFB01.PhysicalState (InClass g) → Prop) (x : St) =>
        f (APFB01.physicalClass (InClass g) x))) ∧
    APFB02.B02SourceMeaning (Context := Ctx) (X := fun _ => St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := fun _ => Rc)
      InClass Delta maint suff uses ∧
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses ∧
    APFB04.B04FiniteCapacity (Context := Ctx) (fun g => ((cap g : NNReal) : ℝ)) ∧
    APFB05.MarginalFloor (Context := Ctx) (D := fun g => {d : St → Bool // Delta g d})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := fun _ => Finset Rc)
      (Record := fun _ => Rc) wholeRes calibration maint suff uses (fun _ _ => True)
      (fun g => ((cap g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) ∧
    APFB06.AmendedB06_20260914 InClass
      (fun g => APFB06.physicalDomain (InClass g) (Delta g) (hr g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (InClass g) (Delta g) (hr g) t) s))
      wholeRes calibration cap (actualJoint hr) ∧
    APFB07a.A2Selection (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass g))
      (fun g s => s = APFB01.physicalClass (InClass g) occ) (fun _ _ => (1 : ℝ))
      (fun g => APFB01.physicalClass (InClass g) occ) ∧
    APFB07b.BWUniqueMinimum (Interface := Ctx)
      (Configuration := fun g => APFB01.PhysicalState (InClass g))
      (fun g s => s = APFB01.physicalClass (InClass g) occ) (fun _ _ => (1 : ℝ))

end APFPaper6.TwoWays
