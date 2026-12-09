/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_TheLinkChargeAFamilyHoldingItsMembersJointlyPaysForTheLinksRecordAndA2AndBWUnderIt
title: The link charge: a family that holds its members jointly pays for the link's record beyond its members' own, and A2 and BW over target families under that price; with a test world of a tied pair at one place and a side at another
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 18:41 Pacific, "Yes, proceed", taking option 2 of this seat's reply
 sent after his question of 18:26: a family that holds its members jointly pays for that link's record, on top of its members' own. Paper 0
 v6.2.56 (pinned), line 3662 (C4): "The interface cost ... is the substrate's separate charge for holding distinctions
 in correlated joint alignment beyond the sum of their individual costs." The definition node
 APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection, whose forms
 are restated here with the link charge added to the price.
status: SUPPLIED. Names only, and one test world. The link charge is supplied as a function on families; which families
 hold their members jointly, and how many link records that takes, is the world's to say. In the test world every
 distinction costs 1, and a family that holds both ways of the pair at the first place pays 1 more, for the tie. That
 world is this seat's and is not the world of record.
statement: in words.
 1. LinkedInterface: an interface with a link charge on families.
 2. linkedCost: the members' costs and the link charge.
 3. InCapacityL, AdmissibleL, IsCheapestL, A2Linked: as in the forms of pass 285, priced by linkedCost.
 4. IsSymmetryL: a symmetry of the interface that also keeps the link charge.
 5. ControlledSelectionL, NotEveryEqualSizeTieL, BWLinked: BW (b), BW (a) and BW, priced by linkedCost.
 6. tiedPair: the test interface: three distinctions, 0 and 1 the two ways' sides at the first place, 2 a side at
    another place; each costs 1; the floor 1, the capacity 3; a family holding 0 and 1 pays 1 for the tie.
 7. tiedPairNoLink: the same with no link charge.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection

set_option autoImplicit false

namespace APFB07Target

/-- 1. An interface with a link charge. -/
structure LinkedInterface (Cost : Type) extends Interface Cost where
  link : Finset Dist → Cost

variable {Cost : Type} [AddCommMonoid Cost] [LE Cost]

/-- 2. The members' costs and the link charge. -/
def linkedCost (I : LinkedInterface Cost) (F : Finset I.Dist) : Cost := cost I.toInterface F + I.link F

/-- 3. Floor and capacity, priced with the link charge. -/
def InCapacityL (I : LinkedInterface Cost) (F : Finset I.Dist) : Prop :=
  (∀ d ∈ F, I.floor ≤ I.eps d) ∧ linkedCost I F ≤ I.cap

/-- 3. Admissible, priced with the link charge. -/
def AdmissibleL (I : LinkedInterface Cost) (F : Finset I.Dist) : Prop :=
  SettlesExactly I.toInterface F ∧ InCapacityL I F

/-- 3. A cheapest family, priced with the link charge. -/
def IsCheapestL (I : LinkedInterface Cost) (adm : Finset I.Dist → Prop) (F : Finset I.Dist) : Prop :=
  adm F ∧ ∀ G, adm G → linkedCost I F ≤ linkedCost I G

/-- 3. A2, priced with the link charge. -/
def A2Linked {ι : Type} (I : ι → LinkedInterface Cost) (realized : (i : ι) → Finset (I i).Dist) : Prop :=
  ∀ i, (∃ F, AdmissibleL (I i) F) → IsCheapestL (I i) (AdmissibleL (I i)) (realized i)

/-- 4. A symmetry that also keeps the link charge. -/
def IsSymmetryL (I : LinkedInterface Cost) (σ : I.Dist ≃ I.Dist) : Prop :=
  IsSymmetry I.toInterface σ ∧ ∀ F, I.link (F.map σ.toEmbedding) = I.link F

/-- 5. BW (b), priced with the link charge. -/
def ControlledSelectionL (I : LinkedInterface Cost) (adm : Finset I.Dist → Prop) : Prop :=
  (∃ F, adm F) → ∃ M : Finset (Finset I.Dist), M.Nonempty ∧
    (∀ F, F ∈ M ↔ IsCheapestL I adm F) ∧
      ∀ F ∈ M, ∀ G ∈ M, ∃ σ : I.Dist ≃ I.Dist, IsSymmetryL I σ ∧ F.map σ.toEmbedding = G

/-- 5. BW (a), priced with the link charge. -/
def NotEveryEqualSizeTieL {ι : Type} (I : ι → LinkedInterface Cost) : Prop :=
  ∃ i, ∃ F G : Finset (I i).Dist, InCapacityL (I i) F ∧ InCapacityL (I i) G ∧ F.card = G.card ∧
    linkedCost (I i) F ≠ linkedCost (I i) G

/-- 5. BW, priced with the link charge. -/
def BWLinked {ι : Type} (I : ι → LinkedInterface Cost) : Prop :=
  NotEveryEqualSizeTieL I ∧ ∀ i, ControlledSelectionL (I i) (AdmissibleL (I i))

/-- 6. The test interface: a tied pair at one place and a side at another. -/
abbrev tiedPair : LinkedInterface ℕ where
  State := Bool × Bool × Bool
  Dist := Fin 3
  read := fun d s => if d = 0 then s.1 else if d = 1 then s.2.1 else s.2.2
  eps := fun _ => 1
  floor := 1
  cap := 3
  Target := Bool × Bool × Bool
  target := id
  link := fun F => if ({0, 1} : Finset (Fin 3)) ⊆ F then 1 else 0

/-- 7. The same interface with no link charge. -/
abbrev tiedPairNoLink : LinkedInterface ℕ where
  State := Bool × Bool × Bool
  Dist := Fin 3
  read := fun d s => if d = 0 then s.1 else if d = 1 then s.2.1 else s.2.2
  eps := fun _ => 1
  floor := 1
  cap := 3
  Target := Bool × Bool × Bool
  target := id
  link := fun _ => 0

end APFB07Target
