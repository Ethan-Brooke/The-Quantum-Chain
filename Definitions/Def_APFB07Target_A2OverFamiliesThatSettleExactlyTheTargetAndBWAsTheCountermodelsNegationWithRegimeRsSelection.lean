/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_A2OverFamiliesThatSettleExactlyTheTargetAndBWAsTheCountermodelsNegationWithRegimeRsSelection
title: A2 over the families of distinctions that settle exactly an interface's target, and BW as the exact negation of Paper 0's countermodel with Regime R's selection clause
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Paper 0 v6.2.56 (pinned): line 3421, "the realised configuration is the $\arg\min$ over
 the target-compatible admissible subset"; lines 3457 and 3474, the argmin over G of the sum of epsilon(d); line
 3337, BW's countermodel, "any two admissible configurations with the same number of distinctions tie in total
 cost", and "BW is the commitment that physics is not such a world"; line 3335, "generically" read as "the argmin is
 well-defined on the physically relevant admissible set"; R1 (line 4179) and R4 (line 4182, "either unique or labels
 a finite, well-controlled degeneracy"). The author, 2026-11-28 17:51 Pacific, "I agree, proceed as advised", on
 PROPOSAL_fixes_for_what_the_audit_of_2026-11-28_found_broken (calls A to D). The audit report of 2026-11-28.
status: SUPPLIED. Names for the proposed forms of B07a and B07b only. Nothing here is a world and nothing is derived.
 An interface is supplied as data: its states, its candidate distinctions and how each reads a state, their costs,
 the floor, the capacity, and a target, typed as a map on states whose values are what must be told apart. The cost
 type is any additive commutative monoid with an order relation, so the toy can be run in whole numbers and the
 ledger in reals. The admissible set in BW (a) is the floor and the capacity alone, as in the countermodel, without
 the target. That reading, and the typing of a target as a map on states, are this seat's.
statement: in words.
 1. cost I F: the sum of the costs of the members of the family F.
 2. SettlesExactly I F: any two states are read alike by every member of F exactly when the target does not tell
    them apart. (Call A: settling the target and nothing finer.) Settles I F: read alike implies not told apart by
    the target, the loose reading, kept for comparison.
 3. InCapacity I F: every member meets the floor and the cost of F is at most the capacity.
 4. Admissible I F: F settles exactly the target and is in capacity. AdmissibleLoosely: the same with Settles.
 5. IsCheapestAmong I adm F: F meets adm and costs no more than any family that meets adm.
 6. A2OverTargetFamilies I realized: at every interface where some family is admissible, the realized family is a
    cheapest admissible one. Nothing is said where no family is admissible.
 7. IsSymmetry I σ: σ relabels the distinctions, keeps every cost, and with some relabelling of the states keeps
    every reading and which states the target tells apart.
 8. ControlledSelection I adm (BW (b), R4): where some family meets adm, the cheapest ones form a finite nonempty set
    any two members of which are carried one onto the other by a symmetry.
 9. NotEveryEqualSizeTie I (BW (a)): at some interface two families in capacity with the same number of members
    cost differently. This is the negation of the countermodel's tie.
 10. BWOverTargetFamilies I: BW (a), and BW (b) at every interface for the admissible families.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace APFB07Target

/-- The data of one interface. -/
structure Interface (Cost : Type) where
  State : Type
  Dist : Type
  read : Dist → State → Bool
  eps : Dist → Cost
  floor : Cost
  cap : Cost
  Target : Type
  target : State → Target

variable {Cost : Type} [AddCommMonoid Cost] [LE Cost]

/-- 1. The cost of a family. -/
def cost (I : Interface Cost) (F : Finset I.Dist) : Cost := ∑ d ∈ F, I.eps d

/-- Two states read alike by every member of a family. -/
def SameReadings (I : Interface Cost) (F : Finset I.Dist) (s t : I.State) : Prop :=
  ∀ d ∈ F, I.read d s = I.read d t

/-- 2. The family settles exactly the target. -/
def SettlesExactly (I : Interface Cost) (F : Finset I.Dist) : Prop :=
  ∀ s t : I.State, SameReadings I F s t ↔ I.target s = I.target t

/-- 2'. The loose reading. -/
def Settles (I : Interface Cost) (F : Finset I.Dist) : Prop :=
  ∀ s t : I.State, SameReadings I F s t → I.target s = I.target t

/-- 3. Floor and capacity. -/
def InCapacity (I : Interface Cost) (F : Finset I.Dist) : Prop :=
  (∀ d ∈ F, I.floor ≤ I.eps d) ∧ cost I F ≤ I.cap

/-- 4. Admissible: settles exactly the target, in capacity. -/
def Admissible (I : Interface Cost) (F : Finset I.Dist) : Prop :=
  SettlesExactly I F ∧ InCapacity I F

/-- 4'. Admissible on the loose reading. -/
def AdmissibleLoosely (I : Interface Cost) (F : Finset I.Dist) : Prop :=
  Settles I F ∧ InCapacity I F

/-- 5. A cheapest family among those that meet `adm`. -/
def IsCheapestAmong (I : Interface Cost) (adm : Finset I.Dist → Prop) (F : Finset I.Dist) : Prop :=
  adm F ∧ ∀ G, adm G → cost I F ≤ cost I G

/-- 6. A2 over the families that settle exactly the target. -/
def A2OverTargetFamilies {ι : Type} (I : ι → Interface Cost) (realized : (i : ι) → Finset (I i).Dist) :
    Prop :=
  ∀ i, (∃ F, Admissible (I i) F) → IsCheapestAmong (I i) (Admissible (I i)) (realized i)

/-- 7. A symmetry of the interface's data. -/
def IsSymmetry (I : Interface Cost) (σ : I.Dist ≃ I.Dist) : Prop :=
  (∀ d, I.eps (σ d) = I.eps d) ∧ ∃ τ : I.State ≃ I.State,
    (∀ d s, I.read (σ d) (τ s) = I.read d s) ∧
      ∀ s t, I.target (τ s) = I.target (τ t) ↔ I.target s = I.target t

/-- 8. BW (b), Regime R's selection clause. -/
def ControlledSelection (I : Interface Cost) (adm : Finset I.Dist → Prop) : Prop :=
  (∃ F, adm F) → ∃ M : Finset (Finset I.Dist), M.Nonempty ∧
    (∀ F, F ∈ M ↔ IsCheapestAmong I adm F) ∧
      ∀ F ∈ M, ∀ G ∈ M, ∃ σ : I.Dist ≃ I.Dist, IsSymmetry I σ ∧ F.map σ.toEmbedding = G

/-- 9. BW (a), the negation of the countermodel's tie. -/
def NotEveryEqualSizeTie {ι : Type} (I : ι → Interface Cost) : Prop :=
  ∃ i, ∃ F G : Finset (I i).Dist, InCapacity (I i) F ∧ InCapacity (I i) G ∧ F.card = G.card ∧
    cost (I i) F ≠ cost (I i) G

/-- 10. BW over the families that settle exactly the target. -/
def BWOverTargetFamilies {ι : Type} (I : ι → Interface Cost) : Prop :=
  NotEveryEqualSizeTie I ∧ ∀ i, ControlledSelection (I i) (Admissible (I i))

end APFB07Target
