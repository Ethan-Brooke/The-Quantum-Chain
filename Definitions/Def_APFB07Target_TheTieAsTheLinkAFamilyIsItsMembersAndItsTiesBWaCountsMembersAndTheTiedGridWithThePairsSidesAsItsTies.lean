/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFB07Target_TheTieAsTheLinkAFamilyIsItsMembersAndItsTiesBWaCountsMembersAndTheTiedGridWithThePairsSidesAsItsTies
title: Option 2 with the tie as the link: a family is its members together with its ties, and pays for each tie's record on top of its members' own; A2 and BW restated for such families, with BW (a) counting the members; the plain interface as one with no ties; and the tied grid with the ways' sides as members and the pair's sides as ties
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 18:41 Pacific, option 2 (RULING of 18:45): "a family that holds its
 members jointly pays for the link's record, on top of its members' own". Paper 0 v6.2.56 (pinned), line 3662 (C4):
 "the substrate's separate charge for holding distinctions in correlated joint alignment". Sib's MATCHED_READING of
 19:32, point 1, and her point file (row 127): the world bills the tie, not two ways held at one place; her
 alternative, a family as its members with the places where it holds them tied. The CORRECTION of 19:58 to pass 287.
 The forms of pass 285 (row 121). The tied grid's own source data and tie theorems. The author, 20:18: "Send it now
 and then get to work".
status: SUPPLIED. Names over the forms of pass 285 and over the tied grid's own data; nothing derived. A tie is the
 world's tie of the two ways at a place, on a side; it is the pair's side of the tied grid's distinctions, moved out of
 the members and into the link charge, as option 2 reads it. In the tied grid any family can hold any tie: the occupant
 holds the two ways tied at its place and keeps no way's side. Sib's wording, ties only at places where a family holds
 a side of each way, is given beside it. Records are priced 1 each, as in pass 287. The members' records are read at
 one context and the ties' at another, as the world's tied story keeps them.
statement: in words.
 1. TiedInterface: an interface with ties, which ties a family of members can hold, how a tie reads a state, and a
    tie's cost.
 2. Holds: each of the family's ties is one its members can hold.
 3. tiedCost: the members' costs and the ties' costs.
 4. SameReadingsT, SettlesExactlyT, InCapacityT, AdmissibleT, IsCheapestT and A2Tied: the forms of pass 285 for
    such families. A family settles exactly the target when its members' and ties' readings tell apart exactly the
    states the target tells apart.
 5. IsSymmetryT, ControlledSelectionT: BW (b) for such families, with a symmetry acting on members and ties together.
 6. NotEveryEqualSizeTieT: BW (a) for such families, counting the members: some two families with the same number
    of members differ in price. BWTied: both.
 7. noTies I: the plain interface as one with no ties.
 8. tiedGridT cm ct C: the tied grid, members the ways' sides read at context cm, ties the pair's sides read at ct,
    each costing 1, capacity C, any tie held by any family. tiedGridJoint: the same with ties only at joint places.
 9. tieRecs ct T: the ties' records.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB07Target_TheTiedGridAsALinkedInterfaceTheWaysSidesAsMembersAndThePairsRecordAsTheLinkWhereBothWaysAreHeld

set_option autoImplicit false

namespace APFB07Target
open APFPaper6.TurnRule3

/-- 1. An interface with ties. -/
structure TiedInterface (Cost : Type) extends Interface Cost where
  Tie : Type
  canTie : Finset Dist → Tie → Prop
  tieRead : Tie → State → Bool
  tieCost : Tie → Cost

variable {Cost : Type} [AddCommMonoid Cost] [LE Cost]

/-- 2. Each of the family's ties is one its members can hold. -/
def Holds (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) : Prop :=
  ∀ u ∈ f.2, I.canTie f.1 u

/-- 3. The price: the members' costs and the ties'. -/
def tiedCost (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) : Cost :=
  cost I.toInterface f.1 + ∑ u ∈ f.2, I.tieCost u

/-- 4. Two states read alike by the members and by the ties. -/
def SameReadingsT (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) (s t : I.State) : Prop :=
  SameReadings I.toInterface f.1 s t ∧ ∀ u ∈ f.2, I.tieRead u s = I.tieRead u t

/-- 4. The family settles exactly the target. -/
def SettlesExactlyT (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) : Prop :=
  ∀ s t : I.State, SameReadingsT I f s t ↔ I.target s = I.target t

/-- 4. Floor and capacity. -/
def InCapacityT (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) : Prop :=
  (∀ d ∈ f.1, I.floor ≤ I.eps d) ∧ tiedCost I f ≤ I.cap

/-- 4. Admissible: it holds its ties, settles exactly the target, in capacity. -/
def AdmissibleT (I : TiedInterface Cost) (f : Finset I.Dist × Finset I.Tie) : Prop :=
  Holds I f ∧ SettlesExactlyT I f ∧ InCapacityT I f

/-- 4. A cheapest family among those that meet `adm`. -/
def IsCheapestT (I : TiedInterface Cost) (adm : Finset I.Dist × Finset I.Tie → Prop)
    (f : Finset I.Dist × Finset I.Tie) : Prop :=
  adm f ∧ ∀ g, adm g → tiedCost I f ≤ tiedCost I g

/-- 4. A2 over such families. -/
def A2Tied {ι : Type} (I : ι → TiedInterface Cost)
    (realized : (i : ι) → Finset (I i).Dist × Finset (I i).Tie) : Prop :=
  ∀ i, (∃ f, AdmissibleT (I i) f) → IsCheapestT (I i) (AdmissibleT (I i)) (realized i)

/-- 5. A symmetry acting on members and ties together. -/
def IsSymmetryT (I : TiedInterface Cost) (σ : I.Dist ≃ I.Dist) (ρ : I.Tie ≃ I.Tie) : Prop :=
  (∀ d, I.eps (σ d) = I.eps d) ∧ (∀ u, I.tieCost (ρ u) = I.tieCost u) ∧
    (∀ F u, I.canTie (F.map σ.toEmbedding) (ρ u) ↔ I.canTie F u) ∧
      ∃ τ : I.State ≃ I.State, (∀ d s, I.read (σ d) (τ s) = I.read d s) ∧
        (∀ u s, I.tieRead (ρ u) (τ s) = I.tieRead u s) ∧
          ∀ s t, I.target (τ s) = I.target (τ t) ↔ I.target s = I.target t

/-- 5. BW (b) for such families. -/
def ControlledSelectionT (I : TiedInterface Cost) (adm : Finset I.Dist × Finset I.Tie → Prop) : Prop :=
  (∃ f, adm f) → ∃ M : Finset (Finset I.Dist × Finset I.Tie), M.Nonempty ∧
    (∀ f, f ∈ M ↔ IsCheapestT I adm f) ∧
      ∀ f ∈ M, ∀ g ∈ M, ∃ (σ : I.Dist ≃ I.Dist) (ρ : I.Tie ≃ I.Tie), IsSymmetryT I σ ρ ∧
        f.1.map σ.toEmbedding = g.1 ∧ f.2.map ρ.toEmbedding = g.2

/-- 6. BW (a) for such families, counting the members. -/
def NotEveryEqualSizeTieT {ι : Type} (I : ι → TiedInterface Cost) : Prop :=
  ∃ i, ∃ f g : Finset (I i).Dist × Finset (I i).Tie, Holds (I i) f ∧ Holds (I i) g ∧
    InCapacityT (I i) f ∧ InCapacityT (I i) g ∧ f.1.card = g.1.card ∧ tiedCost (I i) f ≠ tiedCost (I i) g

/-- 6. BW for such families. -/
def BWTied {ι : Type} (I : ι → TiedInterface Cost) : Prop :=
  NotEveryEqualSizeTieT I ∧ ∀ i, ControlledSelectionT (I i) (AdmissibleT (I i))

/-- 7. The plain interface as one with no ties. -/
abbrev noTies (I : Interface Cost) : TiedInterface Cost where
  toInterface := I
  Tie := Empty
  canTie := fun _ _ => True
  tieRead := fun u _ => u.elim
  tieCost := fun u => u.elim

/-- 8. The tied grid: the ways' sides as members, the pair's sides as ties. -/
abbrev tiedGridT (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ) : TiedInterface ℕ where
  State := APFPaper6.TiedGrid.St
  Dist := Bool × V3 × Bool
  read := fun d x => APFPaper6.TiedGrid.readSide cm (Sum.inl d) x
  eps := fun _ => 1
  floor := 1
  cap := C
  Target := APFPaper6.TiedGrid.St
  target := id
  Tie := V3 × Bool
  canTie := fun _ _ => True
  tieRead := fun u x => APFPaper6.TiedGrid.readSide ct (Sum.inr u) x
  tieCost := fun _ => 1

/-- 8. The same with ties only at the places where a family holds a side of each way. -/
abbrev tiedGridJoint (cm ct : APFPaper6.TiedGrid.Ctx) (C : ℕ) : TiedInterface ℕ :=
  { tiedGridT cm ct C with canTie := fun F u => u.1 ∈ jointPlaces F }

/-- 9. The ties' records. -/
def tieRecs (ct : APFPaper6.TiedGrid.Ctx) (T : Finset (V3 × Bool)) : Finset APFPaper6.TiedGrid.Rc :=
  T.image (fun u => APFPaper6.TiedGrid.pairRec ct u.1 u.2)

end APFB07Target
