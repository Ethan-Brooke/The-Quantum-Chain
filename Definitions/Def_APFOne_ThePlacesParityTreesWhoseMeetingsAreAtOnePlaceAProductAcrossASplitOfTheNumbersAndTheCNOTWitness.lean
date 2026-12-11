/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 308, 2026-11-30; not gated, not reviewed)
name: APFOne_ThePlacesParityTreesWhoseMeetingsAreAtOnePlaceAProductAcrossASplitOfTheNumbersAndTheCNOTWitness
title: The parity of a place; the process trees of the world of two pairs whose meetings are at one place; a product
 across a split of the three numbers; and the CNOT witness of a map on the two carriers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 09:26 Pacific: "proceed", to this seat's proposal of 09:25 (type the
 parity law and its consequence; state U2 where the carriers share a parity), after his word of 09:17: "those
 assumptions can be derived". The ruling of 2026-11-19: two ways meet only when they arrive at the same place with
 the same heading. Sib's world of two pairs with meetings (APFSib.MeetWorld, row 181). This seat's CNOT (row 179).
status: DEFINITIONS. The predicate MeetsAtOnePlace asks only that two numbers that meet be at one place; it does not
 ask for one heading, so whatever is proved under it holds a fortiori under the 11-19 ruling.
statement: in words.
 1. (par) The parity of a place: the sum of its three coordinates, mod two.
 2. (KeepsParity) A raw instrument at a situation keeps the place's parity on every branch whose map is not of rank
    one.
 3. (MeetsAtOnePlace) A process tree of the world of two pairs with meetings whose every meeting is of two numbers at
    one place.
 4. (sideOf) The side each number is put on from a reference parity: true where its place has the other parity.
 5. (setSide) A corner of the three numbers with one number's side set.
 6. (SplitBy) A map from the two carriers into the three numbers that is a product of two factors: one reads the
    first carrier's input and the numbers split false, the other the second carrier's input and the numbers split
    true.
 7. (unitM) The matrix unit on the two carriers' corners.
 8. (cnotWit) The CNOT witness of a map Φ on the two carriers' matrices: the sum over corners of CNOT's entries, CNOT's
    entries and Φ of the matrix units; for a sum of K ρ Kᴴ it is the sum of the squared overlaps of each K with CNOT.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoPairsWithMeetingsThreeNumbersAndAFreeWayTheirInstrumentsProcessTreesAndTheirActOnTheCarriersWithTheHelperPreparedAndForgotten
import Definitions.Def_APFOne_TwoCarriersTheControlledTurnTheExchangeOnTheSecondControlledByTheFirstTheTwoLevelTurnsAndTheGatesOfLocalTurnsAndTheExchange
import Definitions.Def_APFSib_TheOneWorldsRawInstrumentsTheBranchMapFromTheWorldsRunsTheCleanGadgetAndTheXReadingAtAPlaceWithAPartnerHeldThere

set_option autoImplicit false

open Matrix APFPaper6.TurnRule3 APFSib.WorldInst APFSib.MeetWorld

namespace APFOne.Parity

/-- 1. The parity of a place: the sum of its three coordinates, read mod two. -/
def par (p : V3) : ZMod 2 := ((p.x + p.y + p.z : ℤ) : ZMod 2)

/-- 2. A raw instrument at a situation keeps the place's parity on every branch whose map is not of rank one. -/
def KeepsParity (R : RawInst Sit) (s : Sit) : Prop :=
  ∀ j, par (R.next j).2.2 = par s.2.2 ∨ ∃ u v : Fin 2 → ℂ, R.K j = Matrix.of fun a b => u a * v b

/-- 3. A process tree of the world of two pairs with meetings whose every meeting is of two numbers at one place. -/
def MeetsAtOnePlace {A : Sit → Type} {sem : ∀ s, A s → APFSib.Fragment.Inst Sit} :
    {s : Fin 3 → Sit} → Tree8 (JAct A) (jsem sem) s → Prop
  | _, .done _ => True
  | s, .step _ b child =>
      Sum.elim (fun _ => True) (fun p => (s p.1.1).2.2 = (s p.1.2).2.2) b ∧ ∀ j, MeetsAtOnePlace (child j)

/-- 4. The side each number is put on, from a reference parity: true where its place has the other parity. -/
def sideOf (P0 : ZMod 2) (s : Fin 3 → Sit) (i : Fin 3) : Bool := decide (par (s i).2.2 ≠ P0)

/-- 5. A corner of the three numbers with the side of number `i` set to `b`. -/
def setSide (i : Fin 3) (x : W3) (b : Fin 2) : W3 :=
  ((if i = 0 then b else x.1.1, if i = 1 then b else x.1.2), if i = 2 then b else x.2)

/-- 6. A map from the two carriers into the three numbers is a product across a split of the numbers: one factor
reads the first carrier's input and the outputs of the numbers split false, the other the second carrier's input
and the outputs of the numbers split true. -/
def SplitBy (σ : Fin 3 → Bool) (N : Matrix W3 (Fin 2 × Fin 2) ℂ) : Prop :=
  ∃ F G : W3 → Fin 2 × Fin 2 → ℂ, (∀ x y, N x y = F x y * G x y) ∧
    (∀ x y x' y', (∀ i, σ i = false → side i x = side i x') → y.1 = y'.1 → F x y = F x' y') ∧
    (∀ x y x' y', (∀ i, σ i = true → side i x = side i x') → y.2 = y'.2 → G x y = G x' y')

/-- 7. The matrix unit on the two carriers' corners. -/
def unitM (j l : Fin 2 × Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => if a = j ∧ b = l then 1 else 0

/-- 8. The CNOT witness of a map on the two carriers' matrices. -/
noncomputable def cnotWit (Φ : APFOne.Universal.M4 → APFOne.Universal.M4) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, star (APFOne.Universal.cnot i j) * APFOne.Universal.cnot k l * Φ (unitM j l) i k

end APFOne.Parity
