import AddressedExchange
import LocalInterleavings
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 600000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.LocalInterleavings
open APFOne.TicksBeforePair (low high)
namespace APFOne.BlankDonor

/-- The book and both mark arrays are unrestricted. Only the grid field is zero. -/
def Dark {g : Ctx} (x : St g) : Prop := x.1.2 = fun _ _ => zeroJ

private theorem zero_scaled {g : Ctx} (x : St g) : Dark (CornerScalar.state (0,0) x) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;> simp [CornerScalar.state,CornerScalar.field,
    CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ]

private theorem zero_fixed {g : Ctx} {x : St g} (black : Dark x) : CornerScalar.state (0,0) x = x :=
  Prod.ext (Prod.ext rfl ((zero_scaled x).trans black.symm)) rfl

/-- Every typed original B06 word maps a zero field to a zero field, irrespective
of guards, book and mark settings, including words whose intermediate context changes. -/
theorem unguarded {g h : Ctx} (w : Word Fr g h) {x : St g} (black : Dark x) :
    Dark (FieldContinuation.terminal w x) := by
  have fixed := FieldContinuation.terminal_scaled (0,0) w x
  rw [zero_fixed black] at fixed
  rw [fixed]
  exact zero_scaled _

private theorem reached {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (go : Executes step w x y) : FieldContinuation.terminal w x = y := by
  induction w with
  | nil => exact go
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,rest⟩ := go
    exact ih rest

theorem owner {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (black : Dark x) (go : Executes step w x y) : Dark y :=
  reached w go ▸ unguarded w black

/-- Pointwise over each schedule and trial. Left-owner data or an arbitrarily
informed scheduler can change which local words run. They cannot create a
nonzero field on the other owner with these actions. -/
theorem interleaved {g h : Frame} (w : Word Move g h) {x : State g} {y : State h}
    (black : Dark x.2) (go : Executes localStep w x y) : Dark y.2 :=
  owner (rightWord w) black ((factor w x y).mp go).2

theorem impossible_at {g h : Frame} (x : State g) (black : Dark x.2)
    (p q : V3) (value : TwoWays.Joint2) (nz : value ≠ zeroJ) :
    ¬ ∃ (w : Word Move g h) (y : State h),
      Executes localStep w x y ∧ y.2.1.2 p q = value := by
  rintro ⟨w,y,go,arrived⟩
  exact nz (arrived.symm.trans (congrFun (congrFun (interleaved w black go) p) q))

/-- The cell (low,high) is one of the six original B06 apertures. The second
row has real entry 2 on the actual turned trial, for either original mark setting. -/
theorem actual_packet (a : Bool) :
    (low,high) ∈ RemotePartition.apertures ∧
    ((WriterBoundary.arrival true a).1.2 low high).2.r = 2 :=
  ⟨by decide +kernel,rfl⟩

theorem actual_one_cell (a : Bool) {donor : St gTwo} (black : Dark donor) (h : Frame) :
    ¬ ∃ (w : Word Move both h) (y : State h),
      Executes localStep w (WriterBoundary.arrival true a,donor) y ∧
      y.2.1.2 low high = (WriterBoundary.arrival true a).1.2 low high := by
  apply impossible_at _ black
  intro z
  obtain ⟨_,val⟩ := actual_packet a
  rw [z] at val
  contradiction

theorem actual_exchange (a : Bool) (m : ReferenceEmitter.Marks) :
    let x : State both := (WriterBoundary.arrival true a,RemoteSwitch.empty m)
    ¬ ∃ w : Word Move both both, Executes localStep w x (AddressedExchange.slot (low,high) x) := by
  dsimp only
  rintro ⟨w,go⟩
  let x : State both := (WriterBoundary.arrival true a,RemoteSwitch.empty m)
  have pair := AddressedExchange.action (low,high) (low,high) x
  rw [if_pos rfl] at pair
  exact (actual_one_cell a (donor := RemoteSwitch.empty m) rfl both)
    ⟨w,_,go,congrArg Prod.snd pair⟩

end APFOne.BlankDonor
#print axioms APFOne.BlankDonor.unguarded
#print axioms APFOne.BlankDonor.owner
#print axioms APFOne.BlankDonor.interleaved
#print axioms APFOne.BlankDonor.impossible_at
#print axioms APFOne.BlankDonor.actual_packet
#print axioms APFOne.BlankDonor.actual_one_cell
#print axioms APFOne.BlankDonor.actual_exchange
