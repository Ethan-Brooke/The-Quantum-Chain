/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 145
name: APFSeeker_the_arrival_statements_for_service_at_two_homes
title: Arrival in the service at two homes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 145, Arrival145.lean and its original source and build records.
statement: Establishes arrival results for service at two homes, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheArrivalForServiceAtTwoHomes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.Dispatch (Room keys)

open Seeker.Derivation (sameWord flatFinish)

open APFPaper6.TwoWaysGrid (tickFirst tickSecond)

namespace Seeker.TwoHomes145

theorem flies (r : Room) : Executes step fly r (arrived r) := by
  unfold fly arrived
  apply (executes_append step _ _ _ _).2
  refine ⟨_, ?_, FieldLap130.run false _⟩
  apply (executes_append step _ _ _ _).2
  refine ⟨_, ?_, FieldLap130.run false _⟩
  exact (executes_append step _ _ _ _).2 ⟨_, FieldLap130.run true _, FieldLap130.run true _⟩

theorem freeFlight : OccupiedFlight.charge fly = ∅ := by
  simp [fly, OccupiedFlight.charge_append, FieldLap130.cost]

private theorem firstField (r : Room) : (afterLap true r).1.2 = fLap r.1.2 := rfl

private theorem secondField (r : Room) : (afterLap false r).1.2 = sLap r.1.2 := rfl

private theorem startField (m : Seeker.Contact.Memory) : (flatFinish m).1.2 =
    CornerScalar.field (0,-4) (TwoWaysGrid.tiedAt site) := rfl

private theorem cubic : fLap (fLap (CornerScalar.field (0,-4) (TwoWaysGrid.tiedAt site))) remote site =
    midpoint := by decide +kernel

private theorem constantZero : fLap (fun _ _ => TwoWaysGrid.zeroJ) = (fun _ _ => TwoWaysGrid.zeroJ) := rfl

private theorem lastCubic : sLap (sLap (fun _ q => if q = site then midpoint else TwoWaysGrid.zeroJ))
    remote remote = (⟨0,0,0,-16⟩, ⟨0,16,0,0⟩) := by decide +kernel

private theorem midRow (m : Seeker.Contact.Memory) (q : V3) :
    (afterLap true (afterLap true (flatFinish m))).1.2 remote q = (reference (flatFinish m)).1.2 remote q := by
  by_cases h : q = site
  · subst q
    simpa only [firstField,startField,reference,withField,if_pos rfl,if_true] using cubic
  · let zero := withField (flatFinish m) (fun _ _ => TwoWaysGrid.zeroJ)
    have initial (v : V3) : (flatFinish m).1.2 v q = zero.1.2 v q := by
      change CornerScalar.joint (0,-4) (TwoWaysGrid.onlyAtJ site site TwoWays.singlet v q) = _
      rw [TwoWaysGrid.onlyAtJ,if_neg (by simp [h])]
      rfl
    have one (v : V3) := (FieldLap130.oppositeCoordinate (flatFinish m) zero v q).1 initial
    rw [(FieldLap130.oppositeCoordinate (afterLap true (flatFinish m)) (afterLap true zero) remote q).1 one]
    simp only [firstField,zero,withField,constantZero,reference,if_neg h]

theorem arrivals (m : Seeker.Contact.Memory) :
    (arrived (flatFinish m)).1.2 remote remote = (⟨0,0,0,-16⟩, ⟨0,16,0,0⟩) := by
  let initial := afterLap true (afterLap true (flatFinish m))
  let ref := reference (flatFinish m)
  have one (v : V3) := (FieldLap130.oppositeCoordinate initial ref remote v).2 (midRow m)
  change (afterLap false (afterLap false initial)).1.2 remote remote = _
  rw [(FieldLap130.oppositeCoordinate (afterLap false initial) (afterLap false ref) remote remote).2 one]
  simpa only [secondField,ref,reference,withField] using lastCubic

theorem guard (m : Seeker.Contact.Memory) :
    TwoWaysGrid.openPairAt remote false (arrived (flatFinish m)).1.2 := by
  change TwoWaysGrid.gainPair false ((arrived (flatFinish m)).1.2 remote remote) ≠ _
  rw [arrivals]
  decide

theorem books (m : Seeker.Contact.Memory) :
    (arrived (flatFinish m)).1.1 = (flatFinish m).1.1 := rfl

end Seeker.TwoHomes145
