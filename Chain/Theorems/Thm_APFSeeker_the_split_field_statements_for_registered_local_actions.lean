/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_split_field_statements_for_registered_local_actions
title: Split field in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitField146.lean and its original source and build records.
statement: Establishes split field results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSplitFieldForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open TwoWaysGrid (JField pairF onlyAtJ tickFirst)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (lap afterLap)

open Seeker.TwoHomes145 (remote closed)

namespace Seeker.Split146

private theorem lapField_eq (x : Room) : (afterLap true x).1.2 = lapField x.1.2 := rfl

private theorem sourceField (m : Seeker.Contact.Memory) : (closed m).1.2 =
    onlyAtJ remote remote sourceJoint := by
  change onlyAtJ remote remote (TwoWaysGrid.gainPair false
    ((TwoHomes145.arrived (Derivation.flatFinish m)).1.2 remote remote)) = _
  rw [TwoHomes145.arrivals]
  rfl

private theorem integral : lapField (lapField (onlyAtJ remote remote sourceJoint)) site remote = joint :=
  by decide +kernel

theorem corner (m : Seeker.Contact.Memory) : (pre m).1.2 site remote = joint := by
  simp only [pre,lapField_eq,sourceField,integral]

theorem projectionsCommute (r : Room) : gain true (gain false r) = gain false (gain true r) := by
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · funext k
    change Function.update (Function.update r.1.1 (key false) true) (key true) true k =
      Function.update (Function.update r.1.1 (key true) true) (key false) true k
    by_cases a : k = key true <;> by_cases b : k = key false <;> simp [Function.update,a,b]
  · funext p q
    change TwoWaysGrid.madeFirstF site true (TwoWaysGrid.madeSecondF remote true r.1.2) p q =
      TwoWaysGrid.madeSecondF remote true (TwoWaysGrid.madeFirstF site true r.1.2) p q
    by_cases a : p = site <;> by_cases b : q = remote <;>
      simp [TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,a,b,TwoWays.gainFirst,
        TwoWays.gainSecond,MarkWorld.partOn,TwoWaysGrid.zeroJ]

theorem product (m : Seeker.Contact.Memory) : (endpoint m).1.2 = pairF leftPacket rightPacket := by
  funext p q
  change TwoWaysGrid.madeSecondF remote true (TwoWaysGrid.madeFirstF site true (pre m).1.2) p q = _
  by_cases a : p = site <;> by_cases b : q = remote <;>
    simp [pairF,leftPacket,rightPacket,a,b,TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,
      TwoWays.gainFirst,TwoWays.gainSecond,TwoWaysGrid.zeroJ,MarkWorld.partOn,corner,
      joint,TwoWays.pairOf,TwoWays.cmul]

theorem homeBits (m : Seeker.Contact.Memory) :
    (endpoint m).1.1 (pairKey site) = true ∧ (endpoint m).1.1 (pairKey remote) = true := by
  have keep (p : V3) : (endpoint m).1.1 (pairKey p) = (closed m).1.1 (pairKey p) := by
    change Function.update (Function.update (closed m).1.1 (key true) true) (key false) true (pairKey p) = _
    rw [Function.update_of_ne (by intro e; cases e),Function.update_of_ne (by intro e; cases e)]
  rw [keep,keep]
  exact (TwoHomes145.keptAtBoth m).2

theorem packetBits (m : Seeker.Contact.Memory) :
    (endpoint m).1.1 (key true) = true ∧ (endpoint m).1.1 (key false) = true := by
  change Function.update (Function.update (pre m).1.1 (key true) true) (key false) true (key true) = true ∧
    Function.update (Function.update (pre m).1.1 (key true) true) (key false) true (key false) = true
  rw [Function.update_of_ne (by decide : key true ≠ key false)]
  simp

theorem guardBoth (m : Seeker.Contact.Memory) (axis : Bool) :
    runs (make axis) (pre m) ∧ runs (make (!axis)) (gain axis (pre m)) := by
  cases axis
  · refine ⟨⟨site,?_⟩,⟨remote,?_⟩⟩
    · change TwoWays.secondOpen true ((pre m).1.2 site remote)
      rw [corner]
      exact Or.inl (Or.inl (by decide))
    · change TwoWays.firstOpen true (TwoWaysGrid.madeSecondF remote true (pre m).1.2 site remote)
      simp only [TwoWaysGrid.madeSecondF,corner,ite_true]
      change (⟨32,0,0,0⟩ : Num4) ≠ ⟨0,0,0,0⟩
      decide
  · refine ⟨⟨remote,?_⟩,⟨site,?_⟩⟩
    · change TwoWays.firstOpen true ((pre m).1.2 site remote)
      rw [corner]
      change (⟨32,0,0,0⟩ : Num4) ≠ ⟨0,0,0,0⟩
      decide
    · change TwoWays.secondOpen true (TwoWaysGrid.madeFirstF site true (pre m).1.2 site remote)
      simp only [TwoWaysGrid.madeFirstF,corner,ite_true]
      exact Or.inl (Or.inl (by decide))

end Seeker.Split146
