import SpatialReceiver
import Mathlib.Data.Finset.Sum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)

namespace APFOne.PortExchange

abbrev PairState := St gTwo × St gTwo

/-- An explicit candidate interface: exchange one site-pair entry, preserving
every other entry, both books and both memories. This is a raw transformation;
its physical admission and charge are not fields or axioms. -/
def replacePort (x : St gTwo) (v : TwoWays.Joint2) : St gTwo :=
  ((x.1.1,fun p q => if p = SpatialReceiver.port ∧ q = site then v else x.1.2 p q),x.2)

def swap (x : PairState) : PairState :=
  (replacePort x.1 (x.2.1.2 SpatialReceiver.port site),
   replacePort x.2 (x.1.1.2 SpatialReceiver.port site))

private theorem reset (x : St gTwo) (v : TwoWays.Joint2) :
    replacePort (replacePort x v) (x.1.2 SpatialReceiver.port site) = x := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext p q
  by_cases h : p = SpatialReceiver.port ∧ q = site
  · obtain ⟨rfl,rfl⟩ := h
    simp [replacePort]
  · simp [replacePort,h]

theorem involution (x : PairState) : swap (swap x) = x := by
  have atPort (y : St gTwo) (v : TwoWays.Joint2) : (replacePort y v).1.2 SpatialReceiver.port site = v := by
    simp [replacePort]
  exact Prod.ext (by change replacePort _ ((replacePort _ _).1.2 _ _) = _; rw [atPort]; exact reset _ _)
    (by change replacePort _ ((replacePort _ _).1.2 _ _) = _; rw [atPort]; exact reset _ _)

theorem respects_common_phase (k : ℤ × ℤ) (x : PairState) :
    swap (CornerScalar.state k x.1,CornerScalar.state k x.2) =
      (CornerScalar.state k (swap x).1,CornerScalar.state k (swap x).2) := by
  have equiv (y : St gTwo) (J : TwoWays.Joint2) :
      replacePort (CornerScalar.state k y) (CornerScalar.joint k J) = CornerScalar.state k (replacePort y J) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext p q
    by_cases h : p = SpatialReceiver.port ∧ q = site <;> simp [replacePort,CornerScalar.state,CornerScalar.field,h]
  exact Prod.ext (equiv _ _) (equiv _ _)

/-- On an actual receiver finish the chosen port is empty. If a donor
presents the calibrated entry, it enters the receiver and clears the donor port. -/
theorem transferred (r a : Bool) (donor : St gTwo)
    (supplied : donor.1.2 SpatialReceiver.port site = SpatialReceiver.reference) :
    (swap (GridFollower.terminal r a,donor)).1 = SpatialReceiver.loaded r a ∧
    (swap (GridFollower.terminal r a,donor)).2.1.2 SpatialReceiver.port site = zeroJ ∧
    (swap (GridFollower.terminal r a,donor)).2.1.1 = donor.1.1 ∧
    (swap (GridFollower.terminal r a,donor)).2.2 = donor.2 := by
  obtain ⟨on,empty,elsewhere,_,_⟩ := SpatialReceiver.only_reference_changes r a
  refine ⟨Prod.ext (Prod.ext rfl ?_) rfl,?_,rfl,rfl⟩
  · funext p q
    change (if p = SpatialReceiver.port ∧ q = site then _ else _) = _
    by_cases h : p = SpatialReceiver.port ∧ q = site
    · obtain ⟨rfl,rfl⟩ := h
      simpa [swap,replacePort,supplied] using on.symm
    · rw [if_neg h]
      exact (elsewhere p q (fun pair => h (Prod.mk.inj pair))).symm
  · simpa [swap,replacePort] using empty

/-- Independent local words on the two apparatuses, scheduled in any fixed
finite interleaving with both at the named context between words. -/
inductive LocalSchedule where
  | stop
  | left (w : Word Fr gTwo gTwo) (rest : LocalSchedule)
  | right (w : Word Fr gTwo gTwo) (rest : LocalSchedule)

def LocalSchedule.run : LocalSchedule → PairState → PairState → Prop
  | .stop,x,y => x = y
  | .left w rest,x,y => ∃ z, Executes step w x.1 z ∧ rest.run (z,x.2) y
  | .right w rest,x,y => ∃ z, Executes step w x.2 z ∧ rest.run (x.1,z) y

def LocalSchedule.receiver : LocalSchedule → Word Fr gTwo gTwo
  | .stop => .nil _
  | .left w rest => w.append rest.receiver
  | .right _ rest => rest.receiver

theorem project (s : LocalSchedule) (x y : PairState) (h : s.run x y) :
    Executes step s.receiver x.1 y.1 := by
  induction s generalizing x y with
  | stop => exact congrArg Prod.fst h
  | left w rest ih =>
    obtain ⟨_,go,tail⟩ := h
    exact (executes_append step _ _ _ _).mpr ⟨_,go,ih _ _ tail⟩
  | right w rest ih =>
    obtain ⟨z,_,tail⟩ := h
    exact ih (x.1,z) y tail

theorem separate_schedules_insufficient (C : NNReal) (a : Bool) (s : LocalSchedule) (donor : Bool → St gTwo) :
    ¬ (∀ r : Bool, ∃ y : PairState, s.run (GridFollower.terminal r a,donor r) y ∧
      APFB01.physicalClass (InClass C gTwo) y.1 = APFB01.physicalClass (InClass C gTwo) (SpatialReceiver.loaded r a)) := by
  intro h
  apply SpatialReceiver.no_common_loader C a s.receiver
  intro r
  obtain ⟨y,run,eq⟩ := h r
  exact ⟨y.1,project s _ y run,eq⟩

end APFOne.PortExchange
#print axioms APFOne.PortExchange.involution
#print axioms APFOne.PortExchange.respects_common_phase
#print axioms APFOne.PortExchange.transferred
#print axioms APFOne.PortExchange.separate_schedules_insufficient
