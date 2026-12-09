import ContactCode
import ResponseDependence
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
namespace Seeker.Contact

abbrev Memory := APFMark.Words.St APFMark.Inside.twoModulators
def source (x y : D) := emit (send x) (send y)
def start (m : Memory) (x y : D) := LoadedInlet.blank m (source x y)
def atGate (m : Memory) (x y : D) := LoadedInlet.blank m (LoadedInlet.fly (source x y))
def pass (z : St gTwo) := gainPair false (z.1.2 site site) ≠ zeroJ

theorem flight (m : Memory) (x y : D) :
    (start m x y).1.2 site site = zeroJ ∧ (∀ r, (atGate m x y).1.1 r = false) ∧
    Executes step SourceHandoff.ingress (start m x y) (atGate m x y) ∧
    charge SourceHandoff.ingress = ∅ :=
  ⟨(transport _ _).1,fun _ => rfl,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,SourceHandoff.free⟩

theorem projected (u v : Amp) :
    gainPair false (LoadedInlet.fly (emit u v) site site) =
      CornerScalar.joint (u+v) TwoWays.singlet := by
  rw [(transport u v).2]
  exact (analysed_by_flight u v).1

theorem guard (u v : Amp) :
    gainPair false (LoadedInlet.fly (emit u v) site site) ≠ zeroJ ↔ u+v ≠ 0 := by
  rw [projected]
  constructor
  · intro h e
    rw [e] at h
    exact h (by decide)
  · exact ScaledService.nonzero_singlet _

theorem firstGate (m : Memory) (x y : D) :
    pass (atGate m x y) ↔ evenPair x y :=
  (guard (send x) (send y)).trans (localWorks x y)

theorem complementary (m : Memory) (x y : D) :
    gainPair true ((atGate m x y).1.2 site site) ≠ zeroJ ↔ ¬ evenPair x y := by
  change gainPair true (LoadedInlet.fly (emit (send x) (send y)) site site) ≠ zeroJ ↔ _
  rw [(transport _ _).2,(analysed_by_flight _ _).2,← sideIff]
  unfold send
  cases pole x <;> cases pole y <;> decide

theorem exactContact (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (x y : D) :
    WriterBoundary.ServesAt C hr (atGate m x y) (act (writer site) (atGate m x y)) ↔
    readRun (familyOf x y) := by
  rw [FullLinkedService.service_iff C hc hr, familyPhase, ← exactPhase]
  exact firstGate m x y

-- Even arbitrary successful preparatory words on one fixed grid cannot produce
-- the required different writer guards from differences confined to mark memory.
theorem noMarkLoader {g : Ctx} (w : Word Fr g gTwo)
    (init : D → D → St g) (out : D → D → St gTwo)
    (grid : ∀ x y, (init x y).1 = (init a a).1)
    (exec : ∀ x y, Executes step w (init x y) (out x y)) :
    ¬ ∀ x y, pass (out x y) ↔ evenPair x y := by
  intro h
  have e := ResponseDependence.same_grid_after_response w (grid a b) (exec a b) (exec a a)
  have no := h a b
  unfold pass at no
  rw [e] at no
  exact (by unfold evenPair; decide : ¬ evenPair a b)
    (no.mp ((h a a).mpr (by unfold evenPair; decide)))

-- Even permitting failure on the negative inputs cannot help a word
-- taking one independent ring on the grid and the other on marks.
theorem noSplitWord {g : Ctx} (C : NNReal) (w : WordFrom Fr g)
    (grid : D → TiedGrid.St) (marks : D → APFMark.Words.St g.2) :
    ¬ ∀ x y, InClass C g (grid x,marks y) w ↔ evenPair x y := by
  intro h
  have u := (h a a).mpr (by unfold evenPair; decide)
  have v := (h b b).mpr (by unfold evenPair; decide)
  have both := ResponseDependence.combine_admitted C w _ _ u v
  exact (by unfold evenPair; decide : ¬ evenPair a b) ((h a b).mp both)

end Seeker.Contact
