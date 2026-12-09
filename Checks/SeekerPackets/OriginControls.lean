import OriginGeometry
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp emit landed transport analysed_by_flight)
open Seeker.RingTest Seeker.Core Seeker.Settled
open Seeker.Contact (pole Memory send sideIff)
open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond
  the_rule_for_the_first_way_carries_a_pair_as_a_pair
  the_rule_for_the_second_way_carries_a_pair_as_a_pair)
namespace Seeker.Origin

open APFPaper5.K1.SideAndRing (held)
abbrev RingState := APFPaper5.K1.SideAndRing.St

theorem rawSide (z : RingState) (hz : held z) :
    sign (readD z) = if z.1 then 1 else -1 := by
  unfold sign send
  rw [Contact.sideBit _ hz]

theorem originalRings (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (z w : RingState) (hz : held z) (hw : held w) :
    InClass C gTwo (LoadedInlet.blank m
      (launch (if z.1 then 1 else -1) (if w.1 then 1 else -1))) protocol.val ↔
      readRun (familyOf (readD z) (readD w)) := by
  rw [← rawSide z hz,← rawSide w hw,familyPhase,← exactPhase]
  exact allInputs C hc hr m (readD z) (readD w)

set_option maxHeartbeats 5000000 in
theorem otherProbe : six (six probe) away = ⟨0,-12,12,0⟩ := by rfl

theorem rejectedAtOtherSite (x y : D) :
    gainPair false (arrival (seed x y) away away) ≠ zeroJ ↔ ¬ evenPair x y := by
  rw [seed,reaches,← sideIff]
  unfold pairF
  rw [otherDirection,otherProbe]
  unfold sign send
  cases pole x <;> cases pole y <;> decide

theorem otherWrite (m : Memory) (x y : D) :
    (∃ z, step gTwo gTwo (writer away) (gate m x y) z) ↔ ¬ evenPair x y := by
  rw [← rejectedAtOtherSite]
  constructor
  · rintro ⟨z,h⟩
    exact h.1
  · intro h
    exact ⟨_,h,rfl⟩

theorem extraKey :
    Sum.inl (pairKey away) ∉ resource gTwo protocol.val := by
  rw [bill,ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,hi,e⟩ := Finset.mem_map.mp h
    have atSite : i = pairKey site := by simpa using hi
    subst i
    exact (by decide : pairKey site ≠ pairKey away) (Sum.inl.inj e)
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp h
    cases e

theorem noCommonLaunch {g : Ctx} (w : Word Fr g gTwo)
    (s : D → D → St g) (m : D → D → Memory)
    (grid : ∀ x y, (s x y).1 = (s a a).1) :
    ¬ ∀ x y, Executes step w (s x y) (initial (m x y) x y) := by
  intro h
  have eq := ResponseDependence.same_grid_after_response w (grid a b) (h a b) (h a a)
  have siteEq := congrArg (fun t : TiedGrid.St => (t.2 home home).2.r) eq
  change (1 : ℤ) = -1 at siteEq
  omega

-- Fix the first amplitude as a real side sign. Ask that an independent
-- second arm extinguish the actual receiver whenever the sides differ.
theorem phaseForced (f : D → Amp)
    (reject : ∀ x y, ¬ evenPair x y →
      testAt ⟨sign x,0,(f y).1,(f y).2⟩ ⟨0,-1,1,0⟩ = zeroJ) (y : D) :
    f y = (0,-sign y) := by
  have h : ¬ evenPair (J y) y := by
    rw [(turns y y).2.1]
    exact not_not.mpr ((sideIff y y).mp rfl)
  have k := (phaseRequired _ _ _).mp ((dark _).mp (reject (J y) y h))
  have j : sign (J y) = -sign y := congrArg Prod.snd (Contact.localSign y).2.1
  exact Prod.ext k.1 (k.2.trans j)

theorem rawCutDiffers (m : Memory) (x y : D) :
    cut m x y ≠ FirstPairRecord.target site m := by
  rw [cut,ne_eq,ScaledService.exact_raw_target_iff]
  intro e
  exact (by decide : (0 : ℤ) ≠ 1) (congrArg Prod.fst e)

end Seeker.Origin
