import OriginPoint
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

theorem lapOne (f g : Field) :
    TicksBeforePair.lap (pairF f g) = pairF (round3 f) g := by
  unfold TicksBeforePair.lap
  rw [the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair,
      the_rule_for_the_first_way_carries_a_pair_as_a_pair]
  rfl

theorem lapTwo (f g : Field) :
    LoadedInlet.fly (pairF f g) = pairF f (round3 g) := by
  unfold LoadedInlet.fly
  rw [the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair,
      the_rule_for_the_second_way_carries_a_pair_as_a_pair]
  rfl

def earlier (F : JField) : JField :=
  LoadedInlet.fly (LoadedInlet.fly (LoadedInlet.fly (TicksBeforePair.lap F)))
def arrival (F : JField) := JointTicks.lap (earlier F)
def gain (u v : ℤ) : Amp := (0,4*(u+v))

theorem precursor (u v : ℤ) :
    earlier (launch u v) = pairF (round3 (signal u v)) (round3 (six probe)) := by
  unfold earlier launch
  rw [lapOne,lapTwo,lapTwo,lapTwo]
  rfl

theorem emptyBefore (u v : ℤ) :
    launch u v site site = zeroJ ∧ ∀ q, earlier (launch u v) site q = zeroJ := by
  refine ⟨?_,?_⟩
  · rw [onePoint]
    simp [TwoWaysGrid.onlyAtJ,site,home,V3.mk.injEq]
  · intro q
    rw [precursor]
    unfold pairF
    rw [separated]
    exact (TwoWaysGrid.a_pair_with_nothing_held_by_one_way _).1

theorem reaches (u v : ℤ) :
    arrival (launch u v) = pairF (six (signal u v)) (six (six probe)) := by
  change LoadedInlet.fly (TicksBeforePair.lap (earlier (launch u v))) = _
  rw [precursor,lapOne,lapTwo]
  rfl

theorem opposed (u v : ℤ) :
    gainPair false (arrival (launch u v) site site) =
      CornerScalar.joint (gain u v) TwoWays.singlet := by
  rw [reaches]
  unfold pairF
  rw [twoRounds,probeReturn]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [TwoWays.pairOf,TwoWays.cmul,gainPair,CornerScalar.joint,CornerScalar.num,
      gain,TwoWays.singlet] <;> ring

theorem gainIff (x y : D) : gain (sign x) (sign y) ≠ 0 ↔ evenPair x y := by
  rw [← sideIff]
  unfold gain sign send
  cases pole x <;> cases pole y <;> decide

theorem answer (x y : D) :
    gainPair false (arrival (seed x y) site site) ≠ zeroJ ↔ readRun (familyOf x y) := by
  rw [seed,opposed,familyPhase,← exactPhase,← gainIff]
  constructor
  · intro h k
    rw [k] at h
    exact h (by decide)
  · exact ScaledService.nonzero_singlet _

end Seeker.Origin
