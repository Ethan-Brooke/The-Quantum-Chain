import OriginService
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

def unitA : Field := MarkGrid.onlyAt home ⟨1,0,0,0⟩
def unitB : Field := MarkGrid.onlyAt home ⟨0,0,1,0⟩
def mix (d : Num4) (f g : Field) : Field := fun p => TwoWays.opOn (f p) (g p) d

theorem decompose (d : Num4) : MarkGrid.onlyAt home d = mix d unitA unitB := by
  funext p
  by_cases e : p = home <;> apply Num4.ext <;>
    simp [mix,unitA,unitB,MarkGrid.onlyAt,e,TwoWays.opOn,TwoWays.cmul,nadd]

theorem mixTick (k : Fin 3) (d : Num4) (f g : Field) :
    MarkGrid.tickField k (mix d f g) =
      mix d (MarkGrid.tickField k f) (MarkGrid.tickField k g) := by
  funext p
  apply Num4.ext <;>
    simp only [mix,MarkGrid.tickField,MarkWorld.relay,TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem mixSix (d : Num4) (f g : Field) : six (mix d f g) = mix d (six f) (six g) := by
  unfold six round3
  simp only [mixTick]

set_option maxHeartbeats 7000000 in
theorem basisValues :
    six unitA site = ⟨0,1,1,0⟩ ∧ six unitB site = ⟨-1,0,0,1⟩ ∧
    six (six unitA) site = ⟨8,0,0,-4⟩ ∧ six (six unitB) site = ⟨0,4,8,0⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem firstMap (d : Num4) :
    six (MarkGrid.onlyAt home d) site =
      ⟨-(d.x+d.y),d.r-d.z,d.r-d.z,d.x+d.y⟩ := by
  rw [decompose,mixSix]
  unfold mix
  rw [basisValues.1,basisValues.2.1]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

theorem secondMap (d : Num4) :
    six (six (MarkGrid.onlyAt home d)) site =
      ⟨8*d.r-4*d.z,8*d.x+4*d.y,4*d.x+8*d.y,-4*d.r+8*d.z⟩ := by
  rw [decompose,mixSix,mixSix]
  unfold mix
  rw [basisValues.2.2.1,basisValues.2.2.2]
  apply Num4.ext <;> simp [TwoWays.opOn,TwoWays.cmul,nadd] <;> ring

def testAt (f g : Num4) := gainPair false
  (arrival (pairF (MarkGrid.onlyAt home f) (MarkGrid.onlyAt home g)) site site)

theorem rawTransfer (f g : Num4) : testAt f g = gainPair false
    (TwoWays.pairOf (six (MarkGrid.onlyAt home f) site) (six (six (MarkGrid.onlyAt home g)) site)) := by
  unfold testAt
  change gainPair false (LoadedInlet.fly (TicksBeforePair.lap (earlier _)) site site) = _
  unfold earlier
  rw [lapOne,lapTwo,lapTwo,lapTwo,lapOne,lapTwo]
  rfl

-- Required cancellation on the signal input is decided at its first relay.
theorem dark (d : Num4) : testAt d ⟨0,-1,1,0⟩ = zeroJ ↔
    ¬ MarkWorld.SideOpen true (MarkWorld.relay d) := by
  rw [rawTransfer,firstMap]
  change gainPair false (TwoWays.pairOf _ (six (six probe) site)) = _ ↔ _
  rw [probeReturn]
  simp [gainPair,TwoWays.pairOf,TwoWays.cmul,zeroJ,MarkWorld.SideOpen,MarkWorld.relay]
  omega

-- Use a single non-dark basis input to test whether the partner can give
-- exactly opposite amplitudes in the original writer.
theorem partnerLine (g : Num4) :
    let j := testAt ⟨1,0,0,0⟩ g
    (j.1.y = -j.2.r ∧ j.1.z = -j.2.x) ↔
      ¬ MarkWorld.SideOpen true (MarkWorld.relay g) := by
  dsimp only
  rw [rawTransfer,firstMap,secondMap]
  simp [gainPair,TwoWays.pairOf,TwoWays.cmul,MarkWorld.SideOpen,MarkWorld.relay]
  omega

end Seeker.Origin
