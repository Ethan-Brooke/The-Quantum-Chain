import ContactService
import Theorems.Thm_APFPaper6_two_ways_on_the_grid_each_moves_by_the_rule_and_a_pair_is_carried_as_a_pair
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

def home : V3 := ⟨0,-2,-2⟩
def away : V3 := ⟨0,-4,-4⟩
abbrev Field := V3 → Num4
def round3 (f : Field) := MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 f))
def six (f : Field) := round3 (round3 f)
def probe : Field := MarkGrid.onlyAt home ⟨0,-1,1,0⟩
def signal (u v : ℤ) : Field := MarkGrid.onlyAt home ⟨u,0,0,-v⟩
def sign (x : D) := (send x).2
def launch (u v : ℤ) := pairF (signal u v) probe
def seed (x y : D) := launch (sign x) (sign y)

theorem onePoint (u v : ℤ) :
    launch u v = TwoWaysGrid.onlyAtJ home home
      (TwoWays.pairOf ⟨u,0,0,-v⟩ ⟨0,-1,1,0⟩) := by
  funext p q
  by_cases e : p = home <;> by_cases d : q = home <;>
    simp [launch,signal,probe,pairF,MarkGrid.onlyAt,TwoWaysGrid.onlyAtJ,e,d,
      TwoWaysGrid.a_pair_with_nothing_held_by_one_way]

theorem split (u v : ℤ) :
    MarkGrid.tickField 1 (signal u v) (MarkGrid.ahead 1 home) = ⟨u+v,0,0,0⟩ ∧
    MarkGrid.tickField 1 (signal u v) (MarkGrid.behind 1 home) = ⟨0,0,u-v,0⟩ := by
  constructor <;> apply Num4.ext <;>
    simp [MarkGrid.tickField,signal,MarkGrid.onlyAt,MarkWorld.relay,MarkGrid.ahead,
      MarkGrid.behind,home,V3.mk.injEq,sub_eq_add_neg]

theorem separated (u v : ℤ) :
    round3 (signal u v) site = ⟨0,0,0,0⟩ := by rfl

set_option maxHeartbeats 3500000 in
theorem twoRounds (u v : ℤ) :
    six (signal u v) site = ⟨0,u+v,u+v,0⟩ := by
  apply Num4.ext <;> norm_num [six,round3,signal,MarkGrid.tickField,MarkGrid.onlyAt,
    MarkWorld.relay,MarkGrid.behind,MarkGrid.ahead,home,site,V3.mk.injEq]

set_option maxHeartbeats 5000000 in
theorem probeReturn : six (six probe) site = ⟨0,-4,4,0⟩ := by rfl

theorem earlyProbe : six probe site = ⟨0,0,0,0⟩ := by rfl

set_option maxHeartbeats 3500000 in
theorem otherDirection (u v : ℤ) :
    six (signal u v) away = ⟨0,u-v,v-u,0⟩ := by
  apply Num4.ext <;> norm_num [six,round3,signal,MarkGrid.tickField,MarkGrid.onlyAt,
    MarkWorld.relay,MarkGrid.behind,MarkGrid.ahead,home,away,V3.mk.injEq] <;> omega

theorem phaseRequired (u r s : ℤ) :
    ¬ MarkWorld.SideOpen true (MarkWorld.relay ⟨u,0,r,s⟩) ↔ r = 0 ∧ s = u := by
  simp [MarkWorld.SideOpen,MarkWorld.relay]
  omega

end Seeker.Origin
