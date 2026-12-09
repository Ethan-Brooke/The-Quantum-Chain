import OriginControls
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
open Seeker.Origin
namespace Seeker.Ancestry

open WriterBoundary (addField)
-- The first row depends only on x, the second only on y.
def ports (i j : Bool) : TwoWays.Joint2 :=
  (if i then ⟨0,-2,0,0⟩ else ⟨0,0,-2,0⟩,
   if j then ⟨0,0,0,-2⟩ else ⟨2,0,0,0⟩)
def pattern (i j : Bool) := TwoWaysGrid.onlyAtJ home home (ports i j)
def start (m : Memory) (i j : Bool) := LoadedInlet.blank m (pattern i j)
def refField := pairF (signal 1 (-1)) (MarkGrid.onlyAt home ⟨0,-1,-1,0⟩)

theorem pointPair (d e : Num4) :
    pairF (MarkGrid.onlyAt home d) (MarkGrid.onlyAt home e) =
      TwoWaysGrid.onlyAtJ home home (TwoWays.pairOf d e) := by
  funext p q
  by_cases h : p = home <;> by_cases k : q = home <;>
    simp [pairF,MarkGrid.onlyAt,TwoWaysGrid.onlyAtJ,h,k,
      TwoWaysGrid.a_pair_with_nothing_held_by_one_way]

theorem oneOffset (x y : D) :
    pattern (pole x) (pole y) = addField (seed x y) refField := by
  unfold pattern seed refField
  rw [onePoint,signal,pointPair]
  funext p q
  by_cases h : p = home ∧ q = home
  · simp only [addField,TwoWaysGrid.onlyAtJ,if_pos h,sign,send]
    cases pole x <;> cases pole y <;> rfl
  · simp only [addField,TwoWaysGrid.onlyAtJ,if_neg h]
    rfl

-- Tick linearity as in the earlier private RemoteTransport lemma.
theorem tickAdd (k : Fin 3) (F G : JField) :
    tickFirst k (addField F G) = addField (tickFirst k F) (tickFirst k G) ∧
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [addField,TwoWays.jadd,nadd,tickFirst,tickSecond,TwoWaysGrid.swapJ,
      MarkGrid.tickField,MarkWorld.relay] <;> ring

theorem flightAdd (F G : JField) :
    arrival (addField F G) = addField (arrival F) (arrival G) := by
  unfold arrival JointTicks.lap earlier LoadedInlet.fly TicksBeforePair.lap
  simp only [(tickAdd _ _ _).1,(tickAdd _ _ _).2]

theorem refGone : ∀ q, arrival refField site q = zeroJ := by
  intro q
  unfold arrival refField
  change LoadedInlet.fly (TicksBeforePair.lap (earlier _)) site q = _
  unfold earlier
  rw [lapOne,lapTwo,lapTwo,lapTwo,lapOne,lapTwo]
  change TwoWays.pairOf (six (signal 1 (-1)) site) _ = _
  rw [twoRounds]
  exact (TwoWaysGrid.a_pair_with_nothing_held_by_one_way _).1

theorem sameReceiver (x y : D) (q : V3) :
    arrival (pattern (pole x) (pole y)) site q = arrival (seed x y) site q := by
  rw [oneOffset,flightAdd]
  unfold addField
  rw [refGone]
  simp [TwoWays.jadd,nadd,zeroJ]

theorem oldFlip (m : Memory) (x y : D) :
    initial m (J x) (J y) = CornerScalar.state (-1,0) (initial m x y) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change launch (sign (J x)) (sign (J y)) =
    CornerScalar.field (-1,0) (launch (sign x) (sign y))
  have e (v : D) : sign (J v) = -sign v := congrArg Prod.snd (Contact.localSign v).2.1
  rw [e,e,onePoint,onePoint,← CornerScalar.localized]
  apply congrArg (TwoWaysGrid.onlyAtJ home home)
  apply Prod.ext <;> apply Num4.ext <;>
    simp [TwoWays.pairOf,CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

theorem oldProfile (C : NNReal) (m : Memory) (x y : D) :
    InClass C gTwo (initial m (J x) (J y)) = InClass C gTwo (initial m x y) := by
  rw [oldFlip]
  exact CornerScalar.profile C (-1,0) (by decide) _

theorem oldOnlyAgreement (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (x y u v : D) :
    InClass C gTwo (initial m x y) = InClass C gTwo (initial m u v) ↔
      (evenPair x y ↔ evenPair u v) := by
  constructor
  · intro e
    rw [← allInputs C hc hr m x y,← allInputs C hc hr m u v,e]
  · intro h
    rw [← sideIff, ← sideIff] at h
    have flip (z : D) : pole (J z) = !pole z := by
      obtain ⟨i,j⟩ := z
      cases i <;> cases j <;> rfl
    have equal (s t : D) (a : pole x = pole s) (b : pole y = pole t) :
        initial m x y = initial m s t := by simp only [initial,seed,sign,send,a,b]
    have dichotomy (i j k l : Bool) (e : i = j ↔ k = l) :
        (i = k ∧ j = l) ∨ (i = !k ∧ j = !l) := by
      revert e
      cases i <;> cases j <;> cases k <;> cases l <;> decide
    rcases dichotomy _ _ _ _ h with ⟨a,b⟩|⟨a,b⟩
    · rw [equal _ _ a b]
    · rw [← flip] at a b
      rw [equal _ _ a b,oldProfile]

end Seeker.Ancestry
