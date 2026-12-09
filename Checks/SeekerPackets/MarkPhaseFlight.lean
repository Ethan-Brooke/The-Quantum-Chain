import MarkPhaseMirror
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
open Seeker.Ancestry
open APFMark.Inside (twoModulators)
open Seeker.After
open APFPaper6.TwoWaysGrid (onlyAtJ)
open Seeker.Return
open Seeker.FieldGate
open Seeker.Dispatch
open Seeker.Order
open Seeker.Interference
open APFPaper6.TwoWaysGrid (swapJ)
namespace Seeker.MarkPhase


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)

open WriterBoundary (addField)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (lap)
open APFPaper6.TwoWaysGrid (the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order)

open APFOne.RelativeRecombination (shifted secondKnock original_second_knock_executes)


open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)

def mirror (c : GCtx) (F : JField) := CornerScalar.field (-1,0) (left c.1 (right c.2 F))

theorem throughFirst (c : GCtx) (F : JField) :
    tickFirst (c.1+1) (mirror c F) = mirror (c.1+1,c.2) (tickFirst (c.1+1) F) := by
  unfold mirror
  rw [(CornerScalar.tick _ _ _).1,leftStep,rightStill]

theorem throughSecond (c : GCtx) (F : JField) :
    tickSecond (c.2+1) (mirror c F) = mirror (c.1,c.2+1) (tickSecond (c.2+1) F) := by
  unfold mirror
  rw [(CornerScalar.tick _ _ _).2,leftStill,rightStep]

def M (F : JField) := mirror (0,0) F

theorem atZero (F : JField) (p q : V3) :
    M F p q =
      let j := F (reflect p) (reflect q)
      (⟨-j.1.r,-j.1.x,j.1.y,j.1.z⟩,⟨j.2.r,j.2.x,-j.2.y,-j.2.z⟩) := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [M,mirror,CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,
      left,right,transpose,swapJ,spin]

theorem reflectedSite (q : V3) : reflect q = site ↔ q = site := by
  cases q
  simp [reflect,site]

theorem meetingFixed (j : TwoWays.Joint2) :
    M (onlyAtJ site site (gainPair false j)) = onlyAtJ site site (gainPair false j) := by
  funext p q
  rw [atZero]
  by_cases e : p = site ∧ q = site <;>
    simp [onlyAtJ,reflectedSite,e,gainPair,zeroJ]

theorem flightFixed {c : GCtx} {F : JField} (a : Flight site c F) : mirror c F = F := by
  induction a with
  | meeting j _ => exact meetingFixed j
  | first h ih => rw [← throughFirst,ih]
  | second h ih => rw [← throughSecond,ih]

theorem paidFixed {g : Ctx} (w : Word Fr g gTwo) {x : St g} {y : Room}
    (budget : charge w ⊆ keys) (go : Executes step w x y)
    (prior : x.1.1 (pairKey site) = true → Flight site g.1 x.1.2)
    (present : y.1.1 (pairKey site) = true) :
    M y.1.2 = y.1.2 :=
  flightFixed (formation_field site w x y budget go prior present)

theorem liveFlight (s : Room) (live : Live s) : Flight site (0,0) s.1.2 := by
  obtain ⟨_,_,j,loc,form,nz⟩ := live
  rw [loc]
  have h : TwoWaysGrid.pairOpen false j := fun e => nz (form.symm.trans e)
  simpa only [form] using (Flight.meeting (p := site) j h)

theorem atWriterSite (F : JField) :
    gainPair false (M F site site) = gainPair false (F site site) := by
  rw [atZero]
  rfl

theorem firstLap (F : JField) : lap (M F) = M (lap F) := by
  unfold lap M
  rw [show tickFirst 1 (mirror (0,0) F) = mirror (1,0) (tickFirst 1 F) from throughFirst (0,0) F,
    show tickFirst 2 (mirror (1,0) (tickFirst 1 F)) =
      mirror (2,0) (tickFirst 2 (tickFirst 1 F)) from throughFirst (1,0) _]
  exact throughFirst (2,0) _

theorem secondLap (F : JField) : fly (M F) = M (fly F) := by
  unfold fly M
  rw [show tickSecond 1 (mirror (0,0) F) = mirror (0,1) (tickSecond 1 F) from throughSecond (0,0) F,
    show tickSecond 2 (mirror (0,1) (tickSecond 1 F)) =
      mirror (0,2) (tickSecond 2 (tickSecond 1 F)) from throughSecond (0,1) _]
  exact throughSecond (0,2) _

end Seeker.MarkPhase
