import TrackPaths
import TrackLive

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
open Seeker.MarkPhase
open Seeker.Coupling
open Seeker.Derivation
open Seeker.Downstream APFClosedWorld.Occupant
open Seeker.RowBridge
open Seeker.FieldNetwork
open Seeker.Arrival
open Seeker.Reuse
open Seeker.Cost
open Seeker.LinkedScale
namespace Seeker.ReturnForm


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

open APFOne.Quarter (LinksQ StQ stepQO actQO runsQO InClassQO)
open APFOne.FirstPairRecord (start target)
open APFSib.Links (tickSecondThrough tickThrough)

open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)

open APFOne.Quarter (DistQ DeltaQ renameQ forgetQ RespectsQ)
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

open APFSib.Links (iPow iTurn trueFrom iTurn_apply)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

open APFSib.Links (tickFirstThrough)
open APFOne.CornerScalar (num joint field state)

set_option maxHeartbeats 8200000
set_option maxRecDepth 64000

open Seeker.CommonFlight

open Seeker.SourceReach

open APFBridge
open APFOne.FirstPairRecord (rawJoint)
open PairedRead (roomOf kept observe)
open Seeker.CoreTest Seeker.ClosureTest

set_option maxHeartbeats 700000

theorem cols (L : LinksQ) :
    backC (col1 L) = armSum L false - armSum L true ∧
    backC (col2 L) = -Complex.I * (armSum L true + armSum L false) := by
  unfold col1 col2
  rw [paths,paths]
  simp [front,backC,APFBridge.e1,APFBridge.e2]

theorem portByPaths (L : LinksQ) :
    port L = 0 ↔ armSum L true + armSum L false = 0 := by
  have e : port L = 0 ↔ backC (col2 L) = 0 := by
    rw [portNorm]
    change (col2 L).y^2 + (col2 L).z^2 = 0 ↔ _
    simp [backC,Complex.ext_iff]
    constructor
    · intro h
      constructor
      · by_contra n
        nlinarith [sq_pos_of_ne_zero n,sq_nonneg (col2 L).z]
      · by_contra n
        nlinarith [sq_pos_of_ne_zero n,sq_nonneg (col2 L).y]
    · rintro ⟨hy,hz⟩
      rw [hy,hz]
      norm_num
  rw [e,(cols L).2]
  simp

theorem bByPaths (C : NNReal) (hc : 1 ≤ C) (L : LinksQ) (m : Memory)
    (ok : pick L m true ≠ zeroJ) (z : low (pick L m true) = 0) :
    InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔
      armSum L true + armSum L false ≠ 0 := by
  rw [bBySum C hc L m ok z,ne_eq,← bySum L m,portByPaths]

theorem firstB (L : LinksQ) (m : Memory) (e : pick L m true = initialPair true) :
    backC (col2 L) - backC (col1 L) = -4 := by
  unfold pick at e
  rw [(firstFormula L m).2] at e
  have a : -(col1 L).y + (col2 L).y = -4 := congrArg (fun j => j.1.y) e
  have b : -(col1 L).z + (col2 L).z = 0 := congrArg (fun j => j.1.z) e
  apply Complex.ext <;> simp [backC] <;> linarith [show -((col1 L).y : ℝ) + (col2 L).y = -4 by exact_mod_cast a, show -((col1 L).z : ℝ) + (col2 L).z = 0 by exact_mod_cast b]

theorem perfect (L : LinksQ) (m : Memory) (e : pick L m true = initialPair true) :
    port L = 0 ↔ armSum L true = -2 ∧ armSum L false = 2 := by
  have h := firstB L m e
  rw [(cols L).1,(cols L).2] at h
  rw [portByPaths]
  constructor
  · intro t
    rw [t,mul_zero] at h
    constructor
    · linear_combination (h + t) / 2
    · linear_combination (t - h) / 2
  · rintro ⟨a,b⟩
    rw [a,b]
    norm_num

theorem phaseCases (n : ZMod 4) :
    (ph n).re ≤ 1 ∧ -1 ≤ (ph n).re ∧
    ((ph n).re = 1 ↔ n = 0) ∧ ((ph n).re = -1 ↔ n = 2) := by
  have cases4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have v0 : (0 : ZMod 4).val = 0 := rfl
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  rcases cases4 n with rfl|rfl|rfl|rfl <;>
    norm_num [ph,v0,v1,v2,v3,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul]] <;> decide

theorem extremes (a b : ZMod 4) :
    (ph a + ph b = 2 ↔ a = 0 ∧ b = 0) ∧ (ph a + ph b = -2 ↔ a = 2 ∧ b = 2) := by
  obtain ⟨au,al,ap,an⟩ := phaseCases a
  obtain ⟨bu,bl,bp,bn⟩ := phaseCases b
  constructor
  · constructor
    · intro h
      have e := congrArg Complex.re h
      norm_num at e
      exact ⟨ap.mp (by linarith),bp.mp (by linarith)⟩
    · rintro ⟨rfl,rfl⟩
      norm_num [ph]
  · constructor
    · intro h
      have e := congrArg Complex.re h
      norm_num at e
      exact ⟨an.mp (by linarith),bn.mp (by linarith)⟩
    · rintro ⟨rfl,rfl⟩
      have v : (2 : ZMod 4).val = 2 := rfl
      norm_num [ph,v]

/-- Ordered by the two y signs, then the two z signs. -/
def pattern (L : LinksQ) : Prop :=
  (flux L true true = 2 ∧ flux L true false = 2) ∧
  (flux L false true = 0 ∧ flux L false false = 0)

theorem invariant (L : LinksQ) (g : V3 → ZMod 4) :
    pattern (Quarter.turnLinksAll g L) ↔ pattern L := by
  simp only [pattern,fluxGauge]

theorem sharp (C : NNReal) (hc : 1 ≤ C) (L : LinksQ) (m : Memory)
    (e : pick L m true = initialPair true) :
    ¬ InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔ pattern L := by
  have r := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
  have q := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
  rw [bIff C hc r q L m e,not_ne_iff,perfect L m e]
  unfold armSum pattern
  rw [(extremes _ _).2,(extremes _ _).1]

def power (w : ℂ) : ℝ := w.re^2 + w.im^2

theorem fringe (L : LinksQ) :
    let p := armSum L true
    let n := armSum L false
    (port L : ℝ) = power p + power n + 2*(p.re*n.re+p.im*n.im) := by
  intro p n
  have j : (port L : ℝ) = power (backC (col2 L)) := by
    rw [portNorm]
    simp [power,backC,col2]
  rw [j,(cols L).2]
  simp [power,p,n]
  ring

def service (C : NNReal) (hr : Respects C) (hq : RespectsQ C) (L : LinksQ) (s : Room) : Prop :=
  Executes stepQO Coupling.trial (put L s) (put L (finishAt L s)) ∧
  InClassQO C gTwo (put L s) sameWord.val ∧
  WriterBoundary.ServesAt C hr (cutQ L s) (act (writer site) (cutQ L s)) ∧
  met C hr hq (put L (finishAt L s))

theorem physical (C : NNReal) (hc : 1 ≤ C) (L : LinksQ) (m : Memory)
    (a : low (pick L m false) ≠ 0)
    (ok : pick L m true ≠ zeroJ) (z : low (pick L m true) = 0) :
    let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc
    let hq := Quarter.each_distinction_of_the_quarter_turn_one_world_is_fixed_by_what_can_follow C hc
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord ∈ qJoint C hq (family C hr hq) ∧
    (∀ b, service C hr hq L (start site b m)) ∧
    service C hr hq L (finishAt L (start site false m)) ∧
    InClassQO C gTwo (loadAt flat L false m) ⟨gTwo,twice⟩ ∧
    (InClassQO C gTwo (loadAt flat L true m) ⟨gTwo,twice⟩ ↔
      armSum L true + armSum L false ≠ 0) ∧
    (armSum L true + armSum L false ≠ 0 →
      service C hr hq L (finishAt L (start site true m))) ∧
    charge Coupling.trial = keys ∧ charge twice = keys ∧ calibration gTwo (charge twice) = 3 := by
  intro hr hq
  have h := bByPaths C hc L m ok z
  refine ⟨(exactTask C hr).1,(fixedFamily C hc hr hq m).2.1,?_,
    runAt C hc hr hq L _ (secondLiveA L m a z),aContinues C hc L m a z,h,?_,
    Coupling.cost.2.1,priceTwice⟩
  · intro b
    cases b
    · exact runAt C hc hr hq L _ (firstLiveA L m a)
    · exact runAt C hc hr hq L _ ok
  · intro lit
    exact runAt C hc hr hq L _ ((secondTest C hc hr hq L (start site true m) ok).mp (h.mpr lit))

/-- Keep the x-negative paths fixed, change only the four x-positive crossings. -/
def shiftedLinks : LinksQ := fun k p =>
  if k = 0 ∧ p.x = 0 ∧ (p.y = 1 ∨ p.y = -1) ∧ (p.z = 1 ∨ p.z = -1)
  then 3 else relayLink k p

theorem samples :
    col1 shiftedLinks = ⟨-2,-2,0,0⟩ ∧ col2 shiftedLinks = ⟨-2,-2,-4,0⟩ ∧
    col1 relayLink = ⟨-2,-2,4,0⟩ ∧ col2 relayLink = ⟨-2,-2,0,0⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def measured (a : TwoWays.Joint2) := (TurnRule3.weight a.1,TurnRule3.weight a.2)

theorem shiftedPairs (m : Memory) :
    pick shiftedLinks m false = FieldNetwork.opposed (-4) 0 4 4 ∧
    pick shiftedLinks m true = initialPair true ∧
    pick relayLink m false = initialPair false ∧ pick relayLink m true = initialPair true := by
  unfold pick
  rw [(firstFormula shiftedLinks m).1,(firstFormula shiftedLinks m).2,samples.1,samples.2.1]
  exact ⟨rfl,rfl,firstTable false,firstTable true⟩

theorem sameWeights (m : Memory) (b : Bool) :
    measured (pick shiftedLinks m b) = measured (pick relayLink m b) := by
  obtain ⟨f,g,h,k⟩ := shiftedPairs m
  cases b
  · rw [f,h]; rfl
  · rw [g,k]

theorem sameB (m : Memory) :
    finishAt shiftedLinks (start site true m) = finishAt relayLink (start site true m) :=
  sameRoomAux _ _ _ ((shiftedPairs m).2.1.trans (shiftedPairs m).2.2.2.symm)

theorem weightFailure (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    (∀ b, measured (pick shiftedLinks m b) = measured (pick relayLink m b)) ∧
    (∀ b, InClassQO C gTwo (loadAt flat shiftedLinks b m) ⟨gTwo,twice⟩) ∧
    (∀ b, InClassQO C gTwo (loadAt flat relayLink b m) ⟨gTwo,twice⟩ ↔ b = false) := by
  obtain ⟨a,b,_,_⟩ := shiftedPairs m
  have z : low (pick shiftedLinks m true) = 0 := by rw [b]; rfl
  have h : pick shiftedLinks m true ≠ zeroJ := by rw [b]; decide
  refine ⟨sameWeights m,?_,fun t => singleBill C hc t m⟩
  intro t
  cases t
  · exact aContinues C hc shiftedLinks m (by rw [a]; decide) z
  · rw [bBySum C hc shiftedLinks m h z,a,b]
    decide

end Seeker.ReturnForm
