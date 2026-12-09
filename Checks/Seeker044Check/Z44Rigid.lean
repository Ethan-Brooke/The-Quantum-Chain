import Z44Track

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
namespace Seeker.Split044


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043

open APFPaper6.TwoWays (Joint2)
theorem cancel44 (s t : Amp) (j : Joint2) (live : joint s j ≠ zeroJ)
    (eq : joint s j = joint t j) : s = t := by
  by_contra ne
  have n : (s.1-t.1,s.2-t.2) ≠ ((0,0) : Amp) := by
    intro d
    simp only [Prod.mk.injEq] at d
    exact ne (Prod.ext (sub_eq_zero.mp d.1) (sub_eq_zero.mp d.2))
  have z : joint (s.1-t.1,s.2-t.2) j = zeroJ := by
    simp only [joint,num,cmul,Prod.ext_iff,Num4.ext_iff] at eq
    obtain ⟨⟨a,b,c,d⟩,e,f,g,h⟩ := eq
    apply Prod.ext <;> apply Num4.ext <;> simp only [joint,num,cmul,zeroJ]
    · linear_combination a
    · linear_combination b
    · linear_combination c
    · linear_combination d
    · linear_combination e
    · linear_combination f
    · linear_combination g
    · linear_combination h
  have r := (joint44 _ n j).mp z
  apply live
  rw [r]
  simp [joint,num,cmul,zeroJ]

def support44 (F G : JField) := ∀ p q, F p q = zeroJ ↔ G p q = zeroJ

theorem limits44 (b : Bool) {i k j l : ℕ} {s t : Amp}
    (ns : s ≠ (0,0)) (nt : t ≠ (0,0))
    (a : support44 (image44 b i k s) (image44 b j l t)) : i ≤ j ∧ k ≤ l := by
  obtain ⟨p,q,h,u,v⟩ := (edgePair44 b i k s ns).2
  obtain ⟨x,y⟩ := (edgePair44 b j l t nt).1 p q (fun z => h ((a p q).mpr z))
  omega

theorem rigid44 (b : Bool) {g h : Ctx} {x : StQ g} {y : StQ h}
    (hx : orbit44 b x) (hy : orbit44 b y) (dx : blankBook44 x) (dy : blankBook44 y)
    (same : support44 x.1.1.2 y.1.1.2) (p q : V3) (nz : x.1.1.2 p q ≠ zeroJ)
    (fix : x.1.1.2 p q = y.1.1.2 p q) : x.1.1.2 = y.1.1.2 := by
  obtain ⟨_,i,k,s,ns,_,_,a⟩ := hx dx
  obtain ⟨_,j,l,t,nt,_,_,c⟩ := hy dy
  rw [a,c] at same fix ⊢
  rw [a] at nz
  have u := limits44 b ns nt same
  have v := limits44 b nt ns (i:=j) (k:=l) (j:=i) (l:=k) (fun r z => (same r z).symm)
  obtain ⟨rfl,rfl⟩ : i = j ∧ k = l := ⟨le_antisymm u.1 v.1,le_antisymm u.2 v.2⟩
  rw [cancel44 s t (base44 b i k p q) nz fix]

def twist44 (D : V3 → V3 → Bool) (F : JField) : JField :=
  fun p q => if D p q then joint (0,1) (F p q) else F p q

theorem partial44 (b : Bool) {g h : Ctx} {x : StQ g} {y : StQ h}
    (hx : orbit44 b x) (hy : orbit44 b y) (dx : blankBook44 x) (dy : blankBook44 y)
    (D : V3 → V3 → Bool) (p q r z : V3)
    (off : D p q = false) (on : D r z = true)
    (a : x.1.1.2 p q ≠ zeroJ) (c : x.1.1.2 r z ≠ zeroJ) :
    y.1.1.2 ≠ twist44 D x.1.1.2 := by
  intro e
  have same : support44 x.1.1.2 y.1.1.2 := by
    intro u v
    rw [e]
    simp only [twist44]
    split
    · exact (joint44 (0,1) (by decide) _).symm
    · rfl
  have whole := rigid44 b hx hy dx dy same p q a (by rw [e]; simp [twist44,off])
  have m := congrFun (congrFun (whole.trans e) r) z
  simp only [twist44,on,if_true] at m
  apply c
  simp only [joint,num,cmul,Prod.ext_iff,Num4.ext_iff,zero_mul,one_mul,zero_sub,zero_add] at m
  apply Prod.ext <;> apply Num4.ext <;> simp only [zeroJ] <;> omega

end Seeker.Split044
