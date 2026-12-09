import C47Prior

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
namespace Seeker.Pull048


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
open Seeker.CoreTest Seeker.ClosureTest Seeker.ReturnForm APFOne.TubeForm Seeker.Tube038 Seeker.Fixed039 Seeker.Round041 Seeker.Kernel042 Seeker.Spectrum043 Seeker.Split044 Seeker.Reuse045 Seeker.Lift046 Seeker.Filter047

open APFPaper6.TwoWays (Joint2)

def ordered48 (i k : ℕ) : Prop :=
  (i % 137438953472 = 132253644679 ∧ k % 68719476736 = 4311314058) ∨
  (i % 137438953472 = 137200805671 ∧ k % 68719476736 = 20793790966) ∨
  (i % 17179869184 = 2529749653 ∧ k % 137438953472 = 90561971223)

def permitted48 (i k : ℕ) : Prop :=
  6 ∣ i ∧ 6 ∣ k ∧ (ordered48 (i/6) (k/6) ∨ ordered48 (k/6) (i/6))

theorem length48 {i k : ℕ} (h : permitted48 i k) :
    15178497918 ≤ i ∧ 15178497918 ≤ k ∧
    543371827338 ≤ max i k ∧ 558550325256 ≤ i+k := by
  obtain ⟨_,_,w⟩ := h
  unfold ordered48 at w
  omega

def bit48 (a : Amp) : Amp := (a.1 % 4294967296,a.2 % 4294967296)
def highRows48 : List Pair47 :=
  [((1,0),(1013725586,2563575342)),((1,0),(2898222220,3489467262)),
   ((1,0),(3989128862,1417915906)),((1013725586,2563575342),(1,0)),
   ((2898222220,3489467262),(1,0)),((3989128862,1417915906),(1,0))]

def refined48 (f : Pair47) :=
  ∃ (p q : Amp) (g : Pair47), p ≠ (0,0) ∧ q ≠ (0,0) ∧
    times47 p f = times47 q g ∧ (bit48 g.1,bit48 g.2) ∈ highRows48

theorem down48 {f : Pair47} (h : refined48 f) : refined47 f := by
  obtain ⟨p,q,g,hp,hq,e,t⟩ := h
  have dec : ∀ z ∈ highRows48, (fine47 z.1,fine47 z.2) ∈ highRows47 := by decide +kernel
  have key : ∀ z : Amp, fine47 (bit48 z) = fine47 z := by
    intro z
    apply Prod.ext <;> simp only [fine47,bit48] <;> omega
  have ok := dec _ t
  simp only [key] at ok
  exact ⟨p,q,g,hp,hq,e,ok⟩

def long48 : Prop :=
  ∀ i k, 6 ∣ i → 6 ∣ k → det42 (mat42 i k) = (0,0) →
    permitted48 i k ∧ refined48 (mat42 i k).1

theorem oldGate48 (h : long48) : long47 := by
  intro i k a b z
  obtain ⟨⟨_,_,s⟩,t⟩ := h i k a b z
  refine ⟨⟨a,b,?_⟩,down48 t⟩
  unfold ordered48 at s
  unfold ordered47
  omega

def wait48 : ℕ → Joint2 → Joint2
  | 0, j => j
  | n+1, j => back42 0 6 (wait48 n j)

def generated48 (l : Joint2) : Prop :=
  ∃ (w : Memory) (c : Bool) (n r s u v d : ℕ),
    6 ∣ r ∧ 6 ∣ s ∧ 6 ∣ u ∧ 6 ∣ v ∧ r ≤ 1866 ∧ s ≤ 1866 ∧ u ≤ 1866 ∧ v ≤ 1866 ∧
    l = back42 u v (wait48 d (back42 r s (returned w c n)))

def twoPrior48 : Prop :=
  ∀ (l : Joint2), generated48 l → ∀ (f : Pair47), refined48 f →
    dot47 f (vec47 l) ≠ (0,0)

theorem forbidden48 (small : twoPrior48) (i k : ℕ) (l : Joint2)
    (f : refined48 (mat42 i k).1) (no : back42 i k l = zeroJ) : ¬ generated48 l := by
  intro h
  exact small l h _ f ((rows42 i k l).1.symm.trans (by rw [no]; rfl))

def pull48 (i k : ℕ) (f : Pair47) : Pair47 :=
  let M := mat42 i k
  (mul42 f.1 M.1.1 + mul42 f.2 M.2.1, mul42 f.1 M.1.2 + mul42 f.2 M.2.2)

theorem pairing48 (i k : ℕ) (j : Joint2) (f : Pair47) :
    dot47 f (vec47 (back42 i k j)) = dot47 (pull48 i k f) (vec47 j) := by
  have a := rows42 i k j
  simp only [dot47,vec47,a.1,a.2,pull48]
  apply Prod.ext <;> simp [mul42] <;> ring

theorem repeatMatrix48 : mat42 0 6 = (((-2,-2),(0,0)),((0,0),(0,-4))) := by
  have a := lookup42 0 (by left; rfl)
  have b := lookup42 6 (by right; left; rfl)
  unfold mat42
  rw [a.1,a.2,b.1,b.2]
  rfl

theorem repeat48 (j : Joint2) : vec47 (back42 0 6 j) =
    times47 (-2,-2) (upper39 j,mul42 (1,1) (lower39 j)) ∧
    vec47 (back42 0 6 j) = vec47 (advance39 j) := by
  have h := rows42 0 6 j
  dsimp only at h
  rw [repeatMatrix48] at h
  simp only [vec47,h.1,h.2]
  constructor <;> apply Prod.ext <;> apply Prod.ext <;>
    simp [times47,mul42,advance39,upper39,lower39,FieldNetwork.opposed] <;> ring

theorem zeroSlot48 (j : Joint2) (h : live42 j) : back42 0 0 j = j := by
  unfold back42
  rw [begins42]
  simp [onlyAtJ,h.1]

end Seeker.Pull048
