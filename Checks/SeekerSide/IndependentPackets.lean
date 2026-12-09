import NativePreparation
import LocalInlet
import CornerScalar

set_option autoImplicit false
set_option maxRecDepth 20000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFMark.Inside APFOne.TurnWriter APFOne.RelativeRecombination APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site low high)

namespace APFOne.IndependentInlet

def lowB : V3 := ⟨-1,1,-1⟩
def highB : V3 := ⟨1,-1,1⟩

/-- The low/high packets see only the first source. The other two sites see
only the second source, with fixed signs and quarter turns set by the flight. -/
def rowPackets (n m : Num4) (q : V3) : Num4 :=
  if q = low then ⟨n.r,n.x,0,0⟩ else
  if q = high then ⟨-n.y,-n.z,0,0⟩ else
  if q = lowB then ⟨m.x,-m.r,0,0⟩ else
  if q = highB then ⟨-m.z,m.y,0,0⟩ else ⟨0,0,0,0⟩

private theorem adds (n m : Num4) :
    MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1 (rowPackets n m))) site = nadd n m := by
  cases n; cases m
  apply Num4.ext <;>
    norm_num [nadd,MarkGrid.tickField,MarkWorld.relay,rowPackets,MarkGrid.behind,MarkGrid.ahead,
      site,low,high,lowB,highB,V3.mk.injEq]
  all_goals ring

abbrev Amp := ℤ × ℤ

def amplitude (s : APFMark.Inside.St modulator) : Amp :=
  (signZ ((readsCell s).2 3),signZ ((readsCell s).2 7))

def fromFirst (a : Amp) : TwoWays.Joint2 :=
  (⟨a.1,a.2,a.1,a.2⟩,⟨-a.1,-a.2,a.1,a.2⟩)

def fromSecond (b : Amp) : TwoWays.Joint2 :=
  (⟨-b.1,-b.2,b.1,b.2⟩,⟨-b.1,-b.2,-b.1,-b.2⟩)

def emit (a b : Amp) : JField := fun p q =>
  if p = site then
    (rowPackets (fromFirst a).1 (fromSecond b).1 q,rowPackets (fromFirst a).2 (fromSecond b).2 q)
  else zeroJ

def landed (a b : Amp) := TwoWays.jadd (fromFirst a) (fromSecond b)

theorem transport (a b : Amp) :
    emit a b site site = zeroJ ∧ LoadedInlet.fly (emit a b) site site = landed a b := by
  constructor
  · simp [emit,rowPackets,zeroJ,low,high,lowB,highB,site]
  · change (MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (emit a b site q).1))) site,
      MarkGrid.tickField 0 (MarkGrid.tickField 2 (MarkGrid.tickField 1
        (fun q => (emit a b site q).2))) site) = _
    simp only [emit,if_true,adds,landed,TwoWays.jadd]

/-- The unchanged native parity filter retains the sum of the two arriving
amplitudes and the complementary branch retains their difference. -/
theorem analysed_by_flight (a b : Amp) :
    gainPair false (landed a b) = CornerScalar.joint (a.1+b.1,a.2+b.2) TwoWays.singlet ∧
    gainPair true (landed a b) =
      (⟨a.1-b.1,a.2-b.2,0,0⟩,⟨0,0,a.1-b.1,a.2-b.2⟩) := by
  constructor <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [gainPair,landed,TwoWays.jadd,nadd,fromFirst,fromSecond,CornerScalar.joint,
      CornerScalar.num,TwoWays.cmul,TwoWays.singlet] <;> ring

noncomputable def fraction (j : TwoWays.Joint2) : ℝ :=
    (APFSib.JointBridge.jweight (gainPair false j) : ℝ) / (APFSib.JointBridge.jweight j : ℝ)

def packet (x : St gTwo) := emit (amplitude (firstOf x.2)) (amplitude (secondOf x.2))

theorem local_response (x : St gTwo) :
    fraction (LoadedInlet.fly (packet x) site site) = NativePreparation.equalSum (NativePreparation.original x) := by
  rw [NativePreparation.original_response,SibCoherentCarrier.equal_sum_on_every_input]
  unfold packet
  rw [(transport _ _).2]
  let a := RelativeRead.outs (firstOf x.2)
  let b := RelativeRead.outs (secondOf x.2)
  change fraction (landed (signZ a.1,signZ a.2) (signZ b.1,signZ b.2)) =
    ((signOf a.1+signOf b.1)^2+(signOf a.2+signOf b.2)^2)/8
  have allCases (u v : Bool × Bool) :
      fraction (landed (signZ u.1,signZ u.2) (signZ v.1,signZ v.2)) =
        ((signOf u.1+signOf v.1)^2+(signOf u.2+signOf v.2)^2)/8 := by
    rcases u with ⟨x,y⟩; rcases v with ⟨z,w⟩
    cases x <;> cases y <;> cases z <;> cases w <;>
      norm_num [fraction,APFSib.JointBridge.jweight,weight,gainPair,landed,TwoWays.jadd,nadd,
        fromFirst,fromSecond,signZ,signOf]
  exact allCases a b

/-- The transport is a single common admitted preparatory word once the four
independent packets have been supplied upstream. -/
theorem actual_flight (x : St gTwo) :
    Executes step SourceHandoff.ingress (LoadedInlet.blank x.2 (packet x))
      (LoadedInlet.blank x.2 (LoadedInlet.fly (packet x))) ∧ charge SourceHandoff.ingress = ∅ :=
  ⟨⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,SourceHandoff.free⟩

end APFOne.IndependentInlet
#print axioms APFOne.IndependentInlet.transport
#print axioms APFOne.IndependentInlet.analysed_by_flight
#print axioms APFOne.IndependentInlet.local_response
#print axioms APFOne.IndependentInlet.actual_flight
