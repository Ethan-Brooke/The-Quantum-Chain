import LoadedResult

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site low high)

namespace APFOne.GeometricPackets

abbrev Amp := IndependentInlet.Amp

/-- Multiplication by i, used only to state the output. -/
def quarter (b : Amp) : Amp := (-b.2,b.1)

def packed (a b : Amp) : TwoWays.Joint2 := (⟨a.1,a.2,0,0⟩,⟨b.1,b.2,0,0⟩)

def corner (x y z : ℤ) : V3 := ⟨x,y,z⟩

/-- Only signed copies of a single source appear at each occupied site. -/
def aligned (a b : Amp) (q : V3) : TwoWays.Joint2 :=
  if q = low then packed a (-a) else if q = high then packed (-a) (-a)
  else if q = corner (-1) 1 1 then packed (-b) (-b)
  else if q = corner 1 (-1) (-1) then packed b (-b) else zeroJ

/-- The second geometry again contains only signed copies of an unturned
source. Its two B packets are on paths with coefficient i at the named site. -/
def offset (a b : Amp) (p : V3) : TwoWays.Joint2 :=
  if p = corner (-1) 1 1 then packed a a
  else if p = corner 1 (-1) (-1) then packed (-a) a
  else if p = corner (-1) 1 (-1) then packed (-b) b
  else if p = corner 1 1 (-1) then packed (-b) (-b) else zeroJ

/-- One earlier grid for both schedules. Swapping the way indices only
transposes the two-way array. It introduces no complex phase. -/
def source (a b : Amp) : JField := fun p q =>
  if p = site then aligned a b q else if q = site then swapJ (offset a b p) else zeroJ

def flight (first : Bool) (F : JField) : JField :=
  if first then tickFirst 0 (tickFirst 2 (tickFirst 1 F)) else LoadedInlet.fly F

theorem site_empty (a b : Amp) : source a b site site = zeroJ := rfl

/-- Both calculations use the same source field. The relative quarter
turn arises in the three grid ticks along the second spatial routing. -/
theorem local_landing (a b : Amp) (s : Bool) :
    flight s (source a b) site site = IndependentInlet.landed a (if s then quarter b else b) := by
  cases s <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [flight,LoadedInlet.fly,tickFirst,tickSecond,swapJ,
      MarkGrid.tickField,MarkWorld.relay,MarkGrid.ahead,MarkGrid.behind,source,
      aligned,offset,corner,packed,quarter,low,high,site,V3.mk.injEq,zeroJ,
      IndependentInlet.landed,IndependentInlet.fromFirst,IndependentInlet.fromSecond,TwoWays.jadd,nadd] <;> ring

theorem native_turn (b : Amp) :
    IndependentInlet.fromSecond (quarter b) = TwoWays.jquarter (IndependentInlet.fromSecond b) := by
  apply Prod.ext <;> apply Num4.ext <;>
    simp [IndependentInlet.fromSecond,quarter,TwoWays.jquarter,TwoWays.quarter]

theorem quarter_squared (b : Amp) : quarter (quarter b) = -b := by
  apply Prod.ext <;> simp [quarter]

/-- The first input's contribution stays fixed; the other undergoes the
original Paper 6 signed turn inside the field arriving at the writer. -/
theorem relative_native_turn (a b : Amp) :
    flight true (source a b) site site =
      TwoWays.jadd (IndependentInlet.fromFirst a) (TwoWays.jquarter (IndependentInlet.fromSecond b)) := by
  rw [local_landing]
  exact congrArg (TwoWays.jadd (IndependentInlet.fromFirst a)) (native_turn b)

/-- On the two tested controls the local joint is exactly the one used in
the previously verified three-address B06 service proof. -/
theorem original_local_joint (s : Bool) :
    flight s (source (1,1) (1,1)) site site = LoadedInlet.fly (LoadedResult.sourceField s) site site := by
  rw [local_landing]
  change _ = LoadedInlet.fly (IndependentInlet.emit _ _) site site
  rw [(IndependentInlet.transport _ _).2]
  cases s <;> rfl

end APFOne.GeometricPackets
#print axioms APFOne.GeometricPackets.site_empty
#print axioms APFOne.GeometricPackets.local_landing
#print axioms APFOne.GeometricPackets.original_local_joint
#print axioms APFOne.GeometricPackets.relative_native_turn
#print axioms APFOne.GeometricPackets.quarter_squared
