import RemotePartition

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TicksBeforePair (site)
namespace APFOne.RemoteTransport
open RemotePartition (Amp takeField)
open GeometricPackets (source flight)

/-- Three first-way ticks and three second-way ticks, each in the original cyclic order. -/
def gather (F : JField) := flight false (flight true F)
def signal (r : Bool) (F : JField) := gainPair false (gather (takeField (flight r F)) site site)

private def addF := WriterBoundary.addField
private def comb (a b : Amp) (F G : JField) :=
  addF (CornerScalar.field a F) (CornerScalar.field b G)

private theorem tick_add (k : Fin 3) (F G : JField) :
    tickFirst k (addF F G) = addF (tickFirst k F) (tickFirst k G) ∧
    tickSecond k (addF F G) = addF (tickSecond k F) (tickSecond k G) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [addF,WriterBoundary.addField,TwoWays.jadd,nadd,tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem tick_comb (k : Fin 3) (a b : Amp) (F G : JField) :
    tickFirst k (comb a b F G) = comb a b (tickFirst k F) (tickFirst k G) ∧
    tickSecond k (comb a b F G) = comb a b (tickSecond k F) (tickSecond k G) := by
  unfold comb
  constructor
  · rw [(tick_add k _ _).1,(CornerScalar.tick a k F).1,(CornerScalar.tick b k G).1]
  · rw [(tick_add k _ _).2,(CornerScalar.tick a k F).2,(CornerScalar.tick b k G).2]

private theorem flight_comb (r : Bool) (a b : Amp) (F G : JField) :
    flight r (comb a b F G) = comb a b (flight r F) (flight r G) := by
  cases r
  · change tickSecond 0 (tickSecond 2 (tickSecond 1 (comb _ _ _ _))) = _
    rw [(tick_comb 1 a b F G).2,(tick_comb 2 a b _ _).2,(tick_comb 0 a b _ _).2]
    rfl
  · change tickFirst 0 (tickFirst 2 (tickFirst 1 (comb _ _ _ _))) = _
    rw [(tick_comb 1 a b F G).1,(tick_comb 2 a b _ _).1,(tick_comb 0 a b _ _).1]
    rfl

private theorem take_comb (a b : Amp) (F G : JField) :
    takeField (comb a b F G) = comb a b (takeField F) (takeField G) := by
  funext p q
  by_cases h : (p,q) ∈ RemotePartition.apertures
  · simp [takeField,comb,addF,WriterBoundary.addField,CornerScalar.field,h]
  · simp [takeField,comb,addF,WriterBoundary.addField,CornerScalar.field,h,CornerScalar.joint,
      CornerScalar.num,TwoWays.cmul,TwoWays.jadd,nadd,zeroJ]

private theorem source_comb (a b : Amp) :
    source a b = comb a b (source (1,0) (0,0)) (source (0,0) (1,0)) := by
  funext p q
  simp only [source,comb,addF,WriterBoundary.addField,CornerScalar.field,
    GeometricPackets.aligned,GeometricPackets.offset]
  split_ifs <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [GeometricPackets.packed,swapJ,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,
      TwoWays.jadd,nadd,zeroJ]

private theorem linear (r : Bool) (a b : Amp) (F G : JField) :
    signal r (comb a b F G) = TwoWays.jadd (CornerScalar.joint a (signal r F)) (CornerScalar.joint b (signal r G)) := by
  simp only [signal,gather,flight_comb,take_comb]
  change gainPair false (TwoWays.jadd (CornerScalar.joint a _) (CornerScalar.joint b _)) = _
  rw [WriterBoundary.gain_add,CornerScalar.project,CornerScalar.project]

/-- A unit in the first input gives exactly the seed with rotation -i and
    gain two. The second input contributes zero to this particular making. -/
theorem basis (r : Bool) : signal r (source (1,0) (0,0)) = CornerScalar.joint (0,-2) TwoWays.singlet ∧
    signal r (source (0,0) (1,0)) = zeroJ := by cases r <;> decide +kernel

theorem source_signal (a b : Amp) (r : Bool) :
    signal r (source a b) = CornerScalar.joint (2*a.2,-2*a.1) TwoWays.singlet := by
  rw [source_comb a b,linear,(basis r).1,(basis r).2]
  apply Prod.ext <;> apply Num4.ext <;>
    simp [CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.singlet,TwoWays.jadd,nadd,zeroJ] <;> ring

end APFOne.RemoteTransport
#print axioms APFOne.RemoteTransport.basis
#print axioms APFOne.RemoteTransport.source_signal
