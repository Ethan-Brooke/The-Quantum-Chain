import RemoteTrial

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.FieldContinuation (terminal)
open APFOne.SpatialReceiver (ports signal reference port)
open APFOne.WriterBoundary (addField)
namespace APFOne.ReceiverKernel

/-- Superpose two fields. The first state supplies the sole book and mark memory. -/
def together {g : Ctx} (x y : St g) : St g := ((x.1.1,addField x.1.2 y.1.2),x.2)

private theorem ticks (k : Fin 3) (F G : JField) :
    tickFirst k (addField F G) = addField (tickFirst k F) (tickFirst k G) ∧
    tickSecond k (addField F G) = addField (tickSecond k F) (tickSecond k G) := by
  constructor <;> funext p q <;> apply Prod.ext <;> apply Num4.ext <;>
    simp [addField,TwoWays.jadd,nadd,tickFirst,tickSecond,swapJ,MarkGrid.tickField,MarkWorld.relay] <;> ring

private theorem turned (F G : JField) :
    turnField (addField F G) = addField (turnField F) (turnField G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [addField,TwoWays.jadd,nadd,turnField,turnJ,turnInPlace,uTurn,qmul] <;> ring

private theorem maker (w s : Bool) (p : V3) (F G : JField) :
    madeF w p s (addField F G) = addField (madeF w p s F) (madeF w p s G) := by
  funext a b
  cases w <;> cases s <;> by_cases h : a=p <;> by_cases e : b=p <;>
    simp [madeF,madeFirstF,madeSecondF,h,e,addField,TwoWays.jadd,nadd,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

private theorem made_pair (p : V3) (s : Bool) (F G : JField) :
    madePairF p s (addField F G) = addField (madePairF p s F) (madePairF p s G) := by
  funext a b
  by_cases here : a=p ∧ b=p
  · rcases here with ⟨rfl,rfl⟩
    simp only [madePairF,onlyAtJ,addField,and_self,if_true]
    exact WriterBoundary.gain_add s _ _
  · simp [madePairF,onlyAtJ,addField,here,zeroJ,TwoWays.jadd,nadd]

private theorem fragment {g h : Ctx} (f : Fr g h) (x y : St g) :
    act f (together x y) = together (act f x) (act f y) := by
  cases f with
  | marks _ _ => rfl
  | knockBoth _ => exact Prod.ext (Prod.ext rfl (turned _ _)) rfl
  | grid _ f =>
    cases f with
    | rd | rdPair => rfl
    | tick1 => exact Prod.ext (Prod.ext rfl (ticks _ _ _).1) rfl
    | tick2 => exact Prod.ext (Prod.ext rfl (ticks _ _ _).2) rfl
    | mk w p s => exact Prod.ext (Prod.ext rfl (maker w s p _ _)) rfl
    | mkPair p s => exact Prod.ext (Prod.ext rfl (made_pair p s _ _)) rfl

theorem word_add {g h : Ctx} (w : Word Fr g h) (x y : St g) :
    terminal w (together x y) = together (terminal w x) (terminal w y) := by
  induction w with
  | nil => rfl
  | cons f rest ih =>
    change terminal rest (act f (together x y)) = together (terminal rest (act f x)) (terminal rest (act f y))
    rw [fragment,ih]

def referenceOnly (a : Bool) : St gTwo :=
  (((GridFollower.terminal false a).1.1,ports zeroJ reference),(GridFollower.terminal false a).2)

private theorem add_zero (j : TwoWays.Joint2) : TwoWays.jadd j zeroJ = j ∧ TwoWays.jadd zeroJ j = j := by
  rcases j with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp [TwoWays.jadd,nadd,zeroJ]

theorem actual_sum (r a : Bool) :
    SpatialReceiver.loaded r a = together (referenceOnly a) (GridFollower.terminal r a) := by
  refine Prod.ext ?_ rfl
  refine Prod.ext rfl ?_
  change ports (signal r) reference = addField (ports zeroJ reference) (GridFollower.terminal r a).1.2
  rw [SpatialReceiver.actual_signal]
  funext p q
  by_cases hf : q = site <;> by_cases h : p = site <;> by_cases hp : p = port <;>
    simp [ports,addField,hf,h,hp,show port ≠ site from by decide +kernel,(add_zero _).1,(add_zero _).2]

/-- Any receiver word that extinguishes each no-packet input leaves exactly
    the same raw state on the two returned-packet inputs. This is about its
    total evaluated action; possible/blocked executions are separate. -/
theorem erased_controls {h : Ctx} (a : Bool) (w : Word Fr gTwo h)
    (dark : ∀ r, (terminal w (GridFollower.terminal r a)).1.2 = fun _ _ => zeroJ) :
    terminal w (SpatialReceiver.loaded false a) = terminal w (SpatialReceiver.loaded true a) := by
  rw [actual_sum,actual_sum,word_add,word_add]
  exact Prod.ext (Prod.ext rfl (congrArg (addField (terminal w (referenceOnly a)).1.2) ((dark false).trans (dark true).symm))) rfl

end APFOne.ReceiverKernel
#print axioms APFOne.ReceiverKernel.word_add
#print axioms APFOne.ReceiverKernel.actual_sum
#print axioms APFOne.ReceiverKernel.erased_controls
