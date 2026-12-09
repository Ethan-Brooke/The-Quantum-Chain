import PortService

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)

namespace APFOne.ReferenceJoin

abbrev finish (r a : Bool) := ServingMotion.finish (RouteService.cut r a)

/-- Test specification for a separately supplied, phase-aligned reference.
Only add the fields at the writer's site. This specifies no native fragment. -/
def reference := CornerScalar.joint (-2,-2) TwoWays.singlet
def sumAt (r a : Bool) := TwoWays.jadd ((finish r a).1.2 site site) reference

theorem sums (a : Bool) :
    sumAt false a = zeroJ ∧ sumAt true a = CornerScalar.joint (-2,0) TwoWays.singlet := by
  exact ⟨rfl,rfl⟩

/-- Any state supplied with the coherent sum would have an operational
difference under the original opposed writer. Books and marks are unrestricted. -/
theorem writer_on_sum (r a : Bool) (z : St gTwo) (sum : z.1.2 site site = sumAt r a) :
    runs (writer site) z ↔ r = true := by
  change gainPair false (z.1.2 site site) ≠ zeroJ ↔ _
  rw [sum]
  cases r <;> cases a <;> decide +kernel

private theorem unique_end {g h : Ctx} (u : Word Fr g h) {x : St g} {v z : St h}
    (left : Executes step u x v) (right : Executes step u x z) : v = z := by
  induction u with
  | nil => exact left.symm.trans right
  | cons f u ih =>
    obtain ⟨_,⟨_,rfl⟩,left⟩ := left
    obtain ⟨_,⟨_,rfl⟩,right⟩ := right
    exact ih left right

/-- Even obtaining just this local sum on the two literal field outputs
with the mark memory fixed cannot be implemented by one native unary word.
The test does not assume a particular remote field or endpoint book. -/
theorem no_unary_join (a : Bool) (w : Word Fr gTwo gTwo) :
    ¬ (∀ r, ∃ z : St gTwo, Executes step w (finish r a) z ∧ z.1.2 site site = sumAt r a) := by
  intro impl
  obtain ⟨z0,exec0,sum0⟩ := impl false
  obtain ⟨z1,exec1,sum1⟩ := impl true
  let test := w.append (Word.single (writer site))
  have scale_nonzero (r : Bool) : LoadedResult.scale r ≠ (0,0) := by cases r <;> decide +kernel
  have eq (r : Bool) :
      (∃ z, Executes step test (finish r a) z) ↔
      ∃ z, Executes step test (ServingMotion.finish (LoadedResult.target a)) z :=
    CornerScalar.word (LoadedResult.scale r) (scale_nonzero r) test (ServingMotion.finish (LoadedResult.target a))
  have ok := (writer_on_sum true a z1 sum1).mpr rfl
  have one : ∃ z, Executes step test (finish true a) z :=
    ⟨act (writer site) z1,(executes_append step _ _ _ _).mpr
      ⟨z1,exec1,_,⟨ok,rfl⟩,rfl⟩⟩
  obtain ⟨z,go⟩ := (eq false).mpr ((eq true).mp one)
  obtain ⟨v,ran,_,⟨allowed,_⟩,_⟩ := (executes_append step _ _ _ _).mp go
  obtain rfl := unique_end _ ran exec0
  exact Bool.false_ne_true ((writer_on_sum false a _ sum0).mp allowed)

end APFOne.ReferenceJoin
#print axioms APFOne.ReferenceJoin.sums
#print axioms APFOne.ReferenceJoin.writer_on_sum
#print axioms APFOne.ReferenceJoin.no_unary_join
