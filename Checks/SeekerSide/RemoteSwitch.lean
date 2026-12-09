import RemotePartition

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.PortExchange
open APFOne.TicksBeforePair (site low high)
namespace APFOne.RemoteSwitch

/-- An address-controlled exchange of existing whole joints on two owners.
    The books and the two modulator memories remain attached to their owner. -/
def redirect (F G : JField) : JField := fun p q =>
  if (p,q) ∈ RemotePartition.apertures then G p q else F p q

def exchange (x : PairState) : PairState :=
  (((x.1.1.1,redirect x.1.1.2 x.2.1.2),x.1.2),
   ((x.2.1.1,redirect x.2.1.2 x.1.1.2),x.2.2))

private theorem restore (F G : JField) : redirect (redirect F G) (redirect G F) = F := by
  funext p q
  by_cases h : (p,q) ∈ RemotePartition.apertures <;> simp [redirect,h]

theorem reversible (x : PairState) : exchange (exchange x) = x := by
  apply Prod.ext <;> apply Prod.ext
  · exact Prod.ext rfl (restore _ _)
  · rfl
  · exact Prod.ext rfl (restore _ _)
  · rfl

def empty (m : ReferenceEmitter.Marks) : St gTwo := LoadedInlet.blank m (fun _ _ => zeroJ)
def taken (x : St gTwo) (m : ReferenceEmitter.Marks) : St gTwo := LoadedInlet.blank m (RemotePartition.takeField x.1.2)

theorem with_empty (x : St gTwo) (m : ReferenceEmitter.Marks) :
    exchange (x,empty m) = (RemotePartition.keep x,taken x m) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext p q
        by_cases h : (p,q) ∈ RemotePartition.apertures <;>
          simp [exchange,empty,taken,LoadedInlet.blank,redirect,RemotePartition.takeField,h]
    · rfl

private def rightWord : LocalSchedule → Word Fr gTwo gTwo
  | .stop => .nil _
  | .left _ tail => rightWord tail
  | .right w tail => w.append (rightWord tail)

private theorem right_run (s : LocalSchedule) (x y : PairState) (run : s.run x y) :
    Executes step (rightWord s) x.2 y.2 := by
  induction s generalizing x y with
  | stop => exact congrArg Prod.snd run
  | left w tail ih => obtain ⟨z,_,rest⟩ := run; exact ih (z,x.2) y rest
  | right w tail ih =>
    obtain ⟨z,go,rest⟩ := run
    exact (executes_append step _ _ _ _).mpr ⟨z,go,ih _ _ rest⟩

private theorem unique {g h : Ctx} (w : Word Fr g h) (x : St g) (y z : St h)
    (hy : Executes step w x y) (hz : Executes step w x z) : y = z := by
  induction w with
  | nil => exact hy.symm.trans hz
  | cons f tail ih =>
    obtain ⟨_,⟨_,rfl⟩,stuff⟩ := hy
    obtain ⟨_,⟨_,rfl⟩,other⟩ := hz
    exact ih _ _ _ stuff other

/-- One of the selected whole cells is empty on the unturned trial and
    contains amplitude 2 on the turned trial for the same physical source. -/
theorem donor_distinct (a : Bool) (m : ReferenceEmitter.Marks) :
    taken (WriterBoundary.arrival false a) m ≠ taken (WriterBoundary.arrival true a) m := by
  intro eq
  have h := congrArg (fun z : St gTwo => (z.1.2 low high).2.r) eq
  change (0 : ℤ) = 2 at h
  omega

/-- A fixed interleaving of independent native B06 words cannot perform
    these six switches, even on just the two actual runs with one blank donor. -/
theorem no_independent_exchange (s : LocalSchedule) (a : Bool) (m : ReferenceEmitter.Marks) :
    ¬ ∀ r : Bool, let x := WriterBoundary.arrival r a
      s.run (x,empty m) (exchange (x,empty m)) := by
  intro go
  have run (r : Bool) := right_run s _ _ (go r)
  have view (r : Bool) : Executes step (rightWord s) (empty m) (taken (WriterBoundary.arrival r a) m) := by
    have h := run r
    rw [with_empty] at h
    exact h
  exact donor_distinct a m (unique _ _ _ _ (view false) (view true))

end APFOne.RemoteSwitch
#print axioms APFOne.RemoteSwitch.reversible
#print axioms APFOne.RemoteSwitch.with_empty
#print axioms APFOne.RemoteSwitch.donor_distinct
#print axioms APFOne.RemoteSwitch.no_independent_exchange
