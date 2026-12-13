/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_syntax_statements_for_matched_circuit_tests
title: Syntax in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Syntax151.lean and its original source and build records.
statement: The read-preserving redrawing can be appended to the named original service. Both histories below share that actual service and have the same whole price.
-/
import Definitions.Def_APFSeeker_TheSyntaxForMatchedCircuitTests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Cells151 (residual)

namespace Seeker.Syntax151

theorem runs (s : Room) : Executes step wire s (redraw s) :=
  ⟨redraw s,⟨trivial,(Tap150.postAction term s).symm⟩,rfl⟩

theorem cost : charge wire ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (Tap150.post term) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem rawDiff (s : Room) : redraw s ≠ s := by
  intro eq
  have self := congrArg (fun x : Room => x.2.1 0) eq
  change Form.cross (.cross (s.2.1 0)) = s.2.1 0 at self
  have size := congrArg sizeOf self
  simp at size
  omega

theorem agrees (s : Room) : ReturnTest.agrees s (redraw s) := by
  refine ⟨rfl,?_, fun _ => rfl⟩
  intro i
  fin_cases i
  · change value (s.2.1 0) = !(!(value (s.2.1 0)))
    simp
  · rfl

theorem equivalent (C : NNReal) (s : Room) :
    InClass C gTwo s = InClass C gTwo (redraw s) ∧ residual C s = residual C (redraw s) := by
  have eq := ReturnTest.agree_gives_same_profile C _ _ (agrees s)
  refine ⟨eq,?_⟩
  funext u
  apply propext
  rw [Cells151.residualIff,Cells151.residualIff,eq]

theorem extend (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord)
    (s : Room) (h : Complete C hr b w s) : Complete C hr b (w.append wire) (redraw s) := by
  obtain ⟨prefixRun,ad,task,paid,bill,_⟩ := h
  have go := (executes_append step w wire (launch b) (redraw s)).2 ⟨s,prefixRun,runs s⟩
  have total : charge (w.append wire) = keys := by rw [charge_append,paid,Finset.union_eq_left.mpr cost]
  have cls : Return.cls C s = Return.cls C (redraw s) := Quot.sound (equivalent C s).1
  refine ⟨go,⟨⟨_,go⟩,?_⟩,?_,total,?_,?_⟩
  · have old := ad.2
    change calibration gTwo (charge w) ≤ cap C gTwo at old
    change calibration gTwo (charge _) ≤ cap C gTwo
    simpa only [total,paid] using old
  · intro d hd
    rw [← cls]
    exact task d hd
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ go,total]

/-- The read-preserving redrawing can be appended to the named original service.
Both histories below share that actual service and have the same whole price. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧
    let w := Domain089.serveThenSettle89
    let s := Trial150.home
    Complete C hr b w s ∧ Complete C hr b (w.append wire) (redraw s) ∧
    redraw s ≠ s ∧ InClass C gTwo s = InClass C gTwo (redraw s) ∧
    residual C s = residual C (redraw s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,ad,paid,bill,task,_⟩ :=
    Domain089.namedFirst89 C hc hr b
  have baseline : Complete C hr b Domain089.serveThenSettle89 Trial150.home := by
    refine ⟨served,ad,task,paid,bill,?_⟩
    intro t u
    rw [Close124.fitsAfter C _ served,paid]
  exact ⟨(HeldGrid138.named C hc hr b k).1,baseline,extend C hr b _ _ baseline,
    rawDiff _,equivalent C _⟩

end Seeker.Syntax151
