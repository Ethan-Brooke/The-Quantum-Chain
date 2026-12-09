/-
Seeker · Occurrence and the same-word boundary · 8 December 2026.
Ported from the checked ReachWord and DownstreamProfile proofs using only
the original quarter-turn world. This says nothing about failed trials.
-/
import Definitions.Def_APFOne_TheQuarterTurnOneWorldAWaysNumberTurnedPlaceByPlaceAndTicksThatReadQuarterTurnLinks

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.Quarter (StQ stepQO actQO)
namespace APFOne.RetainedEntries

theorem memoryStepQ {g h : Ctx} (f : Fr g h) (x : StQ g) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : (actQO f x).1.1.1 k = true := by
  have up (j : TiedGrid.Rc) : Function.update x.1.1.1 j true k = true := by
    by_cases e : k = j
    · subst k; exact Function.update_self ..
    · rw [Function.update_of_ne e,a]
  cases f with
  | marks | knockBoth => exact a
  | grid _ t =>
    cases t with
    | mk | mkPair => exact up _
    | tick1 | tick2 | rd | rdPair => exact a

theorem persistent {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) : y.1.1.1 k = true := by
  induction w with
  | nil => cases run; exact a
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    exact ih tail (memoryStepQ f _ _ a)



theorem memoryStep {g h : Ctx} (f : Fr g h) {x y : StQ g} (same : x.1.1.1 = y.1.1.1 ∧ x.2 = y.2) :
    (actQO f x).1.1.1 = (actQO f y).1.1.1 ∧ (actQO f x).2 = (actQO f y).2 := by
  rcases x with ⟨⟨⟨bx,X⟩,U,V⟩,mx⟩
  rcases y with ⟨⟨⟨byy,Y⟩,R,S⟩,myy⟩
  change bx = byy ∧ mx = myy at same
  obtain ⟨rfl,rfl⟩ := same
  cases f with
  | marks _ k => cases k <;> exact ⟨rfl,rfl⟩
  | knockBoth => exact ⟨rfl,rfl⟩
  | grid _ k => cases k <;> exact ⟨rfl,rfl⟩

theorem memoryRun {g h : Ctx} (w : Word Fr g h) {x y : StQ g} {u v : StQ h}
    (same : x.1.1.1 = y.1.1.1 ∧ x.2 = y.2) (a : Executes stepQO w x u) (b : Executes stepQO w y v) :
    u.1.1.1 = v.1.1.1 ∧ u.2 = v.2 := by
  induction w with
  | nil => cases a; cases b; exact same
  | cons f w ih =>
    obtain ⟨_,⟨_,rfl⟩,leftRun⟩ := a
    obtain ⟨_,⟨_,rfl⟩,rightRun⟩ := b
    exact ih (memoryStep f same) leftRun rightRun



theorem excludesBlank {g h : Ctx} (w : Word Fr g h) {x : StQ g} {y : StQ h}
    (run : Executes stepQO w x y) (k : TiedGrid.Rc)
    (a : x.1.1.1 k = true) (blank : StQ h) (absent : blank.1.1.1 k = false) :
    y ≠ blank := by
  intro e
  subst y
  exact Bool.false_ne_true (absent.symm.trans (persistent w run k a))

end APFOne.RetainedEntries
