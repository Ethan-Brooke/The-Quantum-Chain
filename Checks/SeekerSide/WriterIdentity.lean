import Definitions.Def_APFOne_TheOccupantWhereTheCoupledStepLives

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.WriterIdentity
abbrev GridRec := APFPaper6.TiedGrid.Rc

/-- Inspect the existing fragment constructors for a pair writing event. -/
def gridWriter : {g h : GCtx} → APFPaper6.TiedGrid.Fr g h → Option GridRec
  | _, _, .mkPair c p u => some (APFPaper6.TiedGrid.pairRec c p u)
  | _, _, _ => none

def fragmentWriter : {g h : Ctx} → Fr g h → Option GridRec
  | _, _, .grid _ f => gridWriter f
  | _, _, _ => none

def containsWriter (r : GridRec) : {g h : Ctx} → Word Fr g h → Prop
  | _, _, .nil _ => False
  | _, _, .cons f w => fragmentWriter f = some r ∨ containsWriter r w

private theorem grid_step_flag {g h : GCtx} (f : APFPaper6.TiedGrid.Fr g h)
    (x : APFPaper6.TiedGrid.St) (c : GCtx) (p : V3) (u : Bool) :
    let r := APFPaper6.TiedGrid.pairRec c p u
    (APFPaper6.TiedGrid.act f x).1 r = true ↔ x.1 r = true ∨ gridWriter f = some r := by
  dsimp only
  cases f with
  | mkPair b v =>
    let r := APFPaper6.TiedGrid.pairRec c p u
    let t := APFPaper6.TiedGrid.pairRec g b v
    change Function.update x.1 t true r = true ↔ x.1 r = true ∨ some t = some r
    by_cases e : r = t
    · rw [e]; simp
    · rw [Function.update_of_ne e]; simp [Ne.symm e]
  | mk way place side =>
    let r := APFPaper6.TiedGrid.pairRec c p u
    change Function.update x.1 (APFPaper6.TiedGrid.wayRec way g place side) true r = true ↔ x.1 r = true ∨ (none : Option GridRec) = some r
    have distinct : r ≠ APFPaper6.TiedGrid.wayRec way g place side := by
      simp [r, APFPaper6.TiedGrid.pairRec, APFPaper6.TiedGrid.wayRec]
    rw [Function.update_of_ne distinct]
    simp
  | rd | rdPair | tick1 | tick2 => simp [APFPaper6.TiedGrid.act, gridWriter]

/-- In the assembled interpreter this is an iff for *every executed word*, including
    intermediate contexts, marks and coupled knocks. It does not assert word admission. -/
theorem endpoint_flag_iff {g h : Ctx} (w : Word Fr g h) (x : St g) (y : St h)
    (c : GCtx) (p : V3) (u : Bool) (run : Executes step w x y) :
    let r := APFPaper6.TiedGrid.pairRec c p u
    y.1.1 r = true ↔ x.1.1 r = true ∨ containsWriter r w := by
  dsimp only
  induction w with
  | nil =>
    subst y
    simp [containsWriter]
  | cons f w ih =>
    obtain ⟨z,⟨_,rfl⟩,hw⟩ := run
    have first : (act f x).1.1 (APFPaper6.TiedGrid.pairRec c p u) = true ↔
        x.1.1 (APFPaper6.TiedGrid.pairRec c p u) = true ∨
        fragmentWriter f = some (APFPaper6.TiedGrid.pairRec c p u) := by
      cases f with
      | grid _ f => exact grid_step_flag f x.1 c p u
      | marks | knockBoth => simp [fragmentWriter,act]
    rw [ih (act f x) y hw,first,or_assoc]
    rfl

theorem serving_word_has_no_pair_writer (c : GCtx) (p0 p : V3) (u : Bool) :
    ¬ containsWriter (APFPaper6.TiedGrid.pairRec c p u) (pKeepTwo p0).val.2 := by
  let r := APFPaper6.TiedGrid.pairRec c p u
  change ¬ ((none : Option GridRec) = some r ∨ none = some r ∨ False)
  simp

#print axioms endpoint_flag_iff
#print axioms serving_word_has_no_pair_writer
end APFOne.WriterIdentity
