import BlankDonor
import GridInterface

/-! Paper 37 supplement v0.17, line 233 asks for an admitted physical readout.
The codebank's fp4_process_defender.py distinguishes a common merge from differing
subsequent responses. The installed Paper 6 way and pair makings retain only
the projected row, column or localized pair. We use their actual open predicates.
FieldContinuation.terminal is the algebraic word action even when a guard fails. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 600000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.LocalInterleavings
namespace APFOne.DarkBranch

private theorem no_part (s : Bool) (v : Num4) (absent : ¬ MarkWorld.SideOpen s v) :
    MarkWorld.partOn s v = ⟨0,0,0,0⟩ := by
  cases s <;> simp [MarkWorld.SideOpen] at absent <;> simp [MarkWorld.partOn,absent.1,absent.2]

theorem way_projection (way : Bool) (p : V3) (s : Bool) (F : JField) (closed : ¬ openAt way p s F) :
    madeF way p s F = fun _ _ => zeroJ := by
  classical
  funext a b
  cases way with
  | false =>
    by_cases eq : b = p
    · subst b
      have absent : ¬ TwoWays.secondOpen s (F a p) := fun yes => closed ⟨a,yes⟩
      obtain ⟨u,v⟩ := not_or.mp absent
      simp [madeF,madeSecondF,TwoWays.gainSecond,no_part _ _ u,no_part _ _ v,zeroJ]
    · simp [madeF,madeSecondF,eq]
  | true =>
    by_cases eq : a = p
    · subst a
      have absent : ¬ TwoWays.firstOpen s (F p b) := fun yes => closed ⟨b,yes⟩
      cases s with
      | false =>
        have z : (F p b).2 = ⟨0,0,0,0⟩ := not_not.mp absent
        simp [madeF,madeFirstF,TwoWays.gainFirst,zeroJ,z]
      | true =>
        have z : (F p b).1 = ⟨0,0,0,0⟩ := not_not.mp absent
        simp [madeF,madeFirstF,TwoWays.gainFirst,zeroJ,z]
    · simp [madeF,madeFirstF,eq]

private theorem failed_step {g h : Ctx} (f : Fr g h) {x y : St g}
    (same : GridInterface.SameMemory x y) (ok : runs f x) (blocked : ¬ runs f y) :
    BlankDonor.Dark (act f y) := by
  classical
  rcases x with ⟨⟨bx,F⟩,mx⟩
  rcases y with ⟨⟨byy,G⟩,my⟩
  rcases same with ⟨rfl,rfl⟩
  cases f with
  | marks a f => exact (blocked ok).elim
  | knockBoth g => exact (blocked ok).elim
  | grid b f =>
    cases f with
    | rd | rdPair | tick1 | tick2 => exact (blocked ok).elim
    | mk way p s => exact way_projection way p s G blocked
    | mkPair p s =>
      have empty : gainPair s (G p p) = zeroJ := not_not.mp blocked
      change onlyAtJ p p (gainPair s (G p p)) = fun _ _ => zeroJ
      rw [empty]
      funext a b
      simp [onlyAtJ]

private theorem same_next {g h : Ctx} (f : Fr g h) {x y : St g}
    (same : GridInterface.SameMemory x y) (a : runs f x) (b : runs f y) :
    GridInterface.SameMemory (act f x) (act f y) :=
  GridInterface.word_memory (Word.single f) same ⟨_,⟨a,rfl⟩,rfl⟩ ⟨_,⟨b,rfl⟩,rfl⟩

/-- If the word succeeds on x and is rejected on y with equal initial books
and marks, its algebraic terminal field on y vanishes at every pair of sites. -/
theorem blocked_zero {g h : Ctx} (w : Word Fr g h) {x y : St g} {u : St h}
    (same : GridInterface.SameMemory x y) (go : Executes step w x u)
    (blocked : ¬ ∃ v, Executes step w y v) : BlankDonor.Dark (FieldContinuation.terminal w y) := by
  classical
  induction w with
  | nil => exact (blocked ⟨y,rfl⟩).elim
  | cons f tail ih =>
    obtain ⟨_,⟨hx,rfl⟩,rest⟩ := go
    change BlankDonor.Dark (FieldContinuation.terminal tail (act f y))
    by_cases hy : runs f y
    · have noTail : ¬ ∃ v, Executes step tail (act f y) v := by
        rintro ⟨v,run⟩
        exact blocked ⟨v,_,⟨hy,rfl⟩,run⟩
      exact ih (same_next f same hx hy) rest noTail
    · exact BlankDonor.unguarded tail (failed_step f same hx hy)

/-- Conversely, two nonzero formal images with equal starting memories cannot
be separated by success versus failure of this one word. -/
theorem same_admission {g h : Ctx} (w : Word Fr g h) {x y : St g}
    (same : GridInterface.SameMemory x y)
    (liveX : ¬ BlankDonor.Dark (FieldContinuation.terminal w x))
    (liveY : ¬ BlankDonor.Dark (FieldContinuation.terminal w y)) :
    (∃ u, Executes step w x u) ↔ ∃ v, Executes step w y v := by
  classical
  constructor
  · rintro ⟨u,go⟩
    by_contra blocked
    exact liveY (blocked_zero w same go blocked)
  · rintro ⟨u,go⟩
    by_contra blocked
    exact liveX (blocked_zero w ⟨same.1.symm,same.2.symm⟩ go blocked)

def third : V3 × V3 := (⟨-1,1,1⟩,⟨1,1,1⟩)
theorem third_member : third ∈ RemotePartition.apertures := by decide +kernel
theorem third_live (r a : Bool) : (WriterBoundary.arrival r a).1.2 third.1 third.2 ≠ zeroJ := by
  cases r <;> cases a <;> decide +kernel

theorem no_third_load (r a : Bool) {donor : St gTwo} (blank : BlankDonor.Dark donor) (h : Frame) :
    ¬ ∃ (w : Word Move both h) (y : State h),
      Executes localStep w (WriterBoundary.arrival r a,donor) y ∧
      y.2.1.2 third.1 third.2 = (WriterBoundary.arrival r a).1.2 third.1 third.2 :=
  BlankDonor.impossible_at _ blank _ _ _ (third_live r a)

end APFOne.DarkBranch
#print axioms APFOne.DarkBranch.way_projection
#print axioms APFOne.DarkBranch.blocked_zero
#print axioms APFOne.DarkBranch.same_admission
#print axioms APFOne.DarkBranch.third_member
#print axioms APFOne.DarkBranch.third_live
#print axioms APFOne.DarkBranch.no_third_load
