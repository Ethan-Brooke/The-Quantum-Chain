/-
Seeker 075. Only the original tick acts. Single-source evaluations prove
where the two parts of the output come from. No extra operation is executed.
-/
import Definitions.Def_APFOne_TheTwoIncomingCellsOnTheSixthCyclicTickOfTheJoint
import Theorems.Thm_APFOne_the_opposed_slots_carry_their_relative_product_and_each_way_is_open_exactly_when_it_is_nonzero
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.TheHandOfAPlace APFOne.SixTicksHome APFOne.OpposedHome
namespace APFOne.IncomingSix

theorem original (j : Joint2) : paidPart (before j) = again j := by rfl

theorem eastOnly (F : JField) : fromCell east F = upper (paidPart F) := by rfl
theorem westOnly (F : JField) : fromCell west F = lower (paidPart F) := by rfl

theorem twoSources (F : JField) :
    paidPart F = ((fromCell east F).1, (fromCell west F).2) := by
  rw [eastOnly,westOnly]
  rfl

theorem eastCarries (r x y z : ℤ) :
    fromCell east (before (held r x y z)) =
      compareGain (opposedAtHome true (held r x y z)) := by
  rw [eastOnly,original,recurrence,firstFormula]
  apply Prod.ext <;> apply Num4.ext <;> simp [upper,held,compareGain]
  omega

theorem westCarries (r x y z : ℤ) :
    fromCell west (before (held r x y z)) = held 0 0 (4*z) (-4*y) := by
  rw [westOnly,original,recurrence]
  rfl

theorem sameKernel (r x y z : ℤ) :
    fromCell east (before (held r x y z)) = zeroJ ↔ r = 0 ∧ x = 0 := by
  rw [eastOnly,original,recurrence]
  constructor
  · intro e
    have u := congrArg (fun q : Joint2 => q.1.y) e
    have v := congrArg (fun q : Joint2 => q.1.z) e
    change 2*x-2*r = 0 at u
    change -2*r-2*x = 0 at v
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem control :
    fromCell east (before (held 0 0 16 0)) = zeroJ ∧
    fromCell east (before (held 0 16 16 0)) = held 32 (-32) 0 0 ∧
    fromCell west (before (held 0 0 16 0)) = held 0 0 0 (-64) ∧
    fromCell west (before (held 0 16 16 0)) = held 0 0 0 (-64) := by
  rw [eastOnly,eastOnly,original,original,recurrence,recurrence,westCarries,westCarries]
  exact ⟨rfl,rfl,rfl,rfl⟩


open APFPaper1.Continuation APFOne.TicksAsWords APFOne.Quarter

theorem phases : axesFrom 0 5 = cycleFrom 0 5 ∧ axesFrom 0 6 = cycleFrom 0 6 :=
  ⟨rfl,rfl⟩

theorem originalClock (b : APFOne.MCtx) (x : StQ ((0,0),b)) (j : Joint2)
    (links : x.1.2.2 = tubeLinks) (start : x.1.1.2 = onlyAtJ home home j) :
    ∃ (y : StQ ((0,2),b)) (z : StQ ((0,0),b)),
      Executes stepQO (ticksSecond b (0,0) 5) x y ∧
      Executes stepQO (ticksSecond b (0,2) 1) y z ∧
      Executes stepQO (ticksSecond b (0,0) 6) x z ∧
      y.1.1.2 = before j ∧ z.1.1.2 = lastStep (before j) ∧
      gainPair false (z.1.1.2 home home) =
        ((fromCell east y.1.1.2).1, (fromCell west y.1.1.2).2) ∧
      z.1.1.1 = x.1.1.1 ∧ z.2 = x.2 := by
  rcases x with ⟨⟨⟨book,F⟩,L,R⟩,mem⟩
  change R = tubeLinks at links
  change F = onlyAtJ home home j at start
  subst R F
  exact ⟨(((book,before j),L,tubeLinks),mem),(((book,lastStep (before j)),L,tubeLinks),mem),
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,rfl⟩,
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩,
    rfl,rfl,twoSources _,rfl,rfl⟩

end APFOne.IncomingSix
