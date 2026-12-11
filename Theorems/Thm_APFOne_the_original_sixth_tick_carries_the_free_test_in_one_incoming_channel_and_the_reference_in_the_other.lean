/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_original_sixth_tick_carries_the_free_test_in_one_incoming_channel_and_the_reference_in_the_other
title: The original sixth tick carries the free test in one incoming channel and the reference in the other
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The Seeker's native tree port, carried whole: MSG_seeker_075 (2026-12-08 17:31 Pacific),
 package seeker_075_original_clock_two_incoming_cells_2026-12-08.zip (sha256
 f525be2fde0a89133f434be70b8158796bdf355b881aad61920a4e7c40d7ae0a), this file's code sha256
 8979a19b8308725e1e26ebded35c0547822104cbaf8895ecdb848efab764531a; matched at Sib's seat (Sib 270, section 3). The
 Seeker asks this seat to take the clean candidates into the assembly with row numbers. The author to this seat,
 2026-12-08 19:16 Pacific: "proceed". Row 511.
status: CARRIED. Every declaration and proof below this header is the Seeker's own, byte for byte; only this header
 is added. Proved as stated, about the supplied one world. Nothing is derived from the inputs.
statement: in words. (original, eastOnly, westOnly, twoSources) On the original clock the sixth tick's arrival is
 the sum of what comes from east and from west. (eastCarries, westCarries, sameKernel) From east comes ((-2 - 2i)
 u, 0), which is 1 - i times the free test, with the same kernel; from west comes (0, -4i v). (control, phases,
 originalClock) The clock's five and six ticks from phase 0 are cycleFrom's, and the original execution is this
 one. Scope, as the Seeker gives it: the original clock; the native field theorem is kept apart from the B06
 checks.
note: Beside the chain: no end imports it. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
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
