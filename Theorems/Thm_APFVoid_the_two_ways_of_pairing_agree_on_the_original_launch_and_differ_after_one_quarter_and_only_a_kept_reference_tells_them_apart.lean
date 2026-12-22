/-
name: APFVoid_the_two_ways_of_pairing_agree_on_the_original_launch_and_differ_after_one_quarter_and_only_a_kept_reference_tells_them_apart
title: The two ways of pairing agree on the original launch and differ after one quarter, and only a kept reference tells them apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316 from the original launch, Closet 3fa05aff1, void/original-launch-316, 22 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. exactWriter: the first room is the one written exactly when four entries of the meeting are as in the launch.
 2. realSlice, bothCodings: where the second number is real, pairing it as it is and pairing its mirror image are the same; both give the launches.
 3. turnedSource: after one quarter turn of the second number the two pairings turn opposite ways.
 4. allTests, quarterProfiles: from the launch every test agrees, and after the quarter every isolated continuation still agrees, for the two fields
    differ by one common sign.
 5. relative: beside a reference that turned with the first number, one pairing doubles and the other cancels.
note: Void: so the launch does not choose between the two pairings, and P10 stays open. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoNumbersOfEachOriginalRealLaunch
import Theorems.Thm_APFVoid_from_either_original_launch_the_pair_of_labels_is_written_copied_and_read_back_at_three_epsilon_with_the_launch_given_by_its_two_open_entries
import Definitions.Def_APFVoid_AFirstMeetingGivenByItsFourFreeEntriesAndTheTwoOriginalRealOnes

set_option autoImplicit false

namespace Astra.Launch316

open APFOne APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (onlyAtJ)

open APFOne.TicksBeforePair (site)

open Seeker.Keep233 Seeker.Source241 Seeker.Fork240

open Seeker.Dispatch (Room)

open Seeker.Pair083 (named83)

open Seeker.Derivation (flatFinish flatWrite)

open Astra.RawCrossed316 Astra.SettingOnly316

theorem exactWriter (j : Joint2) :
    written (initial j) = flatWrite named83 ↔
    j.1.y = 1 ∧ j.1.z = 0 ∧ j.2.r = -1 ∧ j.2.x = 0 := by
  constructor
  · intro eq
    have fields := fieldAtWrite (initial j) j rfl
    rw [eq] at fields
    have target : (flatWrite named83).1.2 = Seeker.Fork240.live := served named83
    rw [target] at fields
    have entry := congrFun (congrFun fields site) site
    simp [Seeker.Fork240.live,Seeker.Fork240.seed,Seeker.Fork240.raw,onlyAtJ,Prod.ext_iff,Num4.ext_iff] at entry
    omega
  · rintro ⟨a,b,c,d⟩
    have eq : j = inlet j.1.r j.1.x j.2.y j.2.z := by
      apply Prod.ext <;> apply Num4.ext <;> simp [inlet,a,b,c,d]
    exact eq ▸ firstWrite j.1.r j.1.x j.2.y j.2.z

/-- Sib's two readings on the second number agree on the entire real slice.
    Thus these particular launches and every continuation from them agree. -/
theorem realSlice (x y : Num4) (h : y.x = 0) (k : y.z = 0) :
    TwoWays.pairOf x y = TwoWays.pairOf x (Mirror.conjNum y) := by
  have eq : Mirror.conjNum y = y := by apply Num4.ext <;> simp [Mirror.conjNum,h,k]
  rw [eq]

theorem bothCodings (i : Bool) :
    TwoWays.pairOf (left i) (right i) = realInput i ∧
    TwoWays.pairOf (left i) (Mirror.conjNum (right i)) = realInput i := by
  cases i <;> exact ⟨rfl,rfl⟩

/-- At the very next quarter of the right number they turn oppositely. -/
theorem turnedSource (i : Bool) :
    let next := TwoWays.cmul 0 1 (right i)
    let ordinary := TwoWays.pairOf (left i) next
    let reflected := TwoWays.pairOf (left i) (Mirror.conjNum next)
    ordinary = CornerScalar.joint (0,1) (realInput i) ∧
    reflected = CornerScalar.joint (0,-1) (realInput i) ∧ ordinary ≠ reflected := by
  cases i <;> decide

/-- From identical complete states the two proposed preparations agree on any
    test, including future offers outside this detector and at any capacity. -/
theorem allTests (C : NNReal) (i : Bool) :
    InClass C gTwo (initial (TwoWays.pairOf (left i) (right i))) =
    InClass C gTwo (initial (TwoWays.pairOf (left i) (Mirror.conjNum (right i)))) := by
  rw [(bothCodings i).1,(bothCodings i).2]

/-- Even the distinct one-quarter fields agree on every isolated continuation.
    They differ by one common minus sign, including outside the home site. -/
theorem quarterProfiles (C : NNReal) (i : Bool) :
    let next := TwoWays.cmul 0 1 (right i)
    let p := TwoWays.pairOf (left i) next
    let q := TwoWays.pairOf (left i) (Mirror.conjNum next)
    InClass C gTwo (initial q) = InClass C gTwo (initial p) := by
  intro next p q
  have neg : q = CornerScalar.joint (-1,0) p := by cases i <;> rfl
  have eq : initial q = CornerScalar.state (-1,0) (initial p) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change onlyAtJ site site q = CornerScalar.field (-1,0) (onlyAtJ site site p)
    rw [neg,CornerScalar.localized]
  rw [eq]
  exact CornerScalar.profile C _ (by decide) _

/-- A phase reference changes the comparison. Add the first member's turn as
    a common reference. One rule doubles the signal and the other cancels. -/
theorem relative (i : Bool) :
    let ref := TwoWays.pairOf (TwoWays.cmul 0 1 (left i)) (right i)
    let next := TwoWays.cmul 0 1 (right i)
    TwoWays.jadd ref (TwoWays.pairOf (left i) next) ≠ TwoWaysGrid.zeroJ ∧
    TwoWays.jadd ref (TwoWays.pairOf (left i) (Mirror.conjNum next)) = TwoWaysGrid.zeroJ := by
  cases i <;> decide

end Astra.Launch316
