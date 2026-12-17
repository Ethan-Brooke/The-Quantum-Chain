/-
APF Foundation Ledger — private research, Seeker 203
name: APFSeeker_the_two_relay_members_on_the_reached_joint_have_no_common_individual_weight
title: The two actual split members at the joint have disjoint weights under either first-way timing
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 202, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The two actual split members at the joint have disjoint weights under either first-way timing. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_timings_of_one_first_way_making_leave_different_rows_at_the_same_place
import Definitions.Def_APFSeeker_TheJointAtTheOriginalHomeAndItsTwoRelayMembers

set_option autoImplicit false

namespace Seeker.Joint203

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond pairF gainPair madePairF madeF)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFPaper6.TwoWays (Joint2)
open Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202

open APFSib.Undoing (splitA splitB famSum)
open APFSib.Links (trueFrom)

theorem twoValues (e b : Bool) : answer e b = jointValue e := by
  change TwoWays.pairOf (shape e site) (row b middle) = _
  rw [middleRow]
  cases e
  · rw [atHome.2]; rfl
  · rw [atHome.1]; rfl

theorem bothPlaces (e b : Bool) :
    (entry e b).1.2 site site ≠ zeroJ ∧ (entry e b).1.2 site north ≠ zeroJ := by
  change TwoWays.pairOf (shape e site) (inbound b site) ≠ zeroJ ∧
    TwoWays.pairOf (shape e site) (inbound b north) ≠ zeroJ
  cases e <;> cases b <;>
    simp only [inbound,rowsA.1,rowsA.2,rowsB.1,rowsB.2,atHome.1,atHome.2] <;> decide

theorem membersHere (e b a : Bool) :
    member e b a = if b then half e else if a then zeroJ else jointValue e := by
  change part _ (TwoWays.pairOf (shape e site) (inbound b site))
    (TwoWays.pairOf (shape e site) (inbound b north)) = _
  cases e <;> cases b <;>
    simp only [inbound,rowsA.1,rowsA.2,rowsB.1,rowsB.2,atHome.1,atHome.2] <;> cases a <;> rfl

theorem summed (e b : Bool) :
    answer e b = (famSum [(member e b true).1,(member e b false).1],
      famSum [(member e b true).2,(member e b false).2]) := by
  rw [twoValues,membersHere,membersHere]
  cases e <;> cases b <;> rfl

theorem noSelector (e : Bool) (w : Room → ℤ) :
    ¬ ∀ b, ∃ a, w (finish e) = total (member e b a) := by
  intro h
  obtain ⟨a,f⟩ := h true
  obtain ⟨d,g⟩ := h false
  have m := f.symm.trans g
  rw [membersHere,membersHere] at m
  cases e <;> cases a <;> cases d <;> revert m <;> decide

end Seeker.Joint203
