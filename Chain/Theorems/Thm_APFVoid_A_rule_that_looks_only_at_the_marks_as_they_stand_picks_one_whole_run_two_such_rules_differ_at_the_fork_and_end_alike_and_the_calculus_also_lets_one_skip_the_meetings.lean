/-
name: APFVoid_A_rule_that_looks_only_at_the_marks_as_they_stand_picks_one_whole_run_two_such_rules_differ_at_the_fork_and_end_alike_and_the_calculus_also_lets_one_skip_the_meetings
title: A rule that looks only at the marks as they stand picks one whole run, two such rules differ at the fork and end alike, and the calculus also lets one skip the meetings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 policies, unique, terminates, native, localStep, fork, bypass: the choice of the next meeting, and the short cut at the same price.
note: So the rule is not forced by the price or by what may run. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChoiceOfTheNextMeetingFromTheMarksAsTheyStand
import Theorems.Thm_APFVoid_With_the_members_brought_up_once_and_no_list_kept_outside_the_run_meets_each_pair_once_and_ends_in_the_same_room_at_the_same_three_units_as_before
import Definitions.Def_APFVoid_OneLoadingPassAndThenTheTrials

set_option autoImplicit false

noncomputable section

namespace Astra.LocalChoice096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (grid finalRoom Family)

open Line096 Crossings096 LineWire096 Once096 Complete096

open Edge

theorem policies : acceptable firstOpen ∧ acceptable lastOpen := by
  constructor <;> intro t h <;>
    cases a : enabled t ab <;> cases b : enabled t bc <;> cases c : enabled t cd <;>
    simp [stop,firstOpen,lastOpen,a,b,c] at h ⊢

theorem unique {f t p q} (a : Follows f t p) (b : Follows f t q) : p=q := by
  induction a generalizing q with
  | halt t h => cases b with
    | halt => rfl
    | go _ k _ => exact (k h).elim
  | go t h _ ih => cases b with
    | halt _ k => exact (h k).elim
    | go _ _ hb => rw [ih hb]

theorem terminates (f) (hf : acceptable f) (t : Line) :
    ∃ p, Follows f t p ∧ ∃ e, Pass t p e := by
  by_cases q : stop t=true
  · exact ⟨[],.halt t q,[],.finish t q⟩
  have en := hf t q
  have dec : (due (four (swap t (f t)))).length < (due (four t)).length := by
    rw [(used t (f t) en).length_eq,List.length_cons]; omega
  obtain ⟨p,k,e,h⟩ := terminates f hf (swap t (f t))
  exact ⟨_,.go t q k,_,.next _ _ en h⟩
termination_by (due (four t)).length

theorem native (a b : Family) (ha : a.length≤2) (hb : b.length≤2)
    (f) (hf : acceptable f) :
    ∃! p, Follows f (tab (live a b)) p ∧ p.length=4 ∧
      Executes step (full a b p) source (finalRoom (grid 2 2 a b)) ∧ charge (full a b p)=keys := by
  rw [(once a b).2.2.2]
  obtain ⟨p,k,e,h⟩ := terminates f hf (input a b)
  have r := (replaces a b p _).mpr ((endpoint a b ha hb p _).mpr ⟨⟨e,h⟩,rfl⟩)
  exact ⟨p,⟨k,(visits a b ha hb h).2,r,sameSpend _ _ _⟩,fun _ m => unique m.1 k⟩

/-- Every step of this control can be taken from the actual marks and
    the two available policies make different decisions at the fork. -/
theorem localStep (s : Room) (f) (hf : acceptable f) (go : stop (tab s) ≠ true) :
    let u := now (tab s) (f (tab s))
    Executes step (ContactRun096.stepWord u) s (ContactRun096.moved s u) ∧
    tab (ContactRun096.moved s u) = swap (tab s) (f (tab s)) ∧
    charge (ContactRun096.stepWord u) ⊆ keys := by
  intro u
  refine ⟨(ContactRun096.exec _ _ _).mpr ⟨?_,rfl⟩,ContactRun096.carry _ _,ContactRun096.stepFee _⟩
  simp [u,now,permits,hf _ go]

theorem fork (x y z w : Seat) :
    let t := swap (load x y z w) bc
    firstOpen t=ab ∧ lastOpen t=cd ∧ swap (swap t ab) cd=swap (swap t cd) ab :=
  ⟨rfl,rfl,rfl⟩

/-- The unrestricted original calculus admits the same load then cleanup
    with zero crossings. The local stop guard excludes that shortcut. -/
theorem bypass (a b : Family) :
    ¬(∃ z, Executes step (full a b []) source z) ∧
    Executes step ((launch a b).append HeldRoute096.clean) source (finalRoom []) ∧
    charge ((launch a b).append HeldRoute096.clean)=keys := by
  have k := once a b
  have cost : charge HeldRoute096.clean ⊆ keys := by
    change keptFrag _ _ _ (.marks (0,0) (.wire APFMark.Inside.twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  refine ⟨?_,?_,by rw [charge_append,k.2.1,Finset.union_eq_left.mpr cost]⟩
  · rintro ⟨z,h⟩
    obtain ⟨e,v,_⟩ := (MeetAll096.run _ _ _).mp ((replaces _ _ _ _).mp h)
    have len := (allFour a[0]? a[1]? b[0]? b[1]? v).2
    contradiction
  · have clean := HeldRoute096.cleanRun (live a b)
    have eq : ((live a b).1,kept.2)=finalRoom [] := Prod.ext k.2.2.1 (ContactRun096.booked _).symm
    rw [eq] at clean
    exact (executes_append step _ _ _ _).mpr ⟨_,k.1,clean⟩

end Astra.LocalChoice096
