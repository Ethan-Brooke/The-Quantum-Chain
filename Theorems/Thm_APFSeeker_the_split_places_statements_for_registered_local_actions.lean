/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_split_places_statements_for_registered_local_actions
title: Split places in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SplitPlaces146.lean and its original source and build records.
statement: Establishes split places results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSplitPlacesForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.FieldLap130 (afterLap)

open Seeker.TwoHomes145 (remote closed)

namespace Seeker.Split146

theorem secondConfined (m : Seeker.Contact.Memory) (p q : V3) (away : q ≠ remote) :
    (pre m).1.2 p q = TwoWaysGrid.zeroJ := by
  let zero : Room := (((closed m).1.1,fun _ _ => TwoWaysGrid.zeroJ),(closed m).2)
  have initial (v : V3) : (closed m).1.2 v q = zero.1.2 v q := by
    change TwoWaysGrid.onlyAtJ remote remote _ v q = _
    rw [TwoWaysGrid.onlyAtJ,if_neg (by simp [away])]
  have one (v : V3) := (FieldLap130.oppositeCoordinate (closed m) zero v q).1 initial
  change (afterLap true (afterLap true (closed m))).1.2 p q = _
  rw [(FieldLap130.oppositeCoordinate (afterLap true (closed m)) (afterLap true zero) p q).1 one]
  rfl

private theorem closedZero (turn : Bool) : ¬TwoWays.secondOpen turn TwoWaysGrid.zeroJ := by
  cases turn <;> simp [TwoWays.secondOpen,TwoWaysGrid.zeroJ,MarkWorld.SideOpen]

theorem secondPlaceIff (m : Seeker.Contact.Memory) (q : V3) (turn : Bool) :
    TwoWaysGrid.openAt false q turn (pre m).1.2 ↔ q = remote := by
  constructor
  · rintro ⟨p,h⟩
    by_contra bad
    rw [secondConfined m p q bad] at h
    exact closedZero turn h
  · rintro rfl
    refine ⟨site,?_⟩
    rw [corner]
    cases turn
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inl (Or.inl (by decide))

theorem afterFirstClosed (m : Seeker.Contact.Memory) (p q : V3) (s t : Bool) (away : q ≠ remote) :
    ¬TwoWaysGrid.openAt false q t (TwoWaysGrid.madeFirstF p s (pre m).1.2) := by
  rintro ⟨v,h⟩
  by_cases atP : v = p
  · subst v
    simp only [TwoWaysGrid.madeFirstF,ite_true,secondConfined m p q away] at h
    cases s <;> exact closedZero t h
  · simp only [TwoWaysGrid.madeFirstF,if_neg atP] at h
    exact closedZero t h

theorem noSwap (m : Seeker.Contact.Memory) (s t : Bool) :
    (¬∃ z, Executes step ((atPlace false site t).append (atPlace true remote s)) (pre m) z) ∧
    (¬∃ z, Executes step ((atPlace true remote s).append (atPlace false site t)) (pre m) z) := by
  constructor
  · rintro ⟨z,run⟩
    obtain ⟨_,⟨_,⟨go,_⟩,_⟩,_⟩ := (executes_append step _ _ _ _).1 run
    exact (by decide : site ≠ remote) ((secondPlaceIff m site t).mp go)
  · rintro ⟨z,run⟩
    obtain ⟨v,first,second⟩ := (executes_append step _ _ _ _).1 run
    obtain ⟨_,⟨_,rfl⟩,rfl⟩ := first
    obtain ⟨_,⟨go,_⟩,_⟩ := second
    exact afterFirstClosed m remote site s t (by decide) go

end Seeker.Split146
