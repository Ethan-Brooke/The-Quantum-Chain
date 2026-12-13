/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_source_cut_statements_for_registered_local_actions
title: Source cut in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, SourceCut146.lean and its original source and build records.
statement: Establishes source cut results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSourceCutForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room keys)

open Seeker.TwoHomes145 (remote closed arrived checked)

open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ openAt madeF)

namespace Seeker.SourceCut146

theorem closedField (m : Seeker.Contact.Memory) : (closed m).1.2 = onlyAtJ remote remote remoteJ := by
  change onlyAtJ remote remote (TwoWaysGrid.gainPair false ((arrived (Derivation.flatFinish m)).1.2 remote remote)) = _
  rw [TwoHomes145.arrivals]
  rfl

private theorem dark1 (s : Bool) : ¬TwoWays.firstOpen s zeroJ := by cases s <;> simp [TwoWays.firstOpen,zeroJ]

private theorem dark2 (s : Bool) : ¬TwoWays.secondOpen s zeroJ := by cases s <;> simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ]

theorem isolatedGuard (w s : Bool) (p h : V3) (j : TwoWays.Joint2) :
    openAt w p s (onlyAtJ h h j) ↔ p = h ∧ localOpen w s j := by
  cases w
  · change (∃ k, TwoWays.secondOpen s (onlyAtJ h h j k p)) ↔ p = h ∧ TwoWays.secondOpen s j
    constructor
    · rintro ⟨k,hk⟩
      by_cases both : k = h ∧ p = h
      · exact ⟨both.2, by simpa only [onlyAtJ,if_pos both] using hk⟩
      · exact False.elim (dark2 s (by simpa only [onlyAtJ,if_neg both] using hk))
    · rintro ⟨rfl,ok⟩
      exact ⟨p,by simpa [onlyAtJ] using ok⟩
  · change (∃ k, TwoWays.firstOpen s (onlyAtJ h h j p k)) ↔ p = h ∧ TwoWays.firstOpen s j
    constructor
    · rintro ⟨k,hk⟩
      by_cases both : p = h ∧ k = h
      · exact ⟨both.1, by simpa only [onlyAtJ,if_pos both] using hk⟩
      · exact False.elim (dark1 s (by simpa only [onlyAtJ,if_neg both] using hk))
    · rintro ⟨rfl,ok⟩
      exact ⟨p,by simpa [onlyAtJ] using ok⟩

theorem isolatePart (w s : Bool) (p : V3) (j : TwoWays.Joint2) :
    madeF w p s (onlyAtJ p p j) = onlyAtJ p p (part w s j) := by
  funext a b
  by_cases ha : a = p <;> by_cases hb : b = p <;> cases w <;> cases s <;>
    simp [madeF,TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,ha,hb,onlyAtJ,part] <;> rfl

theorem bothLive (w s : Bool) : localOpen w s remoteJ := by cases w <;> cases s <;> decide

theorem otherSide (w s t : Bool) : localOpen (!w) t (part w s remoteJ) ↔ t = !s := by
  cases w <;> cases t <;> cases s <;> decide

theorem acquisition (w : Bool) (p : V3) (s : Bool) (x y : Room) :
    Executes step (acquire w p s) x y ↔ openAt w p s x.1.2 ∧ y = response w p s x := by
  constructor
  · rintro ⟨v,⟨hg,rfl⟩,z,⟨_,rfl⟩,rfl⟩
    exact ⟨hg,rfl⟩
  · rintro ⟨hg,rfl⟩
    have on : (response w p s x).1.1 (TiedGrid.wayRec w (0,0) p s) = true := Function.update_self ..
    exact ⟨_,⟨hg,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem pairIff (m : Seeker.Contact.Memory) (w : Bool) (p q : V3) (s t : Bool) (y : Room) :
    Executes step (pairWord w p q s t) (closed m) y ↔
    (p = remote ∧ q = remote ∧ t = !s) ∧
      y = response (!w) q t (response w p s (closed m)) := by
  rw [pairWord,executes_append]
  constructor
  · rintro ⟨v,a,b⟩
    obtain ⟨hp,rfl⟩ := (acquisition _ _ _ _ _).mp a
    obtain ⟨hq,e⟩ := (acquisition _ _ _ _ _).mp b
    rw [closedField,isolatedGuard] at hp
    obtain ⟨rfl,_⟩ := hp
    change openAt (!w) q t (madeF w remote s (closed m).1.2) at hq
    rw [closedField,isolatePart,isolatedGuard,otherSide] at hq
    exact ⟨⟨rfl,hq⟩,e⟩
  · rintro ⟨⟨rfl,rfl,rfl⟩,rfl⟩
    refine ⟨_,(acquisition _ _ _ _ _).2 ⟨?_,rfl⟩,(acquisition _ _ _ _ _).2 ⟨?_,rfl⟩⟩
    · rw [closedField,isolatedGuard]
      exact ⟨rfl,bothLive w s⟩
    · change openAt (!w) remote (!s) (madeF w remote s (closed m).1.2)
      rw [closedField,isolatePart,isolatedGuard,otherSide]
      exact ⟨rfl,rfl⟩

end Seeker.SourceCut146
