/-
APF Foundation Ledger — private research, Seeker 204
name: APFSeeker_the_upper_making_reads_both_actual_incoming_contributions_and_nothing_else
title: The upper book entry tests exactly the sum at the midpoint with no input from any other position
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 201 to 203, Paper 6 two-way action, original aligned service and Sib's relay split.
statement: The upper book entry tests exactly the sum at the midpoint with no input from any other position. Supplied original receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_fifth_tick_read_and_making_change_only_the_north_contribution

set_option autoImplicit false

namespace Seeker.Fixed204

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

theorem zeroTick {p : V3} {F : JField} (i : Fin 3) (h : ∀ q, F p q = zeroJ) :
    ∀ q, tickSecond i F p q = zeroJ := by
  intro q
  simp only [tickSecond,MarkGrid.tickField,h]
  rfl

theorem offHub (b : Option Bool) {p : V3} (ne : p ≠ hub) (q : V3) :
    wave b p q = zeroJ := by
  have e : ∀ v, tickSecond 1 again p v = zeroJ := elsewhere 1 _ ne
  have k : ∀ v, madeF false Joint203.spot false (tickSecond 1 again) p v = zeroJ := by
    intro v
    simp only [madeF,TwoWaysGrid.madeSecondF,e]
    split <;> rfl
  have g : ∀ v, atFive p v = zeroJ := by
    exact zeroTick 2 (zeroTick 1 (zeroTick 0 (zeroTick 2 k)))
  have h : ∀ v, madeF false fifthPlace false atFive p v = zeroJ := by
    intro v
    simp only [madeF,TwoWaysGrid.madeSecondF,g]
    split <;> rfl
  have m : ∀ v, madePairF hub false (atSix false) p v = zeroJ := by
    intro v
    simp [madePairF,onlyAtJ,ne]
  rcases b with _|(_|_)
  · exact zeroTick 0 (zeroTick 2 (zeroTick 1 (zeroTick 0 g))) q
  · exact zeroTick 0 (zeroTick 2 (zeroTick 1 m)) q
  · exact zeroTick 0 (zeroTick 2 (zeroTick 1 (zeroTick 0 h))) q

theorem upperRow (F : JField) (p : V3) :
    TwoWays.secondOpen true (two F p top) ↔
      MarkWorld.SideOpen true (MarkWorld.relay (tickSecond 1 F p middle).1) ∨
      MarkWorld.SideOpen true (MarkWorld.relay (tickSecond 1 F p middle).2) := Iff.rfl

theorem emptyElse (b : Option Bool) {p : V3} (ne : p ≠ hub) (q : V3) :
    two (wave b) p q = zeroJ := by
  simp only [two,tickSecond,MarkGrid.tickField,offHub b ne]
  rfl

theorem topIff (b : Option Bool) :
    TwoWaysGrid.openSecondAt top true (two (wave b)) ↔ -64 + near b ≠ 0 := by
  have e : TwoWays.secondOpen true (two (wave b) hub top) ↔ -64 + near b ≠ 0 := by
    rw [upperRow,actualSum]
    simp [MarkWorld.SideOpen,MarkWorld.relay,Joint203.blank]
  constructor
  · rintro ⟨p,h⟩
    by_cases a : p = hub
    · subst p; exact e.mp h
    rw [emptyElse b a] at h
    simp [TwoWays.secondOpen,MarkWorld.SideOpen,zeroJ] at h
  · exact fun h => ⟨hub,e.mpr h⟩

theorem fromInputs (b : Option Bool) :
    TwoWaysGrid.openSecondAt top true (two (wave b)) ↔
      (fromO (wave b)).1.2 + (fromN (wave b)).1.1 ≠ 0 := by
  rw [topIff,(fixedLeft b).1,(fixedLeft b).2.1]

theorem testIff (b : Option Bool) :
    TwoWaysGrid.openSecondAt top true (two (wave b)) ↔ b = none := by
  rw [topIff]
  rcases b with _|(_|_) <;> decide

end Seeker.Fixed204
