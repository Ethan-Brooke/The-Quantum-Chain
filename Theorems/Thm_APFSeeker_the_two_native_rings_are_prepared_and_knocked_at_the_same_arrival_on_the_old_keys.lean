/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_the_two_native_rings_are_prepared_and_knocked_at_the_same_arrival_on_the_old_keys
title: The offered two ring setting and its two native knocks execute without touching either incoming contribution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: The offered two ring setting and its two native knocks execute without touching either incoming contribution. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_ACommonKnockAtTheSevenAddressArrivalAndTheFourEntryReadingOfItsReturn

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem setPair (a : Pair) (s : Room) :
    paired (prepared a s) a ∧ (∀ i, value ((prepared a s).2.1 i) = true) := by
  have cells (p : Fin 4) (n : ℕ) :
      value (APFMark.Inside.drawCell APFMark.Inside.twoModulators.dims s.2
        (fixedCell (cellAt p n))) = cellAt p n := by
    cases cellAt p n <;> rfl
  constructor
  · constructor
    · apply Prod.ext
      · exact cells a.1 0
      · funext i
        fin_cases i
        · exact cells a.1 1
        · exact cells a.1 2
        · exact cells a.1 3
        · exact cells a.1 4
        · exact cells a.1 5
        · exact cells a.1 6
        · exact cells a.1 7
        · exact cells a.1 8
    · apply Prod.ext
      · exact cells a.2 0
      · funext i
        fin_cases i
        · exact cells a.2 1
        · exact cells a.2 2
        · exact cells a.2 3
        · exact cells a.2 4
        · exact cells a.2 5
        · exact cells a.2 6
        · exact cells a.2 7
        · exact cells a.2 8
  · intro i
    rfl

theorem afterPair (s : Room) (a : Pair) (h : paired s a) :
    paired (both s) (a.1+1,a.2+1) := by
  have r : Prepare150.atPhase 1 (after 0 s) a.2 :=
    (keepOther s 1 0 (by decide)).trans h.2
  exact ⟨(keepOther (after 0 s) 0 1 (by decide)).trans
    (Prepare150.advance 0 s a.1 h.1),Prepare150.advance 1 _ _ r⟩

theorem intervenes (a : Pair) (s : Room) :
    Executes step (word (loadPair a)) s (prepared a s) ∧
    Executes step (nativeWord 0) (prepared a s) (after 0 (prepared a s)) ∧
    Executes step (nativeWord 1) (after 0 (prepared a s)) (struck a s) ∧
    Executes step (intervening a) s (struck a s) ∧
    (struck a s).1 = s.1 ∧ (∀ i, value ((struck a s).2.1 i) = true) ∧
    paired (struck a s) (a.1+1,a.2+1) := by
  have f := runsWire (loadPair a) s
  have g := Knock132.nativeRuns 0 (prepared a s)
  have h := Knock132.nativeRuns 1 (after 0 (prepared a s))
  refine ⟨f,g,h,(executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,f,g⟩,h⟩,rfl,?_,afterPair _ _ (setPair a s).1⟩
  unfold struck both
  rw [Prepare150.ownAfter,Prepare150.ownAfter]
  exact (setPair a s).2

theorem inside (a : Pair) : charge (intervening a) ⊆ keys := by
  have w : charge (word (loadPair a)) ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire APFMark.Inside.twoModulators
      (loadPair a))) ∪ ∅ ⊆ keys
    simpa only [Finset.union_empty] using Dispatch.wireCost (loadPair a)
  rw [intervening,bothWord,charge_append,charge_append]
  exact Finset.union_subset (Finset.union_subset w (Knock132.nativeCost 0)) (Knock132.nativeCost 1)

theorem join (s : Room) (a : Pair) (h : paired s a) :
    hands (both s) = (-Complex.I) • (betaM *ᵥ hands s) := by
  have z : reading (both s) = APFSib.Undoing.frame (APFSib.Undoing.frame (reading s)) := by
    rw [readAt _ _ (afterPair s a h),readAt _ _ h,← spinLaw,← spinLaw]
    rfl
  rw [hands,chart,z,hands,chart,betaM,fromBlocks_mulVec]
  funext j
  rcases j with j|j <;> fin_cases j <;>
    simp [Function.comp_def,split,outputA,outputB,APFSib.Undoing.frame,Matrix.neg_mulVec,← mul_assoc]

end Seeker.Mass207
