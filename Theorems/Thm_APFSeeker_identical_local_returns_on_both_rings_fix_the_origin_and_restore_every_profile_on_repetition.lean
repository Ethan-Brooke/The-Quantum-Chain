/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_identical_local_returns_on_both_rings_fix_the_origin_and_restore_every_profile_on_repetition
title: Both identically driven rings reverse their cycles and recover every paid future upon repetition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: Both identically driven rings reverse their cycles and recover every paid future upon repetition. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSameInterruptedReturnOnBothRingsRestoringTheirPlaces

set_option autoImplicit false

namespace Seeker.Orient283

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

theorem relativeMotion (p : Fin 4) :
    play relative (held p) = held (-p) := by
  have z : command false (command false (command false
      (command false (command true (held p))))) = held (p+1) := by
    fin_cases p <;> apply Prod.ext
    all_goals first | rfl | (funext i; fin_cases i <;> rfl)
  change play interrupt (command false (command false (command false
    (command false (command true (held p)))))) = _
  have e : ∀ i : Fin 4, 1-(i+1) = -i := by decide
  rw [z,reversed,e]

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}


theorem cyclePaid (h : served C hr b w s a) :
    served C hr b (w.append cycleWord) (cycleEnd s) (-a.1,a.2) ∧
    (cycleEnd s).1 = s.1 := by
  obtain ⟨r,g⟩ := flipPaid (firstPaid h)
  have e : ∀ p : Fin 4, 1-(p+1) = -p := by decide
  rw [e,Word.append_assoc] at r
  exact ⟨r,g⟩

theorem agree (h : served C hr b w s a) :
    joined C hr b (w.append cycleWord) (w.append (program relative))
      (cycleEnd s) (finish relative s) ∧ charge (program relative) = ∅ := by
  obtain ⟨l,g⟩ := cyclePaid h
  obtain ⟨_,f,k,_⟩ := many relative s (h.2.1 0)
  exact ⟨Own281.samePhase l (paid h relative (relativeMotion a.1)) (g.trans k.symm),f⟩

theorem exchGrid (x : Room) : (exchangeRoom x).1 = x.1 := rfl

theorem arrange (u v z : LocalWord) :
    u.append (((v.append z).append v).append z) =
      (((u.append v).append z).append v).append z := by
  rw [← Word.append_assoc,← Word.append_assoc,← Word.append_assoc]

theorem uniform (h : served C hr b w s a) :
    served C hr b (w.append uniformWord) (uniformEnd s) (reversePair a) ∧
    (uniformEnd s).1 = s.1 := by
  obtain ⟨l,g⟩ := cyclePaid h
  obtain ⟨r,f⟩ := cyclePaid (swapPaid l)
  unfold uniformWord uniformEnd reversePair
  refine ⟨?_,?_⟩
  · rw [arrange]
    exact swapPaid r
  · rw [exchGrid,f,exchGrid,g]

theorem restored (h : served C hr b w s a) :
    joined C hr b w ((w.append uniformWord).append uniformWord)
      s (uniformEnd (uniformEnd s)) := by
  obtain ⟨l,g⟩ := uniform h
  obtain ⟨r,f⟩ := uniform l
  rw [show reversePair (reversePair a) = a by simp [reversePair]] at r
  exact Own281.samePhase h r (f.trans g).symm

theorem atOrigin (h : served C hr b w s (0,0)) :
    joined C hr b w (w.append uniformWord) s (uniformEnd s) :=
  Own281.samePhase h (uniform h).1 (uniform h).2.symm

end Seeker.Orient283
