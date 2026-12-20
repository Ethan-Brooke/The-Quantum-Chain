/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_native_ticks_and_the_common_knock_transport_the_alternating_conjugation
title: Each grid tick shifts the conjugation pattern one level and the common knock shifts it two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Each grid tick shifts the conjugation pattern one level and the common knock shifts it two. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheAlternatingConjugationOnTheTwoIncomingWays
import Theorems.Thm_APFSeeker_the_lower_occupied_level_moves_one_place_back_when_a_tick_is_reconstructed

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

theorem negStripe (d : ℤ) (p q : V3) :
    stripe (d+2) p q = !(stripe d p q) := by
  apply Bool.eq_iff_iff.mpr
  simp [stripe]
  omega

theorem conjugateTurn (d : ℤ) (F : JField) :
    turnField (conjugate d F) = conjugate (d+2) (turnField F) := by
  funext p q
  simp only [turnField,conjugate,negStripe]
  cases stripe d p q <;> simp [bar,turnJ,turnInPlace,uTurn,qmul]

theorem conjugateSecond (d : ℤ) (a : Fin 3) (F : JField) :
    tickSecond a (conjugate d F) = conjugate (d+1) (tickSecond a F) := by
  funext p q
  have l : stripe d p (behind a q) = stripe (d+1) p q := by
    simp only [stripe,(Coupling.neighbors q a).1,show height p + (height q - 1) - d =
      height p + height q - (d+1) by ring]
  have r : stripe d p (ahead a q) = !(stripe (d+1) p q) := by
    apply Bool.eq_iff_iff.mpr
    simp [stripe,(Coupling.neighbors q a).2]
    omega
  simp only [tickSecond,tickField,conjugate,l,r]
  cases stripe (d+1) p q <;> simp [bar,relay] <;> omega

theorem conjugateSwap (d : ℤ) (F : JField) :
    transpose (conjugate d F) = conjugate d (transpose F) := by
  funext p q
  have h : stripe d q p = stripe d p q := by simp [stripe,add_comm (height p)]
  simp only [transpose,conjugate,h]
  cases stripe d p q <;> rfl

theorem conjugateFirst (d : ℤ) (a : Fin 3) (F : JField) :
    tickFirst a (conjugate d F) = conjugate (d+1) (tickFirst a F) := by
  have e := conjugateSecond d a (transpose F)
  rw [← conjugateSwap,← across,← across,← conjugateSwap] at e
  exact congrArg transpose e

end Seeker.Source242
