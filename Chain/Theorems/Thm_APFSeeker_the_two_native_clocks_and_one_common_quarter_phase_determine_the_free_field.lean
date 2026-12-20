/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_two_native_clocks_and_one_common_quarter_phase_determine_the_free_field
title: The typed clocks can be sorted and a common turn can be moved to the end
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The typed clocks can be sorted and a common turn can be moved to the end. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerEdgesAndTheThreeTickPreparationOfAProductClass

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

open APFOne.CornerScalar (field joint num)

theorem sortSecond (n : ℕ) (a b : Fin 3) (F : JField) :
    travel tickFirst n a (tickSecond b F) = tickSecond b (travel tickFirst n a F) := by
  induction n generalizing a F with
  | zero => rfl
  | succ n ih =>
    simp only [travel,FieldLap130.ticksCommute,ih]

theorem moveTurn (n m : ℕ) (c : TiedGrid.Ctx) (F : JField) :
    route n m c (turnField F) = turnField (route n m c F) := by
  have t (G : JField) : turnField G = field (0,1) G := by
    funext p q
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,TwoWays.cmul]
  have l (k : ℕ) (a : Fin 3) (G : JField) :
      travel tickFirst k a (field (0,1) G) = field (0,1) (travel tickFirst k a G) := by
    induction k generalizing a G with
    | zero => rfl
    | succ k ih => simp only [travel,(CornerScalar.tick _ _ _).1,ih]
  have r (k : ℕ) (a : Fin 3) (G : JField) :
      travel tickSecond k a (field (0,1) G) = field (0,1) (travel tickSecond k a G) := by
    induction k generalizing a G with
    | zero => rfl
    | succ k ih => simp only [travel,(CornerScalar.tick _ _ _).2,ih]
  rw [t,t,route,route,l,r]

theorem afterTurn {F G : JField} (h : phaseOf G (turnField F)) : phaseOf G F := by
  obtain ⟨a,b,u,rfl⟩ := h
  refine ⟨-b,a,by unfold unitPhase at *; omega,?_⟩
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [field,joint,num,turnField,turnJ,turnInPlace,uTurn,qmul,TwoWays.cmul] <;> ring

theorem phaseOpposed {F G : JField} (h : phaseOf G F) :
    opposed (G site site) ↔ opposed (F site site) := by
  obtain ⟨a,b,u,rfl⟩ := h
  rcases u with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [opposed,field,joint,num,TwoWays.cmul] <;> omega

end Seeker.Source242
