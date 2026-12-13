/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheHomeMoveForRegisteredLocalActions
title: Home move in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, HomeMove146.lean and its original source and build records.
statement: Defines home move data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_identity_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.FieldLap130 (lap afterLap singleLap)

open Seeker.Dispatch (Room)

namespace Seeker.HomeMove146

def keeper (p : V3) : Word Fr gTwo gTwo := (pKeepTwo p).val.2

def localWord (p : V3) (a : Bool) : Word Fr gTwo gTwo :=
  (lap a).append (keeper p)

def out (a : Bool) (s : Room) := ServingMotion.finish (afterLap a s)

private def gridLap : Bool → Word TiedGrid.Fr (0,0) (0,0)
  | true => .cons (.tick1 (0,0)) (.cons (.tick1 (1,0)) (.single (.tick1 (2,0))))
  | false => .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.single (.tick2 (0,2))))

private def markKeeper := APFMark.Words.pOf APFMark.Inside.twoModulators
  (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)

def protocol (p : V3) (a : Bool) : Pr gTwo := ⟨⟨gTwo,localWord p a⟩,by
  let grid := (gridLap a).append (TiedGrid.pKeep p).val.2
  refine ⟨⟨(0,0),grid⟩,?_,markKeeper.val,markKeeper.property,?_⟩
  · intro r h
    have only : r = pairKey p := by
      cases a <;> simpa [grid,gridLap,TiedGrid.pKeep,TiedGrid.pRead,TiedGrid.rdFr,Word.single,
        Word.append,keptByFragments,TiedGrid.keptFrag,TiedGrid.kf,pairKey] using h
    exact ⟨Sum.inr (p,false),only⟩
  · cases a <;> rfl⟩

end Seeker.HomeMove146
