/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheAddressForRegisteredLocalActions
title: Address in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Address146.lean and its original source and build records.
statement: Defines address data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_home_move_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open Seeker.HomeMove146 (localWord out)

namespace Seeker.Address146

def wayKey (p : V3) (a : Bool) := TiedGrid.wayRec a (0,0) p true

def key (p : V3) (a : Bool) : Rec gTwo := Sum.inl (wayKey p a)

def fragment (p : V3) (a : Bool) : Fr gTwo gTwo := .grid _ (.rd (0,0) a p true)

def move (p : V3) (a : Bool) : Word Fr gTwo gTwo := .cons (fragment p a) (localWord p a)

private def gridLap : Bool → Word TiedGrid.Fr (0,0) (0,0)
  | true => .cons (.tick1 (0,0)) (.cons (.tick1 (1,0)) (.single (.tick1 (2,0))))
  | false => .cons (.tick2 (0,0)) (.cons (.tick2 (0,1)) (.single (.tick2 (0,2))))

def prot (p : V3) (a : Bool) : Pr gTwo := ⟨⟨gTwo,move p a⟩,by
  let g : Word TiedGrid.Fr (0,0) (0,0) :=
    .cons (.rd (0,0) a p true) ((gridLap a).append (TiedGrid.pKeep p).val.2)
  let marks := APFMark.Words.pOf APFMark.Inside.twoModulators
    (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)
  refine ⟨⟨(0,0),g⟩,?_,marks.val,marks.property,?_⟩
  · intro r h
    have kinds : r = wayKey p a ∨ r = pairKey p := by
      cases a <;> simpa [g,gridLap,TiedGrid.pKeep,TiedGrid.pRead,TiedGrid.rdFr,Word.single,
        Word.append,keptByFragments,TiedGrid.keptFrag,TiedGrid.kf,pairKey,wayKey] using h
    rcases kinds with w | k
    · exact ⟨Sum.inl (a,p,true),w⟩
    · exact ⟨Sum.inr (p,false),k⟩
  · cases a <;> rfl⟩

def dist (p : V3) (a : Bool) : Dist gTwo :=
  ⟨gridSide gTwo (Sum.inl (a,p,true)),Or.inl ⟨_,rfl⟩⟩

end Seeker.Address146
