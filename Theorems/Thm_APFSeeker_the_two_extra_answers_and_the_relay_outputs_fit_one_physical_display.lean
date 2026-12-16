/-
APF Foundation Ledger — private research, Seeker 198
name: APFSeeker_the_two_extra_answers_and_the_relay_outputs_fit_one_physical_display
title: One alternative native wire holds the openings and the four ordinary sign outputs together
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 501, Seeker 197, the native B06 kept fragment, E4 wires and typed execution.
statement: One alternative native wire holds the openings and the four ordinary sign outputs together. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_WhatTheRelayKeepsAndAnOptionalDisplayOfBothOpenings

set_option autoImplicit false

namespace Seeker.Kept198

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Drive197
open Seeker.Relay196 (send tap storeWord recoverWord)
open Seeker.Cells151 (residual readCell bit)

theorem applied (f g : W) (s : Room) :
    applyWire (compose f g) s = applyWire g (applyWire f s) :=
  Prod.ext rfl (APFMark.Wired.one_wire_after_another_is_a_wire _ f g s.2)

theorem sameFour (k : Fin 2) (s : Room) :
    applyWire (fourTicks k) s = advance k s := by
  rw [fourTicks,applied,pairTicks,applied,applied]
  rfl

theorem whole (s : Room) : applyWire compiled s = response s := by
  rw [compiled,applied,applied,sameFour,sameFour]
  rfl

theorem flags (s : Room) : both (displayed s) = openings s := by
  change (value (drawCell (1,17) s.2 (gate true)),value (drawCell (1,17) s.2 (gate false))) = _
  rw [computed,computed]
  rfl

theorem otherwiseEq (s : Room) (j : Fin 18) (x : j.val ≠ 3) (y : j.val ≠ 7) :
    (displayed s).2.2 j = (response s).2.2 j := by
  rw [← whole]
  change drawCell (1,17) s.2 (if j.val = 3 then gate true else if j.val = 7 then gate false
    else compiled.2 j) = drawCell (1,17) s.2 (compiled.2 j)
  rw [if_neg x,if_neg y]

theorem listedEq (s : Room) : (displayed s).2.1 = s.2.1 := by
  have same : (displayed s).2.1 = (applyWire compiled s).2.1 := rfl
  rw [same,whole,(responseData s).2]

theorem readSame (x y : Room) (h : ∀ i : Fin 18, i.val ≠ 3 → i.val ≠ 7 → x.2.2 i = y.2.2 i) :
    reading x = reading y :=
  Num4.ext (congrArg (fun t => signZ (value t)) (h 4 (by decide) (by decide)))
    (congrArg (fun t => signZ (value t)) (h 8 (by decide) (by decide)))
    (congrArg (fun t => signZ (value t)) (h 13 (by decide) (by decide)))
    (congrArg (fun t => signZ (value t)) (h 17 (by decide) (by decide)))

theorem ordinary (s : Room) : reading (displayed s) = reading (response s) :=
  readSame _ _ (otherwiseEq s)

theorem patchAux (x y : Room) (a : Pair) (h : paired y a)
    (eq : ∀ i : Fin 18, i.val ≠ 3 → i.val ≠ 7 → x.2.2 i = y.2.2 i) :
    paired (applyWire repair x) a := by
  obtain ⟨c,d⟩ := Relay196.columns _ _ _ h.1
  have patchAt (i : Fin 18) (hx : i.val ≠ 3) (hy : i.val ≠ 7) :
      (applyWire repair x).2.2 i = y.2.2 i := by
    have e : (applyWire repair x).2.2 i = x.2.2 i := by
      fin_cases i <;> first | rfl | exact False.elim (hx rfl) | exact False.elim (hy rfl)
    exact e.trans (eq i hx hy)
  have all (i : Fin 18) : value ((applyWire repair x).2.2 i) = value (y.2.2 i) := by
    by_cases ix : i.val = 3
    · have e : i = 3 := Fin.ext ix
      subst i
      change (!value (x.2.2 4)) = _
      exact (congrArg (fun f => !value f) (eq 4 (by decide) (by decide))).trans c
    by_cases iy : i.val = 7
    · have e : i = 7 := Fin.ext iy
      subst i
      change (!value (x.2.2 8)) = _
      exact (congrArg (fun f => !value f) (eq 8 (by decide) (by decide))).trans d
    exact congrArg value (patchAt i ix iy)
  have r (k : Fin 2) : context89 (applyWire repair x).2 k = context89 y.2 k := by
    apply Prod.ext
    · fin_cases k
      · exact all 0
      · exact all 9
    · funext i
      exact (Timed150.rawGate k i (applyWire repair x)).symm.trans
        ((all _).trans (Timed150.rawGate k i y))
  exact ⟨(r 0).trans h.1,(r 1).trans h.2⟩

theorem patch (s : Room) (a : Pair) (h : paired (response s) a) : paired (repaired s) a :=
  patchAux _ _ a h (otherwiseEq s)

end Seeker.Kept198
