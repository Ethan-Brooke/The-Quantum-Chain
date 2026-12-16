/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_two_displayed_members_drive_the_open_headings_of_their_sum
title: The two displayed members jointly control the two native drive cells
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: The two displayed members jointly control the two native drive cells. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRelayReadByTheInputsOfTheTwoRings

set_option autoImplicit false

namespace Seeker.Drive197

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

theorem litIff (u : Bool) (q : Num4) : lit u q = true ↔ SideOpen u q := by
  cases u <;> simp [lit,SideOpen]

theorem eqValue (s : Room) (x y : Expr) :
    value (drawCell (1,17) s.2 (eqE x y)) =
    (value (drawCell (1,17) s.2 x) == value (drawCell (1,17) s.2 y)) := by
  simp only [eqE, RelativeRead.conjE, drawCell, value]
  cases value (drawCell (1,17) s.2 x) <;> cases value (drawCell (1,17) s.2 y) <;> rfl

theorem together : ∀ u v : Bool, (u == v) = (signZ u + signZ v != 0) := by
  decide +kernel

/-- This holds even outside the special relay preparations. -/
theorem computed (s : Room) (u : Bool) :
    value (drawCell (1,17) s.2 (gate u)) = lit u (famSum (members s)) := by
  rw [Relay196.members,APFSib.Undoing.famSum_pair]
  have join (a b c d : Expr) :
      value (drawCell (1,17) s.2 (.beside (eqE a b) (eqE c d))) =
        ((signZ (value (drawCell (1,17) s.2 a)) + signZ (value (drawCell (1,17) s.2 b)) != 0) ||
         (signZ (value (drawCell (1,17) s.2 c)) + signZ (value (drawCell (1,17) s.2 d)) != 0)) := by
    change (value (drawCell (1,17) s.2 (eqE a b)) || value (drawCell (1,17) s.2 (eqE c d))) = _
    rw [eqValue,eqValue,together,together]
  cases u
  · exact join (.var 15) (.var 14) (.var 19) (.var 18)
  · exact join (.var 6) (.var 5) (.var 10) (.var 9)

theorem inputs (s : Room) (k : Fin 2) :
    context89 (loaded s).2 k =
      (toggle (context89 (reopened s).2 k).1 (lit (k == 0) (famSum (members s))),
       (context89 (reopened s).2 k).2) := by
  refine Prod.ext ?_ ?_
  · fin_cases k
    · change (! value (drawCell (1,17) s.2 (eqE (.var 2) (gate true)))) = _
      rw [eqValue,computed]
      rfl
    · change (! value (drawCell (1,17) s.2 (eqE (.var 11) (gate false)))) = _
      rw [eqValue,computed]
      rfl
  · funext i
    fin_cases k <;> fin_cases i <;> rfl

theorem loadRuns (s : Room) : Executes step loadWord s (loaded s) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem loadCost : charge loadWord ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators loadWire)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost loadWire

theorem loadListed (s : Room) : (loaded s).2.1 = s.2.1 := by
  funext i
  fin_cases i <;> rfl

end Seeker.Drive197
