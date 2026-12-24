/-
name: APFVoid_The_histories_all_forward_and_all_turned_over_are_the_edges_of_what_more_visits_reach_and_a_change_with_its_undoing_takes_edges_to_edges_and_keeps_or_changes_the_sides
title: The histories all forward and all turned over are the edges of what more visits reach, and a change with its undoing takes edges to edges and keeps or changes the sides
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 plus, minus, fromPos, fromNeg, unique, extremes, image, branches.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfForwardVisitsOnlyAndOfTurnedVisitsOnlyAtEachLength
import Theorems.Thm_APFVoid_More_visits_carry_one_history_to_another_exactly_when_neither_its_length_with_the_excess_nor_its_length_less_it_falls_and_a_change_with_undoing_that_keeps_it_keeps_length
import Definitions.Def_APFVoid_OneHistoryCarriedToAnotherByMoreVisitsAndAChangeOfHistoriesThatFollowsIt

set_option autoImplicit false

noncomputable section

namespace Astra.Edge047

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

theorem plus (n : ℕ) : (pos n).length=n ∧ val (pos n)=n :=
  ⟨Balance046.length le_rfl,value n n⟩

theorem minus (n : ℕ) : (neg n).length=n ∧ val (neg n)= -(n:ℤ) := by
  rw [neg,(opposite _).1,(opposite _).2,(plus n).1,(plus n).2]
  exact ⟨rfl,rfl⟩

theorem fromPos (k : ℕ) (p : Tape) :
    can (pos k) p ↔ (2:ℤ)*k ≤ p.length + val p := by
  have b := bound p
  rw [cone,(plus _).1,(plus _).2]; omega

theorem fromNeg (k : ℕ) (p : Tape) :
    can (neg k) p ↔ (2:ℤ)*k ≤ p.length - val p := by
  have b := bound p
  rw [cone,(minus _).1,(minus _).2];omega

theorem unique (p : Tape) (e : val p=p.length ∨ val p= -(p.length:ℤ)) : edge p := by
  intro r s a b x y
  rw [cone] at x y
  have j := bound r
  have l := bound s
  rw [equal];omega

theorem extremes {p : Tape} (n : 2≤p.length) (e : edge p) :
    val p=p.length ∨ val p= -(p.length:ℤ) := by
  by_contra no
  have b := bound p
  let z := stretch 1 0
  have a : z.length=1 := Balance046.length (by decide)
  have c : val z=0 := value _ _
  have g : can z p := by rw [cone,a,c];omega
  by_cases x : 0≤val p
  · have u := e z (pos 1) a (plus 1).1 g ((fromPos 1 p).mpr (by omega))
    rw [equal,c,(plus _).2] at u;omega
  · have u := e z (neg 1) a (minus 1).1 g ((fromNeg 1 p).mpr (by omega))
    rw [equal,c,(minus _).2] at u;omega

variable {F G : Tape → Tape} (h : along F) (k : along G) (u : inverse F G) (v : inverse G F)

include h k u v

theorem image {p : Tape} (w : 2≤p.length) (e : edge p) :
    val (F p)=p.length ∨ val (F p)= -(p.length:ℤ) := by
  have z := width h k u v p
  rw [←z]
  apply extremes (by omega)
  intro r s a b i j
  have c : can (G r) p := Reach047.transit (k _ _ i) (back (u p))
  have d : can (G s) p := Reach047.transit (k _ _ j) (back (u p))
  have y := e (G r) (G s) ((width k h v u r).trans a) ((width k h v u s).trans b) c d
  have f := (Reach047.laws h).1 _ _ y
  rw [v,v] at f
  exact f

theorem branches :
    (val (F (pos 1))=1 ∧ val (F (neg 1))= -1) ∨
    (val (F (pos 1))= -1 ∧ val (F (neg 1))=1) := by
  have j := image h k u v (p:=pos 2) (by rw [(plus _).1])
    (unique _ (.inl ((plus 2).2.trans (by rw [(plus 2).1]))))
  have l := image h k u v (p:=neg 2) (by rw [(minus _).1])
    (unique _ (.inr ((minus 2).2.trans (by rw [(minus 2).1]))))
  have x := h (pos 1) (pos 2) ((fromPos _ _).mpr (by rw [(plus _).1,(plus _).2];decide))
  have y := h (neg 1) (neg 2) ((fromNeg _ _).mpr (by rw [(minus _).1,(minus _).2];decide))
  have a := bound (F (pos 1))
  have b := bound (F (neg 1))
  have ne : atEnd (F (pos 1)) ≠ atEnd (F (neg 1)) := by
    intro f
    have q := (Reach047.laws k).1 _ _ f
    rw [u,u,equal,(plus _).2,(minus _).2] at q;omega
  have d : val (F (pos 1))≠val (F (neg 1)) := by
    intro e
    apply ne
    rw [equal,width h k u v,width h k u v,(plus _).1,(minus _).1]
    exact ⟨rfl,e⟩
  rw [cone] at x y
  simp only [width h k u v,(plus _).1,(minus _).1] at a b j l x y
  omega

end Astra.Edge047
