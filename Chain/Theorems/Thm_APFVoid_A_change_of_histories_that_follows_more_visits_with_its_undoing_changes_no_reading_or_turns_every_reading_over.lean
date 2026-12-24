/-
name: APFVoid_A_change_of_histories_that_follows_more_visits_with_its_undoing_changes_no_reading_or_turns_every_reading_over
title: A change of histories that follows more visits, with its undoing, changes no reading or turns every reading over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 positive, negative, carry, counts, readings, shape.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_The_histories_all_forward_and_all_turned_over_are_the_edges_of_what_more_visits_reach_and_a_change_with_its_undoing_takes_edges_to_edges_and_keeps_or_changes_the_sides
import Definitions.Def_APFVoid_TheHistoryOfForwardVisitsOnlyAndOfTurnedVisitsOnlyAtEachLength

set_option autoImplicit false

noncomputable section

namespace Astra.Rays047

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

open Edge047 (pos neg plus minus fromPos fromNeg)

variable {F G : Tape → Tape} (h : along F) (k : along G) (u : inverse F G) (v : inverse G F)

include h k u v

theorem positive (n : ℕ) : val (F (pos n))=n ∨ val (F (pos n))= -(n:ℤ) := by
  by_cases e : 2≤n
  · have z := Edge047.image h k u v (p:=pos n) (by rw [(plus _).1];exact e)
      (Edge047.unique _ (.inl ((plus n).2.trans (by rw [(plus _).1]))))
    rw [(plus n).1] at z
    exact z
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · have z := bound (F (pos 0));rw [width h k u v,(plus _).1] at z;omega
  · have z := Edge047.branches h k u v;omega

theorem negative (n : ℕ) : val (F (neg n))=n ∨ val (F (neg n))= -(n:ℤ) := by
  by_cases e : 2≤n
  · have z := Edge047.image h k u v (p:=neg n) (by rw [(minus _).1];exact e)
      (Edge047.unique _ (.inr ((minus n).2.trans (by rw [(minus _).1]))))
    rw [(minus n).1] at z
    exact z
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
  · have z := bound (F (neg 0));rw [width h k u v,(minus _).1] at z;omega
  · have z := Edge047.branches h k u v;omega

theorem carry (n : ℕ) :
    (val (F (pos 1))=1 → val (F (pos n))=n ∧ val (F (neg n))= -(n:ℤ)) ∧
    (val (F (pos 1))= -1 → val (F (pos n))= -(n:ℤ) ∧ val (F (neg n))=n) := by
  have x := positive h k u v n
  have y := negative h k u v n
  have z := Edge047.branches h k u v
  by_cases s : n=0
  · omega
  have i := h (pos 1) (pos n) ((fromPos _ _).mpr (by rw [(plus _).1,(plus _).2];omega))
  have j := h (neg 1) (neg n) ((fromNeg _ _).mpr (by rw [(minus _).1,(minus _).2];omega))
  rw [cone] at i j
  simp only [width h k u v,(plus _).1,(minus _).1] at i j
  omega

omit h k u v in
theorem counts (p : Tape) (a b : ℕ)
    (x : can (pos a) p) (x' : ¬can (pos (a+1)) p)
    (y : can (neg b) p) (y' : ¬can (neg (b+1)) p) : val p=(a:ℤ)-b := by
  rw [fromPos] at x x'
  rw [fromNeg] at y y'
  omega

omit h k u v in
theorem readings (p : Tape) :
    ∃ a b : ℕ, can (pos a) p ∧ ¬can (pos (a+1)) p ∧
      can (neg b) p ∧ ¬can (neg (b+1)) p := by
  have z := bound p
  refine ⟨((p.length:ℤ)+val p).toNat/2,((p.length:ℤ)-val p).toNat/2,?_⟩
  simp only [fromPos,fromNeg];omega

theorem shape :
    (∀ p, atEnd (F p)=atEnd p) ∨ (∀ p, atEnd (F p)=atEnd (rev p)) := by
  have eq (p : Tape) (n : ℕ) := reflect h k u (pos n) p
  have eq' (p : Tape) (n : ℕ) := reflect h k u (neg n) p
  rcases Edge047.branches h k u v with f|f
  · left
    intro p
    have l (n : ℕ) : can (pos n) (F p) ↔ can (pos n) p := by
      rw [←eq p n,cone,cone,width h k u v (pos n),((carry h k u v n).1 f.1).1,(plus n).2]
    have r (n : ℕ) : can (neg n) (F p) ↔ can (neg n) p := by
      rw [←eq' p n,cone,cone,width h k u v (neg n),((carry h k u v n).1 f.1).2,(minus n).2]
    obtain ⟨a,b,w,x,y,z⟩ := readings p
    exact (equal _ _).mpr ⟨width h k u v p,
      (counts _ a b ((l _).mpr w) (mt (l _).mp x) ((r _).mpr y) (mt (r _).mp z)).trans
        (counts p a b w x y z).symm⟩
  · right
    intro p
    have l (n : ℕ) : can (neg n) (F p) ↔ can (pos n) p := by
      rw [←eq p n,cone,cone,width h k u v (pos n),((carry h k u v n).2 f.1).1,
        (minus n).1,(minus n).2,(plus n).1]
    have r (n : ℕ) : can (pos n) (F p) ↔ can (neg n) p := by
      rw [←eq' p n,cone,cone,width h k u v (neg n),((carry h k u v n).2 f.1).2,
        (plus n).1,(plus n).2,(minus n).1]
    obtain ⟨a,b,w,x,y,z⟩ := readings p
    have z1 := counts _ b a ((r _).mpr y) (mt (r _).mp z) ((l _).mpr w) (mt (l _).mp x)
    rw [equal,width h k u v,(opposite p).1,(opposite p).2,z1,counts p a b w x y z]
    omega

end Astra.Rays047
