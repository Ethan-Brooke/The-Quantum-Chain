/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_a_copied_ring_and_one_knock_open_or_close_the_relay_gate_and_exactly_one_of_four_fixed_questions_answers_yes_on_the_original_two_keys
title: A copied ring and one knock open or close the relay gate, and exactly one of four fixed questions answers yes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. Settle the marks, copy the first ring and knock one ring: it runs on the original two keys, leaves the grid as it
    was, and sets the two rings one quarter turn apart, the sign set by which ring was knocked.
 2. The displayed bank gives the two relay members of that pair.
 3. Of four fixed questions, the one that answers yes is the one that matches the phase, and only when ring one was
    knocked. When the copy was knocked, all four answer no.
note: The phase index labels a fixed offer; the program tests it against the marks before the field moves.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

namespace Astra.PortGate093

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight

open APFMark.Inside (twoModulators Wire runWire drawCell signZ)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Domain089 (context89)

open Seeker.Knock132 (after nativeWord)

open Seeker.Frame194 (paired reading vector)

open Seeker.Drive197 (gate lit)

open Seeker.Relay196 (bank present members backSigns)

open Seeker.Interface149 (eight)

open APFSib.Undoing (splitA splitB famSum)

open APFPaper6.MarkWorld (relay)

private theorem movePhase (u : Room) (p : Fin 4) (a : ∀ k, Seeker.Prepare150.atPhase k u p)
    (k : Fin 2) : paired (after k u) (if k = 0 then (p+1,p) else (p,p+1)) := by
  fin_cases k
  · exact ⟨Seeker.Prepare150.advance 0 u p (a 0),
      (Seeker.Frame194.keepOther u 1 0 (by decide)).trans (a 1)⟩
  · exact ⟨(Seeker.Frame194.keepOther u 0 1 (by decide)).trans (a 0),
      Seeker.Prepare150.advance 1 u p (a 1)⟩

private theorem copyPhase (t : Room) (p : Fin 4) (h : Seeker.Prepare150.atPhase 0 t p) (j : Fin 2) :
    Seeker.Prepare150.atPhase j (Seeker.Past245.sharedAt t) p :=
  (Seeker.Past245.duplicate t j).trans h

private theorem settlePhase (s : Room) : ∃ p, Seeker.Prepare150.atPhase 0 (Seeker.Return.settled s) p :=
  Seeker.Prepare150.phaseExists 0 _ ((Seeker.Raw243.before 0 s).2.2.2.1 0)

private theorem dupRun (t : Room) : Executes step Seeker.Past245.sharedWord t (Seeker.Past245.sharedAt t) :=
  ⟨_,⟨trivial,rfl⟩,rfl⟩

private theorem serial {x y z : Room} {a b : LocalWord} (h : Executes step a x y)
    (j : Executes step b y z) : Executes step (a.append b) x z :=
  (executes_append step a b x z).2 ⟨y,h,j⟩

private theorem passRun (s : Room) :
    Executes step (Seeker.Return.pass Seeker.Return.order) s (Seeker.Return.settled s) :=
  (Seeker.Return.pairRun Seeker.Return.order s).1

private theorem preRun (k : Fin 2) (s : Room) : Executes step (prepare k) s (ready k s) :=
  serial (serial (passRun s) (dupRun _)) (Seeker.Knock132.nativeRuns k _)

private theorem preCost (k : Fin 2) : charge (prepare k) ⊆ keys := by
  have fee : charge Seeker.Past245.sharedWord ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators Seeker.Past245.sharedWire)) ∪ ∅ ⊆ keys
    simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost Seeker.Past245.sharedWire
  have empty := (Seeker.Return.pairRun Seeker.Return.order Seeker.Trial150.home).2.1
  rw [prepare,charge_append,charge_append,empty,Finset.empty_union]
  exact Finset.union_subset fee (Seeker.Knock132.nativeCost k)

private theorem settleGrid (s : Room) : (Seeker.Return.settled s).1 = s.1 :=
  (Seeker.Return.pairRun Seeker.Return.order s).2.2.1

private theorem copyGrid (s : Room) : (Seeker.Past245.sharedAt s).1 = s.1 := rfl

private theorem readyGrid (k : Fin 2) (s : Room) : (ready k s).1 = s.1 :=
  (Seeker.Knock132.gridFixed k (Seeker.Past245.sharedAt (Seeker.Return.settled s))).trans
    ((copyGrid (Seeker.Return.settled s)).trans (settleGrid s))

private theorem readyPhase (k : Fin 2) (s : Room) (p : Fin 4)
    (hp : Seeker.Prepare150.atPhase 0 (Seeker.Return.settled s) p) :
    paired (ready k s) (if k = 0 then (p+1,p) else (p,p+1)) :=
  movePhase (Seeker.Past245.sharedAt (Seeker.Return.settled s)) p (copyPhase (Seeker.Return.settled s) p hp) k

theorem preparedAt (s : Room) (p : Fin 4) (hp : Seeker.Prepare150.atPhase 0 (Seeker.Return.settled s) p)
    (k : Fin 2) : Executes step (prepare k) s (ready k s) ∧ charge (prepare k) ⊆ keys ∧
      (ready k s).1 = s.1 ∧ paired (ready k s) (if k = 0 then (p+1,p) else (p,p+1)) :=
  ⟨preRun k s,preCost k,readyGrid k s,readyPhase k s p hp⟩

theorem prepared (s : Room) :
    ∃ p : Fin 4, ∀ k : Fin 2,
      Executes step (prepare k) s (ready k s) ∧ charge (prepare k) ⊆ keys ∧
      (ready k s).1 = s.1 ∧ paired (ready k s) (if k = 0 then (p+1,p) else (p,p+1)) := by
  obtain ⟨p,hp⟩ := settlePhase s
  exact ⟨p,preparedAt s p hp⟩

/-- Prewrite form of 196's displayed-bank calculation. Only the ring phases are consumed. -/
theorem displayed {s : Room} {a : Seeker.Frame194.Pair} (h : paired s a) :
    reading (bank s) = splitA (vector a) ∧ backSigns (bank s) = splitB (vector a) := by
  have c : paired (after 1 s) (a.1,a.2+1) :=
    ⟨(Seeker.Frame194.keepOther s 0 1 (by decide)).trans h.1,Seeker.Prepare150.advance 1 s a.2 h.2⟩
  obtain ⟨r,x,y,z⟩ := Seeker.Relay196.oppositeGates a.2
  rw [bank,(Seeker.Relay196.copySigns _).1,(Seeker.Relay196.copySigns _).2]
  exact ⟨APFPaper6.TurnRule3.Num4.ext (Seeker.Relay196.cutRead c 0 3) (Seeker.Relay196.cutRead c 0 7)
    (Seeker.Relay196.cutRead c 0 3) (Seeker.Relay196.cutRead c 0 7),
    APFPaper6.TurnRule3.Num4.ext ((Seeker.Relay196.cutRead c 1 3).trans r)
    ((Seeker.Relay196.cutRead c 1 7).trans x) ((Seeker.Relay196.cutRead c 1 2).trans y)
    ((Seeker.Relay196.cutRead c 1 6).trans z)⟩

theorem inspectIff (k : Fin 4) (s y : Room) :
    Executes step (inspect k) s y ↔ flag (question k) s = true ∧ y = flagged k s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,rfl⟩
    exact ⟨yes,rfl⟩
  · rintro ⟨yes,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨yes,rfl⟩,rfl⟩

theorem inspectCost (k : Fin 4) : charge (inspect k) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire k))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost (wire k))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

theorem selects {s : Room} {p : Fin 4} {side : Fin 2}
    (h : paired s (if side = 0 then (p+1,p) else (p,p+1))) (k : Fin 4) :
    flag (question k) (bank s) = true ↔ side = 0 ∧ k = p := by
  let a : Seeker.Frame194.Pair := if side = 0 then (p+1,p) else (p,p+1)
  have d := displayed h
  have conj (e f : Expr) (t : Room) : flag (APFOne.RelativeRead.conjE e f) t =
      (flag e t && flag f t) := by
    change (!((!(flag e t)) || (!(flag f t)))) = _
    cases flag e t <;> cases flag f t <;> rfl
  have eq (j : Nat) (v : Bool) (t : Room) :
      flag (APFOne.RelativeRead.eqE (.var j) (literal v)) t = (flag (.var j) t == v) := by
    unfold flag; rw [Seeker.Drive197.eqValue]; cases v <;> rfl
  have signEq (b c : Bool) : (b == c) = (signZ b == signZ c) := by cases b <;> cases c <;> rfl
  have gateEq : flag (gate true) (bank s) = lit true (relay (vector a)) := by
    rw [flag,Seeker.Drive197.computed,Seeker.Relay196.members,d.1,d.2,APFSib.Undoing.famSum_pair]
    exact congrArg (lit true) (APFSib.Undoing.relay_splits _).symm
  rw [question,conj,conj,eq,eq,gateEq,signEq (flag (.var 5) _),signEq (flag (.var 9) _)]
  change (_ && (((backSigns (bank s)).r == _) && ((backSigns (bank s)).x == _))) = true ↔ _
  rw [d.2]
  change (lit true (relay (vector a)) &&
    (((splitB (vector a)).r == signZ (eight (k+1) 3)) &&
     ((splitB (vector a)).x == signZ (eight (k+1) 7)))) = true ↔ _
  dsimp only [a]
  clear d gateEq h
  fin_cases side <;> fin_cases p <;> fin_cases k <;> decide +kernel

end Astra.PortGate093
