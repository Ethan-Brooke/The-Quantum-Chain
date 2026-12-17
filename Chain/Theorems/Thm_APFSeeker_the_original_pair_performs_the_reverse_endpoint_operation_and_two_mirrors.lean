/-
APF Foundation Ledger — private research, Seeker 194
name: APFSeeker_the_original_pair_performs_the_reverse_endpoint_operation_and_two_mirrors
title: Endpoint reversal and the square of the frame on a served pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib's Undoing.frame and relayBack, the original numOfTwo sign reading, Seeker 132 and 193. Original receiver only. No spatial field installation or inverse for a making.
status: Proved for the stated private research scope.
statement: The native reversal followed by a comparison of readings exchanges the two relay formulas. Two frames and one knock at each place have identical continuation classes and paid futures.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_a_wire_exchanges_the_two_original_interiors_and_the_second_knock_finishes_the_frame

set_option autoImplicit false

namespace Seeker.Frame194

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open APFSib.Undoing (frame relayBack)
open APFSib.Links (iTurn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Withdraw191 (joined sameFuture)
open Seeker.Revive192 (previous back)
open Seeker.Reflection193 (flipRoom flipWord)
open Seeker.Cells151 (residual)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem flipPaid (h : served C hr b w s a) :
    served C hr b (w.append flipWord) (flipRoom s) (1-a.1,a.2) ∧
    (flipRoom s).1 = s.1 := by
  unfold flipRoom flipWord
  obtain ⟨c,l,g,_,o⟩ := Revive192.paid C hr b w s h.1 h.2.1 false Reflection193.flipLevels
  exact ⟨⟨c,l,Reflection193.flipPhase s a.1 h.2.2.1,o.trans h.2.2.2⟩,g⟩

theorem backPaid (h : served C hr b w s a) :
    served C hr b (w.append back) (previous s) (a.1+3,a.2) ∧
    (previous s).1 = s.1 := by
  unfold previous back
  obtain ⟨c,l,g,_,o⟩ := Revive192.paid C hr b w s h.1 h.2.1 false Revive192.controls
  exact ⟨⟨c,l,Revive192.previousPhase s a.1 h.2.2.1,o.trans h.2.2.2⟩,g⟩

private theorem wireLast {v : LocalWord} {t : Room} {d : Pair}
    (p : served C hr b v t d ∧ t.1 = s.1) :
    served C hr b (v.append exchangeWord) (exchangeRoom t) (d.2,d.1) ∧
    (exchangeRoom t).1 = s.1 :=
  ⟨swapPaid p.1,p.2⟩

private theorem chain {v z : LocalWord} {t r : Room} {d e : Pair}
    (u : served C hr b v t d ∧ t.1 = s.1)
    (p : served C hr b z r e ∧ r.1 = t.1) :
    served C hr b z r e ∧ r.1 = s.1 := ⟨p.1,p.2.trans u.2⟩

private theorem sealStep {v : LocalWord} {t : Room} {d : Pair}
    (p : served C hr b v t d ∧ t.1 = s.1) :
    ∃ z : Room, z = t ∧ served C hr b v z d ∧ z.1 = s.1 :=
  ⟨t,rfl,p⟩

theorem acrossPath (h : served C hr b w s a) :
    ∃ z : Room, z = reversed s ∧ served C hr b (across w) z (opposite a) ∧ z.1 = s.1 := by
  have u := wireLast (s := s) (flipPaid h)
  have v := chain (s := s) u (flipPaid u.1)
  have t := chain (s := s) v (backPaid v.1)
  have e : opposite a = (1-a.1,1-a.2+3) :=
    (show ∀ x : Pair, opposite x = (1-x.1,1-x.2+3) by decide +kernel) a
  rw [e]
  exact sealStep (s := s) (wireLast (s := s) t)

theorem acrossPaid (h : served C hr b w s a) :
    served C hr b (across w) (reversed s) (opposite a) ∧
    reading (reversed s) = reverseEnds (reading s) ∧
    reverseEnds (relay (reading (reversed s))) = relayBack (reading s) ∧
    reverseEnds (relayBack (reading (reversed s))) = relay (reading s) := by
  obtain ⟨z,ez,d,_⟩ := acrossPath h
  rw [← ez]
  have eq : reading z = reverseEnds (reading s) :=
    (readAt z (opposite a) d.2.2).trans
      ((reverseLaw a).trans (congrArg reverseEnds (readAt s a h.2.2).symm))
  exact ⟨d,eq,(congrArg (fun q => reverseEnds (relay q)) eq).trans (reversal (reading s)).2.1,
    (congrArg (fun q => reverseEnds (relayBack q)) eq).trans (reversal (reading s)).2.2⟩

theorem coincide {v : LocalWord} {t : Room} (h : served C hr b w s a)
    (d : served C hr b v t a) (g : s.1 = t.1) : joined C hr b w v s t := by
  apply sameFuture C hr b w v s t h.1 d.1
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨g,fun i => (h.2.1 i).trans (d.2.1 i).symm,Profile186.cells _ _ ?_⟩
  intro k
  fin_cases k
  · exact h.2.2.1.trans d.2.2.1.symm
  · exact h.2.2.2.trans d.2.2.2.symm

private theorem repeated {v z : LocalWord} {t r : Room}
    (h : served C hr b w s a) (u : served C hr b v t (opposite a) ∧ t.1 = s.1)
    (p : served C hr b z r (opposite (opposite a)) ∧ r.1 = t.1) :
    joined C hr b z w r s := by
  have e : opposite (opposite a) = a :=
    (show ∀ x : Pair, opposite (opposite x) = x by decide +kernel) a
  rw [e] at p
  exact coincide p.1 h (p.2.trans u.2)

theorem undoEnds (h : served C hr b w s a) :
    joined C hr b (across (across w)) w (reversed (reversed s)) s := by
  obtain ⟨t,et,u⟩ := acrossPath h
  obtain ⟨r,er,p⟩ := acrossPath u.1
  rw [← et,← er]
  exact repeated h u p

theorem frameRun (h : served C hr b w s a) (n : ℕ) :
    served C hr b (runFrame w n) (mirror^[n] s) (spin^[n] a) ∧
    (mirror^[n] s).1 = s.1 ∧ (mirror^[n] s).2.1 = s.2.1 ∧
    reading (mirror^[n] s) = frame^[n] (reading s) := by
  induction n with
  | zero => exact ⟨h,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [runFrame,Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    have m := mirrorPaid ih.1
    refine ⟨m,ih.2.1,(Prepare150.ownAfter 1 (exchangeRoom _)).trans ih.2.2.1,?_⟩
    rw [← ih.2.2.2,readAt _ _ m.2.2,spinLaw,readAt _ _ ih.1.2.2]

private theorem bothPlaces (h : served C hr b w s a) :
    served C hr b ((w.append (nativeWord 0)).append (nativeWord 1))
      (after 1 (after 0 s)) (spin^[2] a) ∧ (after 1 (after 0 s)).1 = s.1 :=
  ⟨secondPaid (firstPaid h),(Knock132.gridFixed 1 (after 0 s)).trans (Knock132.gridFixed 0 s)⟩

private theorem comparePairs {v z : LocalWord} {t r : Room} {d : Pair}
    (u : served C hr b v t d) (p : served C hr b z r d)
    (g : t.1 = s.1) (k : r.1 = s.1) :
    joined C hr b v z t r :=
  coincide u p (g.trans k.symm)

theorem doubleFrame (h : served C hr b w s a) :
    joined C hr b (runFrame w 2) ((w.append (nativeWord 0)).append (nativeWord 1))
      (mirror (mirror s)) (after 1 (after 0 s)) ∧
    reading (mirror (mirror s)) = iTurn (reading s) := by
  have u := frameRun h 2
  have p := bothPlaces h
  exact ⟨comparePairs (s := s) u.1 p.1 u.2.1 p.2,
    u.2.2.2.trans (frameSquare (reading s))⟩

end Seeker.Frame194
