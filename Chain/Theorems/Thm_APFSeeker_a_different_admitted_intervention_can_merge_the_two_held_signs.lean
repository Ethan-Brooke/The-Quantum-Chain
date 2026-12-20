/-
APF Foundation Ledger — private research, Seeker 301
name: APFSeeker_a_different_admitted_intervention_can_merge_the_two_held_signs
title: Persistence under re-entry and a paid erasure control
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 300.
statement: Both signs are fixed under every word of exchanges and tick updates. A different common intervention in the original grammar takes both to the same held phase and continuation profile.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_signs_survive_every_finite_number_of_further_knocks_and_rereads

set_option autoImplicit false

namespace Seeker.Latch301
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Domain089 (context89)
open Seeker.Prepare150 (reached)
open Seeker.Time185 (startLeg)
open Seeker.Origin188
open APFOne.ReturnTest APFOne.TurnWriter
open Seeker.Timing299
open APFPaper5.K2 (heldFamily recordedClass)

open Seeker.Record300
open APFMark.Inside (twoModulators Wire)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Split150 (tick)
open APFSib.E4Ring (ofCode)
open Seeker.Interface149 (input eight)
open Seeker.Prepare150 (nextPhase atPhase knocks)

variable {C : NNReal} {n : Fin 4}

theorem protectedSign (v : Bool) (cs : List Bool) :
    trajectory (fieldAt (pole v)) cs = fieldAt (pole v) := by
  induction cs with
  | nil => rfl
  | cons c u ih =>
    have fixed : transition (fieldAt (pole v)) c = fieldAt (pole v) := by
      cases c
      · exact (signs v).1
      · cases v <;> exact Prod.ext rfl (funext (by decide +kernel))
    change trajectory (transition (fieldAt (pole v)) c) u = _
    rw [fixed,ih]

theorem protectedRead (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (k m : Nat) (hk : 2 ≤ k) (cs : List Bool) :
    let z := progress (stopped n v k m) cs
    let q := (historyTo n v k m).append (sequenceWord cs)
    Complete C hr b q z ∧ atPhase 0 z (pole v) ∧
    (∀ e, InClass C gTwo (launch b) ⟨gTwo,q.append (readingWord n 3 e)⟩ ↔ v = e) ∧
    ∀ a, Complete C hr b (q.append (repetitions (readingWord n 3 v) a)) z := by
  intro z q
  obtain ⟨_,_,d,l,p,_,_,_,_,_,_,o,_⟩ := capture hc hr b h v k m hk
  obtain ⟨_,_,_,o',_,t⟩ := execute (stopped n v k m) cs
  have run := appendAt hr b _ _ d l cs
  have eq : context89 z.2 0 = fieldAt (pole v) :=
    t.trans ((congrArg (fun x => trajectory x cs) (show _ = fieldAt (pole v) from p)).trans
      (protectedSign v cs))
  have sign : value (z.2.2 (Timed150.j 0 3)) = v := by
    rw [Timed150.rawGate,eq]
    exact (signs v).2.2.2.1
  have hs := congrFun (o'.trans o) 0
  refine ⟨run,eq,?_,repeatPaid hr b q z run hs 3 v sign⟩
  intro e
  exact (signedRead C hr b q z run _ e _ hs).1.trans (by rw [sign])

theorem mergedCode (v : Bool) :
    run (eight (pole v)) clearSigns = (ofCode 0).2 ∧
    run (eight (pole v)) (clearSigns ++ [1,2,0,0,0,2]) = eight 0 := by
  cases v <;> exact ⟨funext (by decide +kernel),funext (by decide +kernel)⟩

theorem reset (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (v : Bool) (k m : Nat) (hk : 2 ≤ k) :
    let u : Script := clearSigns ++ [1,2,0,0,0,2]
    let y := result (stopped n v k m) u
    let ref := reached 0 n.val home
    Complete C hr b ((historyTo n v k m).append (commands u)) y ∧
    held (context89 y.2 0) ∧ agrees y ref := by
  intro u y ref
  obtain ⟨_,_,d,l,p,_,_,_,_,_,g,_,r⟩ := capture hc hr b h v k m hk
  have low : context89 (stopped n v k m).2 0 = (false,eight (pole v)) := by
    rw [show context89 (stopped n v k m).2 0 = fieldAt (pole v) from p]
    exact Prod.ext (signs v).2.1 rfl
  obtain ⟨ok,lit,z,g',_,r'⟩ := Origin188.extend C hr b _ _ _ u d l low
  have phase : context89 y.2 0 = fieldAt 0 := z.trans
    (Prod.ext rfl (mergedCode v).2)
  have refLit := (physical hc hr b h []).2.1
  refine ⟨ok,?_,g'.trans g,fun i => (lit i).trans (refLit i).symm,Profile186.cells _ _ ?_⟩
  · rw [phase]
    exact (Interface149.eightAll _ _).mpr ⟨0,rfl,rfl⟩
  · intro i
    fin_cases i
    · exact phase.trans (show context89 ref.2 0 = fieldAt 0 from h).symm
    · exact r'.trans r

theorem erasure (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    let u : Script := clearSigns ++ [1,2,0,0,0,2]
    let y := fun v => result (stopped n v k m) u
    let q := fun v => (historyTo n v k m).append (commands u)
    (∀ v, Complete C hr b (q v) (y v) ∧ held (context89 (y v).2 0)) ∧
    InClass C gTwo (y true) = InClass C gTwo (y false) ∧
    ∀ {g : Ctx} (w : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(q true).append w⟩ ↔
      InClass C gTwo (launch b) ⟨g,(q false).append w⟩ := by
  intro u y q
  have both := fun v => reset hc hr b h v k m hk
  have eq := fun v => (both v).2.2
  refine ⟨fun v => ⟨(both v).1,(both v).2.1⟩,
    (agree_gives_same_profile C _ _ (eq true)).trans
      (agree_gives_same_profile C _ _ (eq false)).symm,?_⟩
  intro g w
  rw [(both true).1.2.2.2.2.2 w,(both false).1.2.2.2.2.2 w]
  exact and_congr ((Return297.moves w (eq true)).2.trans
    (Return297.moves w (eq false)).2.symm) Iff.rfl

end Seeker.Latch301
