/-
APF Foundation Ledger — private research, Seeker 302
name: APFSeeker_two_distinct_held_answers_recover_to_one_profile_without_keeping_a_record
title: Recovery after every script does not require recovering the initial side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Paper 10 v1.26, B02 and B06, master 032eba81 and Seeker 301.
statement: From each captured trial and after any finite script the same empty-charge extension reaches the same held profile. Every suffix keeps its execution and whole-prefix capacity conditions.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_unconditional_word_recovers_a_hold_after_each_of_the_original_disturbances

import Theorems.Thm_APFSeeker_the_fixed_recovery_word_settles_every_gate_setting_at_either_unchanged_input

set_option autoImplicit false

namespace Seeker.Recovery302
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

open Seeker.Latch301
open APFPaper1.Enforce
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord KeepsNoRecord)

variable {C : NNReal} {n : Fin 4}

theorem settled (s : Room) :
    let y := stateAt s recover
    context89 y.2 0 = fieldAt (target (context89 s.2 0).1) ∧
    held (context89 y.2 0) := by
  have e := (travel s recover).2.2.2.2.trans (allSettings _ _)
  refine ⟨e,?_⟩
  rw [e]
  exact (Interface149.eightAll _ _).mpr ⟨target (context89 s.2 0).1,rfl,rfl⟩

/-- Every script includes its chosen length. This can be any command
prefix of the earlier eraser, including the cut with all eight gates dark. -/
theorem afterScript (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (v : Bool) (u : Script) :
    let z := result (stopped n v k m) u
    let p := (historyTo n v k m).append (commands u)
    let y := stateAt z recover
    Complete C hr b p z ∧
    Complete C hr b (p.append (word recover)) y ∧
    held (context89 y.2 0) ∧ context89 y.2 0 = fieldAt 2 ∧
    agrees y (stopped n false k m) := by
  obtain ⟨d,l,t,g,_,r⟩ := disturbed hc hr b h k m hk v u
  obtain ⟨_,_,_,l',p',_,_,_,_,_,g',_,r'⟩ := capture hc hr b h false k m hk
  let z := result (stopped n v k m) u
  obtain ⟨_,G,O,R,_⟩ := travel z recover
  obtain ⟨e,f⟩ := settled z
  change context89 z.2 0 = _ at t
  rw [t] at e
  have lit : ∀ i, value ((stateAt z recover).2.1 i) = true :=
    fun i => (congrArg value (congrFun O i)).trans (l i)
  refine ⟨d,continuation hr b _ z d l recover,f,e,
    G.trans (g.trans g'.symm),fun i => (lit i).trans (l' i).symm,Profile186.cells _ _ ?_⟩
  intro j
  fin_cases j
  · exact e.trans (show context89 (stopped n false k m).2 0 = fieldAt 2 from p').symm
  · exact R.trans (r.trans r'.symm)

theorem settledReturn (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) (v : Bool) :
    let x := stopped n v k m
    let y := stateAt x recover
    let p := historyTo n v k m
    Complete C hr b p x ∧ Executes step (word recover) x y ∧
    Complete C hr b (p.append (word recover)) y ∧
    held (context89 y.2 0) ∧ context89 y.2 0 = fieldAt 2 ∧
    agrees y (stopped n false k m) := by
  obtain ⟨_,_,d,l,_⟩ := capture hc hr b h v k m hk
  have endAt := (afterScript hc hr b h k m hk v []).2.2
  simp only [result,List.foldl_nil] at endAt
  exact ⟨d,(travel (stopped n v k m) recover).1,continuation hr b _ _ d l recover,endAt⟩

theorem sameEnd (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (h : ready n)
    (k m : Nat) (hk : 2 ≤ k) :
    let y := fun v => stateAt (stopped n v k m) recover
    let q := fun v => (historyTo n v k m).append (word recover)
    InClass C gTwo (y true) = InClass C gTwo (y false) ∧
    ∀ {g : Ctx} (w : Word Fr gTwo g),
      InClass C gTwo (launch b) ⟨g,(q true).append w⟩ ↔
      InClass C gTwo (launch b) ⟨g,(q false).append w⟩ := by
  intro y q
  have e := fun v => (settledReturn hc hr b h k m hk v).2.2.2.2.2
  have run := fun v => (settledReturn hc hr b h k m hk v).2.2.1
  refine ⟨(agree_gives_same_profile C _ _ (e true)).trans
    (agree_gives_same_profile C _ _ (e false)).symm,?_⟩
  intro g w
  rw [(run true).2.2.2.2.2 w,(run false).2.2.2.2.2 w]
  exact and_congr ((Return297.moves w (e true)).2.trans
    (Return297.moves w (e false)).2.symm) Iff.rfl

end Seeker.Recovery302
