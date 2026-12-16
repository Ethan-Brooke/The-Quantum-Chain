/-
APF Foundation Ledger — private research, Seeker 188
name: APFSeeker_the_extra_changing_mark_does_not_descend_to_the_original_occupant
title: The extra changing mark cannot be a physical reading of the original B01 object
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The ten-mark invariant, original trial, the two preparations and equality of profiles for equal grid, listed and internal readings.
statement: The large representation predicts each paid answer. Two actual complete trials have equal B01 ends and equal spent continuations while the extra mark disagrees. No new device or charge is postulated.
-/
import Theorems.Thm_APFSeeker_the_two_extra_crosses_preserve_all_the_original_command_answers
import Theorems.Thm_APFSeeker_the_connected_ten_marks_have_all_five_ring_properties
import Theorems.Thm_APFSeeker_the_paired_sign_tests_compare_the_two_command_domains_on_one_service

set_option autoImplicit false

namespace Seeker.Origin188

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)



theorem sameClass (C : NNReal) (s : Room) (start : context89 s.2 0 = (false,eight 0))
    (u v : List (Fin 3)) (eq : run (eight 0) u = run (eight 0) v) :
    cls C (result s u) = cls C (result s v) := by
  obtain ⟨_,_,g,l,o,r⟩ := along u s _ start
  obtain ⟨_,_,g',l',o',r'⟩ := along v s _ start
  have both : ∀ k, context89 (result s u).2 k = context89 (result s v).2 k := by
    intro k
    fin_cases k
    · exact r.trans ((congrArg (fun x => (false,x)) eq).trans r'.symm)
    · exact o.trans o'.symm
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  exact ⟨g.trans g'.symm,fun i => congrArg value (congrFun (l.trans l'.symm) i),
    Profile186.cells _ _ both⟩

theorem different :
    run (eight 0) [1,1] = run (eight 0) [2,2,0,1] ∧
    trace (embed (eight 0)) [1,1] 8 = false ∧
    trace (embed (eight 0)) [2,2,0,1] 8 = true ∧
    trace (embed (eight 0)) [2,2,2,0] 9 = true := by
  decide +kernel

theorem boundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    APFSib.EightMarks.MeetsAll wider ∧
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let x := result s [1,1]
      let y := result s [2,2,0,1]
      HeldGrid138.OriginalRun C hr b 0 ∧
      (∀ u, Complete C hr b (prefixAt n u) (result s u)) ∧
      (∀ u v, InClass C gTwo (launch b) ⟨gTwo,probeAt n u v⟩ ↔
        trace (trace (embed (eight 0)) u) v 3 = true) ∧
      cls C x = cls C y ∧ residual C x = residual C y ∧
      (∀ q : WordFrom Fr gTwo,
        InClass C gTwo (launch b) ⟨q.1,(prefixAt n [1,1]).append q.2⟩ ↔
        InClass C gTwo (launch b) ⟨q.1,(prefixAt n [2,2,0,1]).append q.2⟩) ∧
      ¬ ∃ d : Obj step resource calibration (cap C) gTwo → Bool,
        ∀ u, d (cls C (result s u)) = trace (embed (eight 0)) u 8 := by
  obtain ⟨n,ok⟩ := named C hc hr
  refine ⟨meets,n,?_⟩
  intro b
  let s := reached 0 n.val home
  obtain ⟨orig,_,hp,q,_⟩ := ok b
  have allDone (u : List (Fin 3)) : Complete C hr b (prefixAt n u) (result s u) := (q u []).1
  have same := sameClass C s hp [1,1] [2,2,0,1] different.1
  have paid := Profile186.toSpent C _ _ same
  refine ⟨orig,allDone,?_,same,paid,?_,?_⟩
  · intro u v
    rw [sameAnswer]
    exact (q u v).2.2.2.2.2.2.1
  · intro v
    have before (u : List (Fin 3)) := Cells151.fromPrefix C _ _ _ (allDone u).1
      (allDone u).2.2.2.1
    exact iff_of_eq (congrFun ((before [1,1]).trans (paid.trans (before [2,2,0,1]).symm)) v)
  · rintro ⟨d,h⟩
    have a := (h [1,1]).trans different.2.1
    have z := (h [2,2,0,1]).trans different.2.2.1
    exact Bool.noConfusion (a.symm.trans ((congrArg d same).trans z))

end Seeker.Origin188
