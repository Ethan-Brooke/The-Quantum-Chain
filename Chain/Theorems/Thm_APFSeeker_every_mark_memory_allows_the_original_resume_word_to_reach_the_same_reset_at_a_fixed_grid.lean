/-
APF Foundation Ledger — private research, Seeker 256
name: APFSeeker_every_mark_memory_allows_the_original_resume_word_to_reach_the_same_reset_at_a_fixed_grid
title: Every memory on the same grid can run the original remaining wires and reach the same reset
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Timing247, Contact249 and Arrival255.
statement: Every memory on the same grid can run the original remaining wires and reach the same reset. Original supplied world. Comparison before service, no controller or schedule axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_three_grid_ticks_can_follow_the_retained_comparison_before_the_same_first_knock
import Definitions.Def_APFSeeker_NativePathsFromTheSameGridAndTheTwoStartConnections

set_option autoImplicit false

namespace Seeker.Start256

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Read246
open Seeker.Timing247 (onset captured observe tag enter)
open Seeker.Contact249
open Seeker.Origin248 (entrance earlierSign)
open Seeker.Ancestry250 (cutAt high)
open Seeker.Arrival255

theorem series {u v : W} (a : quiet u) (b : quiet v) : quiet (u.append v) := by
  intro s
  obtain ⟨t,e⟩ := a s
  obtain ⟨z,f⟩ := b t
  exact ⟨z,combine e f⟩

theorem wires (v : APFMark.Inside.Wire APFMark.Inside.twoModulators.dims) :
    quiet (Timing247.useWire v) := by
  intro s
  obtain ⟨e,k⟩ := Timing247.wireRun v s
  exact ⟨_,e,k,rfl⟩

theorem allMarks : quiet remaining := by
  have a (k : Fin 2) : quiet (nativeWord k) := fun s => ⟨_,hitOne k s⟩
  have both : quiet twiceHere := series (a 0) (a 0)
  have u : quiet choose := series (series (a 1) both) (wires Timing247.takeWire)
  have v : quiet upper := series (series both (wires sharedWire)) (a 1)
  exact series (series (a 0) u) (series both v)

theorem focusAgain {s t a : Room} (e : t.1 = s.1) (p : Executes step focusWord s a) :
    Executes step focusWord t a := by
  have q := (splitAfter (Raw243.resetRun s).1 (FieldLap130.lap false) a).mp p
  have k : (t.1,Pair083.named83) = (s.1,Pair083.named83) :=
    congrArg (fun z : TiedGrid.St => (z,Pair083.named83)) e
  apply (splitAfter (Raw243.resetRun t).1 (FieldLap130.lap false) a).mpr
  rw [k]
  exact q

theorem refocus (x s a : Room) (e : x.1 = s.1)
    (p : Executes step focusWord (endRow s) a) :
    Executes step (remaining.append focusWord) x a := by
  obtain ⟨y,h⟩ := allMarks x
  have g := h.2.2.trans (e.trans (Contact249.path s).2.2.symm)
  exact (executes_append step _ _ _ _).mpr ⟨y,h.1,focusAgain g p⟩

end Seeker.Start256
