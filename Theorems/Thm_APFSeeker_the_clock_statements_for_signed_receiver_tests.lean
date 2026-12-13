/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_clock_statements_for_signed_receiver_tests
title: Clock in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Clock161.lean and its original source and build records.
statement: The two alignment ticks in the old paid word are the first two steps of propagation from the old second make. The new word starts at its literal finish.
-/
import Definitions.Def_APFSeeker_TheClockForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Clock161

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Trial142 (clock context tick reached)

open Seeker.Impulse161 (runField)

private theorem runAppend (L : LinksQ) (ks tail : List (Fin 3)) (f : JField) :
    runField L (ks ++ tail) f = runField L tail (runField L ks f) := by
  induction ks generalizing f with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem flightField (n : Nat) (s : StQ gTwo) :
    (reached n s).1.1.2 = runField s.1.2.1 (axes n) s.1.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tickFirstThrough (clock n + 1) ((reached n s).1.2.1 (clock n+1))
      (reached n s).1.1.2 = _
    rw [axes,runAppend,ih,(Trial142.carried n s).2.2]
    rfl

private theorem tickField (n : Nat) (s : StQ (context n)) :
    (actQO (tick n) s).1.1.2 = tickFirstThrough (clock n+1)
      (s.1.2.1 (clock n+1)) s.1.1.2 := rfl

private theorem tickLinks (n : Nat) (s : StQ (context n)) :
    (actQO (tick n) s).1.2.1 = s.1.2.1 := rfl

private theorem firstTwo (s : StQ (context 19)) :
    (Word160.terminal .across s).1.1.2 = runField s.1.2.1 [2,0]
      (madeFirstF (Word160.detector .across) false s.1.1.2) := by
  simp only [Word160.terminal,tickField,tickLinks]
  rfl

private theorem keptLinks (s : StQ (context 19)) :
    (Word160.terminal .across s).1.2.1 = s.1.2.1 := rfl

/-- The two alignment ticks in the old paid word are the first two steps
of propagation from the old second make. The new word starts at its literal finish. -/
theorem continued (s : StQ (context 19)) (n : Nat) :
    (reached n (Word160.terminal .across s)).1.1.2 =
      runField s.1.2.1 ([2,0] ++ axes n) (madeFirstF (Word160.detector .across) false s.1.1.2) := by
  refine (flightField n (Word160.terminal .across s)).trans ?_
  exact (congrArg₂ (fun L f => runField L (axes n) f) (keptLinks s) (firstTwo s)).trans
    (runAppend s.1.2.1 [2,0] (axes n) _).symm

theorem namedField (n : Nat) (flipped : Bool) (k : Fin 2) :
    (reached n (Input161.room flipped k)).1.1.2 =
      runField (Input161.table flipped) ([2,0] ++ axes n)
        (madeFirstF (Word160.detector .across) false (Input161.prewrite flipped k).1.1.2) := by
  exact (continued (Input161.prewrite flipped k) n).trans (by rw [Input161.linksAt])

end Seeker.Clock161
