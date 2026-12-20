/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_no_initial_reference_in_the_original_room_breaks_the_equivalence_of_the_two_commands
title: Every original source and every later word give the same admission under the two single step commands
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: Every original source and every later word give the same admission under the two single step commands.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_replacing_the_joint_turn_preserves_every_further_admission_and_the_whole_spent_union

set_option autoImplicit false

namespace Seeker.Raw239

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

theorem elementary (a : GCtx) (s : St (a,twoModulators)) :
    step _ _ (.knockBoth a) s (beat true s) ∧
    step _ _ (silent a) s (beat false s) ∧
    (beat true s).2 = (beat false s).2 ∧
    (beat true s).1.1 = (beat false s).1.1 := by
  exact ⟨⟨trivial,rfl⟩,⟨trivial,Prod.ext rfl (bothRun s.2).symm⟩,rfl,rfl⟩

theorem sameFromStart (C : NNReal) (a : GCtx) (s : St (a,twoModulators)) :
    InClass C (a,twoModulators) (beat true s) = InClass C (a,twoModulators) (beat false s) :=
  classSame C (a,twoModulators) (beat false s) 1

theorem headOrTail (C : NNReal) {o d : Ctx} (a : GCtx) (x : St o)
    (p : Word Fr o (a,twoModulators)) (u : Word Fr (a,twoModulators) d) :
    let left := (p.append (.single (.knockBoth a))).append u
    let right := (p.append (.single (silent a))).append u
    resource o ⟨d,left⟩ = resource o ⟨d,right⟩ ∧
      (InClass C o x ⟨d,left⟩ ↔ InClass C o x ⟨d,right⟩) :=
  interval C x p (.single (.knockBoth a)) u

theorem fourSteps (j : Fin 2) :
    stepsIn (response j) = 4 ∧ countTurns (response j) = 1 ∧
    stepsIn (substitute (response j)) = 4 ∧ countTurns (substitute (response j)) = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem turnInj : Function.Injective (rotate gTwo) := by
  intro x y eq
  have e := congrArg ((rotate gTwo)^[3]) eq
  change (rotate gTwo)^[4] x = (rotate gTwo)^[4] y at e
  have back (s : Room) : (rotate gTwo)^[4] s = s := by
    obtain ⟨b,m,f⟩ := literal (h := gTwo) s 4
    rw [fourGrid] at f
    exact Prod.ext (Prod.ext b f) m
  exact (back x).symm.trans (e.trans (back y))

theorem alternative {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) :
    paid C hr x (w.append (substitute (response j))) (pressed j false s) ∧
    pressed j true s = rotate gTwo (pressed j false s) ∧
    cls C (pressed j true s) = cls C (pressed j false s) := by
  have t : paid C hr x (w.append (response j)) (pressed j true s) := pressPaid p j true
  obtain ⟨y,q,e,c⟩ := replacePaid p t
  have eq : rotate gTwo (pressed j false s) = rotate gTwo y := e
  have back : pressed j false s = y := turnInj eq
  rw [back]
  exact ⟨q,e,c⟩

theorem cannotSplit (C : NNReal) (x : Room) (w : Word Fr gTwo gTwo) (j : Fin 2) :
    ∀ {d : Ctx} (u : Word Fr gTwo d),
    InClass C gTwo x ⟨d,(w.append (response j)).append u⟩ ↔
    InClass C gTwo x ⟨d,(w.append (substitute (response j))).append u⟩ := by
  intro d u
  exact (interval C x w (response j) u).2

end Seeker.Raw239
