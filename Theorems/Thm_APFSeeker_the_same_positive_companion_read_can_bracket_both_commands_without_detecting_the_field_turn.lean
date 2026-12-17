/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_the_same_positive_companion_read_can_bracket_both_commands_without_detecting_the_field_turn
title: The paid positive test brackets either response while the native continuation classes still agree
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: The paid positive test brackets either response while the native continuation classes still agree.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_fixed_companion_is_nonzero_and_the_same_on_both_runs_but_the_signed_comparison_differs
import Theorems.Thm_APFSeeker_no_initial_reference_in_the_original_room_breaks_the_equivalence_of_the_two_commands
import Theorems.Thm_APFSeeker_the_ordered_companion_is_readable_by_a_native_test_before_and_after_the_response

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

theorem changedAtKnock {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) (e : Bool) :
    signAt (beat e s) j ≠ signAt s j := by
  rw [pressReading s p.2.2.1.2.2 j e]
  generalize signAt s j = a
  rcases a with ⟨u,v⟩
  cases u <;> cases v <;> decide

theorem inspectSame (j : Fin 2) (a : Signs) (s : Room) :
    signAt (inspected j a s) j = signAt s j ∧
    referenceAnswer j (inspected j a s) = referenceAnswer j s := by
  have g : signAt (inspected j a s) j = signAt s j := by
    unfold signAt
    rw [(inspectKeeps j a s).2.2]
  refine ⟨g,?_⟩
  unfold referenceAnswer
  rw [readsOwn,readsOwn,g]
  rfl

theorem bracket {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (k j : Fin 2) (ne : k ≠ j) (a : Signs) (ha : signAt s j = a) :
    let test := inspectSign j a
    let m := inspected j a s
    let l := ((w.append test).append (response j)).append test
    let r := ((w.append test).append (substitute (response j))).append test
    let y := inspected j a (pressed j true m)
    let z := inspected j a (pressed j false m)
    paid C hr x (w.append test) m ∧
    signAt m j = a ∧ signAt (beat true m) j ≠ a ∧
    paid C hr x l y ∧ paid C hr x r z ∧
    signAt y j = a ∧ signAt z j = a ∧
    y = rotate gTwo z ∧ cls C y = cls C z ∧
    referenceAnswer j y = quarter * referenceAnswer j s ∧
    referenceAnswer j z = referenceAnswer j s ∧
    (referenceAnswer j y = referenceAnswer j z ↔ amplitude s = 0) ∧
    ∀ {d : Ctx} (u : Word Fr gTwo d),
      InClass C gTwo x ⟨d,l.append u⟩ ↔ InClass C gTwo x ⟨d,r.append u⟩ := by
  intro test m l r y z
  have b : paid C hr x (w.append test) m := inspectPaid p j a ha
  have ref : signAt m j = a := (inspectSame j a s).1.trans ha
  have first : signAt (beat true m) j ≠ a := (changedAtKnock b j true).trans_eq ref
  have still (e : Bool) : signAt (pressed j e m) j = a :=
    (sameCompanion b k j ne e).1.trans ref
  have py : paid C hr x l y := inspectPaid (pressPaid b j true) j a (still true)
  have pz : paid C hr x r z := inspectPaid (alternative b j).1 j a (still false)
  have ey : referenceAnswer j y = referenceAnswer j (pressed j true m) :=
    (inspectSame j a _).2
  have ez : referenceAnswer j z = referenceAnswer j (pressed j false m) :=
    (inspectSame j a _).2
  have em : referenceAnswer j m = referenceAnswer j s := (inspectSame j a s).2
  obtain ⟨t,v⟩ := referenceTurn b k j ne
  refine ⟨b,ref,first,py,pz,(inspectSame j a _).1.trans (still true),
    (inspectSame j a _).1.trans (still false),rfl,Quot.sound (classSame C gTwo z 1),
    ey.trans (t.trans (congrArg (quarter * ·) em)),ez.trans (v.trans em),?_,?_⟩
  · rw [ey,ez]
    exact comparisonIff b k j ne
  · intro d u
    unfold l r
    rw [Word.append_assoc _ test u,Word.append_assoc _ test u]
    exact cannotSplit C x (w.append test) j (test.append u)

end Seeker.Raw239
