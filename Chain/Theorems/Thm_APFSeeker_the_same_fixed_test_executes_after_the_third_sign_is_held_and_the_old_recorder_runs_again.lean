/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_the_same_fixed_test_executes_after_the_third_sign_is_held_and_the_old_recorder_runs_again
title: The same final test works after the third input physically occupies a held slot and the receiver records again
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: The same final test works after the third input physically occupies a held slot and the receiver records again.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_one_output_table_works_for_every_first_pair_and_either_place_of_the_returned_sign

set_option autoImplicit false

namespace Seeker.Factor236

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

theorem recordedCode {C : NNReal} {hr : Respects C} {x s t : Room}
    {m left : Bool} {a b c : Signs} {w : Word Fr gTwo gTwo}
    (q : process hr x s m left a b c w t) :
    code (finish m t) = unpack (second m left a b c) := by
  rw [firstCode]
  unfold again
  exact congrArg unpack (arranged m left a b c t q.2.2.2.1)

/-- The same final native word is chosen before all presentations.
The order and three input signs are externally offered. The input
positions and previous answer occur in the actual process trace. -/
theorem fixedTest {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) {m : Bool} {T : Question} (k : allThree hr x s w m T) :
    ∃ f : Signs → Bool, ∀ (left : Bool) (a b c : Signs),
    ∃ (v : Word Fr gTwo gTwo) (t : Room),
      process hr x s m left a b c (w.append v) t ∧
      let z := ((w.append v).append (recorder m)).append (ask f)
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T a b c = true) ∧
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T a c b = true) ∧
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T c a b = true) ∧
      charge z = keys ∧
      (T a b c = true → paid C hr x z (answered f (finish m t))) := by
  obtain ⟨f,h⟩ := oneTable ((triangleIff p m T).mp k)
  refine ⟨f,?_⟩
  intro left a b c
  obtain ⟨v,t,q⟩ := afterPrefix p m left a b c
  have r := q.2.2.2.2.1
  obtain ⟨u,d⟩ := askIff r f
  have eq := recordedCode q
  obtain ⟨i,j,l⟩ := h left a b c
  rw [eq] at u
  refine ⟨v,t,q,?_,?_,?_,d,?_⟩
  · rwa [i] at u
  · rwa [j] at u
  · rwa [l] at u
  · intro yes
    apply askPaid r
    rw [eq,i,yes]

theorem originalFixed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (m : Bool) (T : Question) (k : triangle (result m) T) :
    let x := start site b named83
    ∃ f : Signs → Bool, ∀ (left : Bool) (a d c : Signs),
    ∃ (v : Word Fr gTwo gTwo) (t : Room),
      process hr x (afterService89 named83) m left a d c (serveThenSettle89.append v) t ∧
      let z := ((serveThenSettle89.append v).append (recorder m)).append (ask f)
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T a d c = true) ∧
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T a c d = true) ∧
      (InClass C gTwo x ⟨gTwo,z⟩ ↔ T c a d = true) ∧
      charge z = keys ∧
      (T a d c = true → paid C hr x z (answered f (finish m t))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := launch C hc hr b
  exact fixedTest p ((triangleIff p m T).mpr k)

end Seeker.Factor236
