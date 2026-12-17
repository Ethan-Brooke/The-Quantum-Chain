/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_one_common_continuation_per_remaining_sign_is_exactly_constancy_on_the_first_record
title: A question has a fixed continuation at every remaining sign exactly when the first recording keeps its answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: A question has a fixed continuation at every remaining sign exactly when the first recording keeps its answer.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_the_sign_returned_by_either_recorder_has_a_representative_with_the_second_input_at_rest
import Theorems.Thm_APFSeeker_any_boolean_question_on_the_stored_code_has_a_native_positive_offer_at_the_original_price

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

theorem yesEq (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Necessity uses the whole budgeted domain and just the same offered
suffix. It does not demand an unrestricted measurement of the raw room. -/
theorem mustRespect {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) {m : Bool} {T : Question} (k : available hr x s w m T) :
    ties (result m) T := by
  intro a b d e c eq
  obtain ⟨u,h⟩ := k c
  obtain ⟨v,y,l,g,i,j⟩ := pairAfter p a b
  obtain ⟨r,z,n,f,o,t⟩ := pairAfter p d e
  have same : onPair (result m) y = onPair (result m) z := by
    rw [onPair,onPair,i,j,o,t,eq]
  have yes := (h v y l g).2.1.symm.trans
    (((paidFutures l n (g.trans f.symm) m).mpr same gTwo u).trans (h r z n f).2.1)
  rw [i,j,o,t] at yes
  exact yesEq _ _ yes

/-- Construct an actual continuation from the canonical representative.
The wire is fixed before either of the first two settings is known. -/
theorem compileOffer {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    {m : Bool} {T : Question} (k : ties (result m) T) : available hr x s w m T := by
  intro c
  let f := fun u => T (fromCode m u) origin c
  refine ⟨ask f,?_⟩
  intro v t q _
  have r := recordPaid q m
  have value : f (code (finish m t)) = T (signAt t 0) (signAt t 1) c := by
    rw [firstCode]
    exact (throughOne k _ _ _).symm
  have a := askIff r f
  rw [value] at a
  exact ⟨r,a.1,a.2,fun y => ⟨_,askPaid r f (value.trans y)⟩⟩

theorem binding {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (m : Bool) (T : Question) :
    available hr x s w m T ↔ ties (result m) T :=
  ⟨mustRespect p,compileOffer⟩

theorem triangleIff {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (m : Bool) (T : Question) :
    allThree hr x s w m T ↔ triangle (result m) T := by
  simp only [allThree,triangle,binding p]

end Seeker.Factor236
