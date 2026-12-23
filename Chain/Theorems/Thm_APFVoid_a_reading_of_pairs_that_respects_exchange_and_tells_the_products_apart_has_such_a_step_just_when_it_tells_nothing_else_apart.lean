/-
name: APFVoid_a_reading_of_pairs_that_respects_exchange_and_tells_the_products_apart_has_such_a_step_just_when_it_tells_nothing_else_apart
title: A reading of pairs that respects exchange and tells the products apart has such a step just when it tells nothing else apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. squareIff: for a reading of the sixteen held pairs that respects exchange and tells the four products apart, a step as in pairForced exists just when pairs with
    one product read alike.
 2. enhancedCannot: the one additive answer of row 4287, the product with the top left entry added, has no such step.
 3. measuredHalf: on the original launch two knocks of either member turn the whole joint array over.
note: An equivalent form of the shared turn on the held pairs, and no derivation of it. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_WhenAReadingOfPairsHasAStepWhoseSquareIsTheHalfTurn
import Theorems.Thm_APFVoid_a_step_on_the_readings_of_pairs_that_done_twice_is_a_members_half_turn_makes_the_two_members_turns_read_alike
import Theorems.Thm_APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike
import Definitions.Def_APFVoid_SixPairsInThreeSwapsAndTheArrayOfEach
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper

set_option autoImplicit false

namespace Astra.DeliveredSquare316

open APFSib.JointSheets Astra.ExchangeMates316 Seeker.Keep233

private theorem codes (p q : Six) :
    productReading (matrix p)=productReading (matrix q) →
    p=q ∨ (p.2=q.2 ∧ ((p.1=1 ∧ q.1=2) ∨ (p.1=2 ∧ q.1=1))) :=
  (show ∀ p q : Six, productReading (matrix p)=productReading (matrix q) →
    p=q ∨ (p.2=q.2 ∧ ((p.1=1 ∧ q.1=2) ∨ (p.1=2 ∧ q.1=1))) from by decide) p q

private theorem turnStable : ∀ a b c d : Signs,
    productReading (rawPair a b)=productReading (rawPair c d) →
    productReading (rawPair (spin a) b)=productReading (rawPair (spin c) d) := by decide

theorem squareIff {Y : Type*} (R : JointM → Y)
    (swap : ∀ a b, R (rawPair a b).transpose=R (rawPair a b))
    (head : ∀ a b c d, R (rawPair a b)=R (rawPair c d) →
      productReading (rawPair a b)=productReading (rawPair c d)) :
    hasStep R ↔ ∀ a b c d, productReading (rawPair a b)=productReading (rawPair c d) →
      R (rawPair a b)=R (rawPair c d) := by
  constructor
  · rintro ⟨T,closed,twice⟩
    have sep := pairForced R swap head T closed twice
    rw [reachedSample.1,reachedSample.2] at sep
    have equal (b : Bool) : R (matrix (2,b))=R (matrix (1,b)) := by
      cases b with
      | false => exact sep
      | true =>
        have run (i : Fin 3) : T (T (R (matrix (i,false))))=R (matrix (i,true)) :=
          (twice _ _).trans (congrArg R (negative (i,false)).symm)
        exact ((run 2).symm.trans (congrArg (fun z => T (T z)) sep)).trans (run 1)
    have represented (a b : Signs) : ∃ p : Six, R (rawPair a b)=R (matrix p) ∧
        productReading (rawPair a b)=productReading (matrix p) := by
      obtain ⟨p,h|h⟩ := cover a b
      · exact ⟨p,congrArg R h,congrArg productReading h⟩
      · have tr : ∀ p : Six, productReading (matrix p).transpose=productReading (matrix p) := by decide
        exact ⟨p,(congrArg R h).trans (swap _ _),(congrArg productReading h).trans (tr p)⟩
    intro a b c d h
    obtain ⟨⟨i,s⟩,l,m⟩ := represented a b
    obtain ⟨⟨j,t⟩,r,n⟩ := represented c d
    refine l.trans (Eq.trans ?_ r.symm)
    rcases codes (i,s) (j,t) ((m.symm.trans h).trans n) with e|⟨st,ij⟩
    · rw [e]
    · change s=t at st; subst t
      rcases ij with ⟨hi,hj⟩|⟨hi,hj⟩ <;> change i=_ at hi <;> change j=_ at hj <;> subst i <;> subst j
      · exact (equal s).symm
      · exact equal s
  · intro same
    classical
    let reached (y : Y) := ∃ p : Signs × Signs, R (rawPair p.1 p.2)=y
    let T (y : Y) := if h : reached y then R (rawPair (spin h.choose.1) h.choose.2) else y
    have acts (a b : Signs) : T (R (rawPair a b))=R (rawPair (spin a) b) := by
      have h : reached (R (rawPair a b)) := ⟨(a,b),rfl⟩
      simp only [T,dif_pos h]
      exact same _ _ _ _ (turnStable _ _ _ _ (head _ _ _ _ h.choose_spec))
    refine ⟨T,fun a b => ⟨spin a,b,acts a b⟩,?_⟩
    intro a b
    rw [acts,acts]
    exact congrArg R ((show ∀ a b : Signs, rawPair (spin (spin a)) b = -rawPair a b from by decide) a b)

theorem enhancedCannot : ¬ hasStep oneNumber := by
  intro step
  obtain ⟨T,c,t⟩ := step
  exact failedAtSample (pairForced oneNumber (fun a b => symmetric (rawPair a b))
    (show ∀ a b c d : Signs, oneNumber (rawPair a b)=oneNumber (rawPair c d) →
      productReading (rawPair a b)=productReading (rawPair c d) from by decide) T c t)

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Knock132

open Seeker.Meet317 (Local raw)

open Astra.KnockAfterKeeper316

theorem measuredHalf {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}
    (p : paid C hr x w z) :
    joint (reached z 2 0).2 = -joint z.2 ∧ joint (reached z 0 2).2 = -joint z.2 := by
  have l := executed p 2 0
  have r := executed p 0 2
  constructor
  · rw [raw,raw,l.2.2.1,l.2.2.2]
    exact (show ∀ a b : Signs, rawPair (rotate 2 a) b = -rawPair a b from by decide) _ _
  · rw [raw,raw,r.2.2.1,r.2.2.2]
    exact (show ∀ a b : Signs, rawPair a (rotate 2 b) = -rawPair a b from by decide) _ _

end Astra.DeliveredSquare316
