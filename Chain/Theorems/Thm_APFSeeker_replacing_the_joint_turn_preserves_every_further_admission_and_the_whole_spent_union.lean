/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_replacing_the_joint_turn_preserves_every_further_admission_and_the_whole_spent_union
title: Substitution in any typed interval preserves all prefix and suffix admission tests and exact charges
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: Substitution in any typed interval preserves all prefix and suffix admission tests and exact charges.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Theorems.Thm_APFSeeker_every_word_has_a_step_for_step_marks_alternative_with_the_same_book_and_raw_marks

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

theorem twicePlain {g h : Ctx} (f : Fr g h) : plain (plain f) = plain f := by
  cases f <;> rfl

theorem twice {g h : Ctx} (u : Word Fr g h) :
    substitute (substitute u) = substitute u := by
  induction u with
  | nil => rfl
  | cons f u ih => rw [substitute,substitute,twicePlain,ih]

theorem admission (C : NNReal) {g h : Ctx} (u : Word Fr g h) (x : St g) :
    InClass C g x ⟨h,u⟩ ↔ InClass C g x ⟨h,substitute u⟩ := by
  change ((∃ z, Executes step u x z) ∧ calibration g
    (keptByFragments keptFrag g u) ≤ cap C g) ↔
    ((∃ y, Executes step (substitute u) x y) ∧ calibration g
    (keptByFragments keptFrag g (substitute u)) ≤ cap C g)
  rw [sameUnion]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨y,b,_⟩ := (exactRun u x z).mp e
    exact ⟨y,b⟩
  · rintro ⟨y,e⟩
    exact ⟨_,(exactRun u x _).mpr ⟨y,e,rfl⟩⟩

theorem interval (C : NNReal) {o g h d : Ctx} (x : St o) (p : Word Fr o g)
    (u : Word Fr g h) (v : Word Fr h d) :
    let a := (p.append u).append v
    let b := (p.append (substitute u)).append v
    resource o ⟨d,a⟩ = resource o ⟨d,b⟩ ∧
      (InClass C o x ⟨d,a⟩ ↔ InClass C o x ⟨d,b⟩) := by
  intro a b
  have same : substitute a = substitute b := by simp only [a,b,everyCut,twice]
  constructor
  · exact (sameUnion o a).symm.trans
      ((congrArg (fun w : Word Fr o d => keptByFragments keptFrag o w) same).trans (sameUnion o b))
  · exact (admission C a x).trans (by rw [same,← admission])

theorem keepTaskAt {C : NNReal} {hr : Respects C} {y : Room}
    (n : ℕ) (h : live C hr ((rotate gTwo)^[n] y)) : live C hr y := by
  have q := liveGrid h y.1.2
  have v := literal (h := gTwo) y n
  rw [v.1,v.2.1] at q
  exact q

theorem replacePaid {C : NNReal} {hr : Respects C} {x s z : Room}
    {w u : Word Fr gTwo gTwo} (p : paid C hr x w s)
    (q : paid C hr x (w.append u) z) :
    ∃ y, paid C hr x (w.append (substitute u)) y ∧
      z = (rotate gTwo)^[countTurns u] y ∧ cls C z = cls C y := by
  obtain ⟨r,e,go⟩ := (executes_append step w u x z).mp q.1
  obtain ⟨y,t,rfl⟩ := (exactRun u r z).mp go
  refine ⟨y,?_,rfl,Quot.sound (classSame C gTwo y _)⟩
  have bound := p.2.1.2
  change calibration gTwo (charge w) ≤ cap C gTwo at bound
  rw [p.2.2.2.1] at bound
  refine certify C hr x _ _ ((executes_append step w _ x y).mpr ⟨r,e,t⟩)
    (keepTaskAt _ q.2.2.1) ?_ bound
  have same : charge (substitute u) = charge u := sameUnion gTwo u
  rw [charge_append,same,← charge_append,q.2.2.2.1]

end Seeker.Raw239
