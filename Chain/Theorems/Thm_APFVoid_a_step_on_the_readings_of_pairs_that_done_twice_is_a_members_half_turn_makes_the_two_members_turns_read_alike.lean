/-
name: APFVoid_a_step_on_the_readings_of_pairs_that_done_twice_is_a_members_half_turn_makes_the_two_members_turns_read_alike
title: A step on the readings of pairs that done twice is a member's half turn makes the two members' turns read alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. noSquare: three disjoint swaps of six things are not any map done twice.
 2. pairForced: let a reading of the held pairs respect exchange and tell the four products apart. If some map of the readings takes each pair's reading to some
    pair's reading, and done twice takes it to that of the pair turned half round, then the reached pair and its exchange read alike after a first knock.
 3. shared: so an additive reading of that kind, where only nought doubles to nought, reads the two members' turns alike on every array.
note: What the map does the first time is not said, and no adding is used in pairForced. That the original joint's own step keeps to the pairs' readings and squares
 to the half turn is not proved: Void and the Auditor place it inside P10. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_SixPairsInThreeSwapsAndTheArrayOfEach
import Theorems.Thm_APFVoid_two_paid_histories_kept_with_the_sign_have_every_later_run_alike_just_when_that_one_answer_agrees_on_what_they_hold

set_option autoImplicit false

namespace Astra.DeliveredSquare316

open APFSib.JointSheets Astra.ExchangeMates316 Seeker.Keep233

private theorem three (g : Fin 3 → Fin 3) (twice : ∀ i, g (g i)=i) : ∃ i, g i=i := by
  have tab : g = ![g 0,g 1,g 2] := by funext i; fin_cases i <;> rfl
  have small : ∀ a b c : Fin 3, (∀ i : Fin 3, (![a,b,c] : Fin 3 → Fin 3) (![a,b,c] i)=i) →
      ∃ i : Fin 3, (![a,b,c] : Fin 3 → Fin 3) i=i := by decide
  have t := small (g 0) (g 1) (g 2)
  rw [← tab] at t
  exact t twice

/-- Three disjoint transpositions cannot be the square of any endomorphism. -/
theorem noSquare (f : Six → Six) (square : ∀ p, f (f p)=other p) : False := by
  have commute (p : Six) : f (other p)=other (f p) := by rw [← square p,square]
  let g (i : Fin 3) := (f (i,false)).1
  have first (i : Fin 3) (b : Bool) : (f (i,b)).1=g i := by
    cases b with
    | false => rfl
    | true => have h := congrArg Prod.fst (commute (i,false)); exact h
  have twice (i : Fin 3) : g (g i)=i := by
    have eq := congrArg Prod.fst (square (i,false))
    exact (first (f (i,false)).1 (f (i,false)).2).symm.trans eq
  obtain ⟨i,h⟩ := three g twice
  have e : f (i,false) = (i,(f (i,false)).2) := Prod.ext h rfl
  generalize bdef : (f (i,false)).2 = b at e
  cases b with
  | false =>
    have h := square (i,false)
    rw [e,e] at h
    exact Bool.noConfusion (congrArg Prod.snd h)
  | true =>
    have k := commute (i,false)
    change f (i,true) = other (f (i,false)) at k
    have h := square (i,false)
    rw [e,k,e] at h
    exact Bool.noConfusion (congrArg Prod.snd h)

theorem cover : ∀ a b : Signs, ∃ p : Six,
    rawPair a b = matrix p ∨ rawPair a b = (matrix p).transpose := by decide

theorem negative : ∀ p : Six, matrix (other p) = -matrix p := by decide

private theorem signCollision : ∀ p q : Six,
    productReading (matrix p)=productReading (matrix q) →
    p=q ∨ (p.2=q.2 ∧ ((p.1=1 ∧ q.1=2) ∨ (p.1=2 ∧ q.1=1))) := by decide

theorem reachedSample :
    knockFirst sample = matrix (2,false) ∧ knockFirst sample.transpose = matrix (1,false) := by decide

/-- Any reading of the original raw pairs that preserves exchange and distinguishes
    the four product headings. No additivity or specified action of a single knock
    is needed. Closing the reached readings under a step whose square is one
    member's actual double knock forces equality on the two trial outputs. -/
theorem pairForced {Y : Type*} (R : JointM → Y)
    (swap : ∀ a b, R (rawPair a b).transpose = R (rawPair a b))
    (head : ∀ a b c d, R (rawPair a b)=R (rawPair c d) →
      productReading (rawPair a b)=productReading (rawPair c d))
    (T : Y → Y) (closed : ∀ a b, ∃ c d, T (R (rawPair a b))=R (rawPair c d))
    (twice : ∀ a b, T (T (R (rawPair a b)))=R (-(rawPair a b))) :
    R (knockFirst sample)=R (knockFirst sample.transpose) := by
  rw [reachedSample.1,reachedSample.2]
  by_contra ne
  let read (p : Six) := R (matrix p)
  have dbl (p : Six) : T (T (read p))=read (other p) := (twice _ _).trans (congrArg R (negative p).symm)
  have diff (b : Bool) : read (2,b) ≠ read (1,b) := by
    cases b with
    | false => exact ne
    | true => intro e; exact ne (((dbl (2,true)).symm.trans (congrArg (fun y => T (T y)) e)).trans (dbl (1,true)))
  have inj : Function.Injective read := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    rcases signCollision (i,b) (j,c) (head _ _ _ _ e) with eq | ⟨bc,h⟩
    · exact eq
    · change b=c at bc; subst c
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> change i=_ at h1 <;> change j=_ at h2 <;> subst i <;> subst j
      · exact False.elim (diff b e.symm)
      · exact False.elim (diff b e)
  have next (p : Six) : ∃ q : Six, T (read p)=read q := by
    obtain ⟨c,d,e⟩ := closed (pair p).1 (pair p).2
    obtain ⟨q,h|h⟩ := cover c d
    · exact ⟨q,e.trans (congrArg R h)⟩
    · exact ⟨q,(e.trans (congrArg R h)).trans (swap _ _)⟩
  choose shift step using next
  apply noSquare shift
  intro p
  apply inj
  exact ((step (shift p)).symm.trans (congrArg T (step p).symm)).trans (dbl p)

theorem shared {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ z : G, z+z=0 → z=0) (swap : ∀ m, R m.transpose=R m)
    (head : ∀ a b c d, R (rawPair a b)=R (rawPair c d) →
      productReading (rawPair a b)=productReading (rawPair c d))
    (T : G → G) (closed : ∀ a b, ∃ c d, T (R (rawPair a b))=R (rawPair c d))
    (twice : ∀ a b, T (T (R (rawPair a b)))=R (-(rawPair a b))) :
    ∀ m, R (knockSecond m)=R (knockFirst m) :=
  (sampleTest R double swap).mp (pairForced R (fun a b => swap (rawPair a b)) head T closed twice)

end Astra.DeliveredSquare316
