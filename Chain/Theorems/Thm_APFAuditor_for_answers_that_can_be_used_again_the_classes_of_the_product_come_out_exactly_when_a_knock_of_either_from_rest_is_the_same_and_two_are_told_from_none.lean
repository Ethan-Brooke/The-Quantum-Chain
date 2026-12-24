/-
name: APFAuditor_for_answers_that_can_be_used_again_the_classes_of_the_product_come_out_exactly_when_a_knock_of_either_from_rest_is_the_same_and_two_are_told_from_none
title: For answers that can be used again, the classes of the product come out exactly when a knock of either from rest is the same and two are told from none
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 240, 21 December 2026, Closet auditor/240, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 "Can be used again": equal answers stay equal when the same knock is given to both.
 1. propagate, slide, axis, twoChecks: with that for both members, two comparisons are the whole of it. Nothing is asked of the kind of answer, its turns or its number of rings.
 2. fold: if the answer is the same changed over, "used again" for one member is enough.
 3. contrast: a table that is the same changed over, has four values and tells two knocks from none, and does not have the classes. It cannot be used again.
 4. stableOfLater, paidCriterion: the same in paid futures, when one later word does each knock.
note: So unordered pairs are ten, and four products take one thing more. That equal answers stay equal under a member's knock is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AnAnswerOnSixteenSettingsThatCanBeUsedAgain
import Theorems.Thm_APFSeeker_one_crossing_at_a_settled_modulator_is_one_forward_quarter_turn_and_one_fixed_wire_gives_it_to_both_rings_from_either_side
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive

set_option autoImplicit false

namespace Seeker.Fold240

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Cycle326 Contact326 Whole335 Actual335

open Pair339 Moves339 Flag321

open Moments340 Spread340 Clock341

open APFPaper5.K1

open Trace341 (visited)

open Flow342 (give)

variable {Y : Type*} {R : Pattern → Y}

theorem propagate (a : stable R left) (b : stable R right)
    (e : R (left home) = R (right home)) (p : Pattern) :
    R (left p) = R (right p) :=
  Orbit339.allInputs (fun u => R (left u) = R (right u)) e
    (fun _ h => a _ _ h) (fun _ h => b _ _ h) p

theorem slide (h : ∀ p, R (left p) = R (right p)) (p : Pattern) :
    R p = R (base,(quiet ∘ reverseRight) p) := by
  have step (m : ℕ) (z : Signs) : R (spin^[m] base,z) = R (base,spin^[m] z) := by
    induction m generalizing z with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply spin n z]
      exact (h (spin^[n] base,z)).trans (ih (spin z))
  have e := step (Six335.count p.1) p.2
  rw [Feed335.place] at e
  have t : spin^[Six335.count p.1] p.2 = (quiet ∘ reverseRight) p := by
    rcases p with ⟨⟨i,j⟩,m,n⟩
    cases i <;> cases j <;> cases m <;> cases n <;> decide
  rw [t] at e
  exact e

theorem axis (b : stable R right) (live : R (right (right home)) ≠ R home) :
    Function.Injective (fun z : Signs => R (base,z)) := by
  let F := fun z : Signs => R (base,z)
  have advance {i j : Signs} (h : F i = F j) : F (spin i) = F (spin j) :=
    b (base,i) (base,j) h
  have d02 : F base ≠ F Cycle326.two := fun h => live h.symm
  have d01 : F base ≠ F one := fun h => d02 (h.trans (advance h))
  have d03 : F base ≠ F three := fun h => d01 (advance h).symm
  have d23 : F Cycle326.two ≠ F three := fun h => d03 (advance h).symm
  have d13 : F one ≠ F three := fun h => d02 (advance h).symm
  have d12 : F one ≠ F Cycle326.two := fun h => d23 (advance h)
  rintro ⟨i,j⟩ ⟨m,n⟩ k
  cases i <;> cases j <;> cases m <;> cases n <;>
    first | rfl | exact (d01 k).elim | exact (d02 k).elim | exact (d03 k).elim
          | exact (d12 k).elim | exact (d13 k).elim | exact (d23 k).elim
          | exact (d01 k.symm).elim | exact (d02 k.symm).elim | exact (d03 k.symm).elim
          | exact (d12 k.symm).elim | exact (d13 k.symm).elim | exact (d23 k.symm).elim

/-- A single collision and a single separation on a table closed under re-use.
    No operation on the answer type, orientation, ring count or dimension. -/
theorem twoChecks (a : stable R left) (b : stable R right) :
    total R ↔ R (left home) = R (right home) ∧ R (right (right home)) ≠ R home := by
  constructor
  · intro h
    exact ⟨(h _ _).mpr ((Six335.exactly _ Six335.live _ _).mp rfl),
      fun e => (by decide : (quiet ∘ reverseRight) (right (right home)) ≠
        (quiet ∘ reverseRight) home) ((Six335.exactly _ Six335.live _ _).mpr ((h _ _).mp e))⟩
  · rintro ⟨e,l⟩ p r
    have z := slide (propagate a b e)
    rw [z p,z r,← Six335.exactly _ Six335.live]
    exact (axis b l).eq_iff

/-- If the full answer descends through exchange, one stable port is enough. -/
theorem fold (a : stable R left) (sw : ∀ p, R p.swap = R p)
    (l : R (right (right home)) ≠ R home) : total R := by
  have b : stable R right := by
    intro p q e
    exact (sw (right p)).symm.trans
      ((a p.swap q.swap ((sw p).trans (e.trans (sw q).symm))).trans (sw (right q)))
  exact (twoChecks a b).mpr ⟨sw (right home),l⟩

theorem contrast :
    (∀ p, bumped p.swap = bumped p) ∧ Function.Surjective bumped ∧
    bumped (right (right home)) ≠ bumped home ∧ ¬ stable bumped left ∧ ¬ total bumped := by
  refine ⟨?_,?_,by decide,?_,?_⟩
  · rintro ⟨⟨i,j⟩,m,n⟩
    cases i <;> cases j <;> cases m <;> cases n <;> decide
  · rintro ⟨i,j⟩
    cases i <;> cases j
    · exact ⟨(one,three),rfl⟩
    · exact ⟨(base,three),rfl⟩
    · exact ⟨home,rfl⟩
    · exact ⟨(base,Cycle326.two),rfl⟩
  · intro h
    exact (by decide : bumped (left home) ≠ bumped (left (right home))) (h home (right home) rfl)
  · intro h
    exact (by decide : bumped (base,Cycle326.two) ≠ bumped (one,one))
      ((h _ _).mpr ((Six335.exactly _ Six335.live _ _).mp rfl))

theorem stableOfLater {V : Family} {T : Pattern → Pattern} (k : later C hr x V T) :
    stable (response C x V) T := by
  obtain ⟨d,run⟩ := k
  intro i j e
  exact (run i).2.symm.trans ((common_suffix e d).trans (run j).2)

theorem paidCriterion {V : Family} (a : later C hr x V left) (b : later C hr x V right) :
    total (response C x V) ↔
      response C x V (left home) = response C x V (right home) ∧
      response C x V (right (right home)) ≠ response C x V home :=
  twoChecks (stableOfLater a) (stableOfLater b)

end Seeker.Fold240
