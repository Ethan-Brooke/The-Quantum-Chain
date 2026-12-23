/-
name: APFAuditor_a_receiver_that_comes_back_after_four_uses_with_any_knock_first_and_not_after_two_tells_two_pairs_apart_exactly_when_their_products_differ
title: A receiver that comes back after four uses with any knock first, and not after two, tells two pairs apart exactly when their products differ
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 236, 21 December 2026, Closet auditor/236; research, carried under record 196. Definitions are placed apart from theorems. One proof step is done by counting, in place of a raised limit. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A receiver is any table from the settings of two rings to settings of two rings, used again and again with one ordinary knock before each use.
 1. shifted, rightUnique, offerRange: the four ways to give the knock reach every pair whose sum is one quarter on.
 2. separate, allPhases, predecessor: if it passes, two of its outputs with one sum are the same, and all four sums occur.
 3. classes: so two inputs give one output exactly when they have one product.
note: Neither the product nor a way of reading the answer is assumed. That a joint must pass such a test is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AReceiverOfTwoRingsUsedAgainWithAKnockBeforeEachUseAndTheTestOfFourUses
import Theorems.Thm_APFSeeker_the_whole_bill_does_not_choose_between_three_receivers_that_give_the_same_signed_answer_and_keep_four_eight_or_sixteen_paid_futures
import Definitions.Def_APFSeeker_S336_ThreeReceiversWithOneAnswerAndDifferentSpareSigns

set_option autoImplicit false

namespace Seeker.Audit236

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

open Whole335 Cycle326 Contact326

theorem shifted (m : Signs) (z : Pattern) :
    phase (offerAt m z) = spin (phase z) := by
  rcases m with ⟨i,j⟩
  rcases z with ⟨⟨a,b⟩,c,d⟩
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rightUnique (x y z : Signs) :
    phase (x,y) = phase (x,z) → y = z := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem offerRange (z p : Pattern) (h : phase p = spin (phase z)) :
    ∃ m, offerAt m z = p := by
  have step (a b : Signs) : ∃ m : Signs, spin^[Six335.count m] a = b := by
    rcases a with ⟨i,j⟩
    rcases b with ⟨c,d⟩
    cases i <;> cases j <;> cases c <;> cases d <;> decide
  obtain ⟨m,e⟩ := step z.1 p.1
  have r := (shifted m z).trans h.symm
  change (offerAt m z).1 = p.1 at e
  refine ⟨m,Prod.ext e (rightUnique p.1 _ _ ?_)⟩
  have eq : phase (p.1,(offerAt m z).2) = phase (offerAt m z) := congrArg (fun d => phase (d,(offerAt m z).2)) e.symm
  exact eq.trans r

variable {F : Receiver}

theorem separate (h : passes F) {r t : Pattern}
    (hr : r ∈ Set.range F) (ht : t ∈ Set.range F) (e : phase r = phase t) :
    r = t := by
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨b,rfl⟩ := ht
  obtain ⟨m,g⟩ := offerRange (F a) (offerAt base (F b)) (by rw [shifted,e])
  exact (h.1 a m).symm.trans ((congrArg (fun u => tail3 F (F u)) g).trans (h.1 b base))

theorem allPhases (h : passes F) (k : Signs) : ∃ a, phase (F a) = k := by
  obtain ⟨a,away⟩ := h.2
  let f := nextAt F base
  let x := F a
  have end4 : f (f (f (f x))) = x := h.1 a base
  change f (f x) ≠ x at away
  have d1 : f x ≠ x := fun e => away ((congrArg f e).trans e)
  have d3 : f (f (f x)) ≠ x := fun e => d1 ((congrArg f e).symm.trans end4)
  have d12 : f x ≠ f (f x) := fun e => d1
    (e.trans ((congrArg f e).trans ((congrArg f (congrArg f e)).trans end4)))
  have d13 : f x ≠ f (f (f x)) := fun e => away ((congrArg f e).trans end4)
  have d23 : f (f x) ≠ f (f (f x)) := fun e => away (e.trans ((congrArg f e).trans end4))
  have cover (b c d e : Signs) : b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      ∀ i : Signs, b = i ∨ c = i ∨ d = i ∨ e = i := by
    intro p q r s t v i
    have four : ({b,c,d,e} : Finset (Bool × Bool)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [p,q,r]),Finset.card_insert_of_notMem (by simp [s,t]),Finset.card_insert_of_notMem (by simp [v])]
      rfl
    have mem := Finset.mem_univ i
    rw [← four] at mem
    simpa [eq_comm] using mem
  have hit (z : Pattern) : f z ∈ Set.range F := ⟨offerAt base z,rfl⟩
  have startHit : x ∈ Set.range F := ⟨a,rfl⟩
  rcases cover (phase x) (phase (f x)) (phase (f (f x))) (phase (f (f (f x))))
    (fun e => d1 (separate h (hit _) startHit e.symm))
    (fun e => away (separate h (hit _) startHit e.symm))
    (fun e => d3 (separate h (hit _) startHit e.symm))
    (fun e => d12 (separate h (hit _) (hit _) e))
    (fun e => d13 (separate h (hit _) (hit _) e))
    (fun e => d23 (separate h (hit _) (hit _) e)) k with e|e|e|e
  · exact ⟨a,e⟩
  · exact ⟨offerAt base x,e⟩
  · exact ⟨offerAt base (f x),e⟩
  · exact ⟨offerAt base (f (f x)),e⟩

theorem predecessor (h : passes F) (a : Pattern) :
    F (tail3 F (F a) |> offerAt base) = F a ∧
    spin (phase (tail3 F (F a))) = phase a := by
  refine ⟨h.1 a base,?_⟩
  obtain ⟨b,hb⟩ := allPhases h (spin (spin (spin (phase a))))
  have e : spin (spin (spin (spin (phase a)))) = phase a := by
    generalize phase a = z
    rcases z with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  obtain ⟨m,g⟩ := offerRange (F b) a (by rw [hb,e])
  have r := h.1 b m
  unfold nextAt at r
  rw [g] at r
  rw [r,hb,e]

theorem classes (h : passes F) (a b : Pattern) :
    F a = F b ↔ productReading (array a) = productReading (array b) := by
  rw [← Six335.exactly _ Six335.live]
  change _ ↔ phase a = phase b
  obtain ⟨u,i⟩ := predecessor h a
  obtain ⟨v,j⟩ := predecessor h b
  constructor
  · intro e
    rw [← i,← j,e]
  · intro e
    have r : spin (phase (tail3 F (F a))) = spin (phase (tail3 F (F b))) := i.trans (e.trans j.symm)
    have inj (c d : Signs) : spin c = spin d → c = d := by
      rcases c with ⟨c₁,c₂⟩
      rcases d with ⟨d₁,d₂⟩
      cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> decide
    have hit (z : Pattern) : tail3 F z ∈ Set.range F :=
      ⟨offerAt base (nextAt F base (nextAt F base z)),rfl⟩
    exact u.symm.trans ((congrArg (nextAt F base) (separate h (hit _) (hit _) (inj _ _ r))).trans v)

end Seeker.Audit236
