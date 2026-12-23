/-
name: APFVoid_on_316_either_of_two_banks_tells_the_kept_leaf_from_the_others_and_starting_the_partner_afresh_after_each_answer_puts_a_half_where_the_crossed_pair_has_nothing
title: On 316 either of two banks tells the kept leaf from the others, and starting the partner afresh after each answer puts a half where the crossed pair has nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. dualRead, named: one question on either bank, set beforehand, tells the kept leaf, and two agree; at the whole price, on both launches.
 2. coordinateHalf, restartMatchingMass: if the partner is any ordinary room chosen anew after each answer, half of the weight falls on the entries that the crossed pair leaves empty.
 3. crossedTwoIff: the score of two is reached exactly when both of those are empty.
note: A control on records that agree. "Chance" in the names is a share computed from the settings, and no chance is claimed. P10 is not derived and stays counted, once. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OnePlaceOnEachBankForEitherAnswerOf316
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem

set_option autoImplicit false

namespace Astra.CrossedControl316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Astra.Apparatus316 Astra.RecordRefinement316

open Seeker.Families090 (cellTest90)

open Seeker.Reuse116 (remaining)

open APFOne.OccupiedFlight (charge)

open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

private theorem pairOfPins (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Ending) (right kept : Bool) :
    value ((output s i).2.2 (pin right kept)) = true ↔ kept = decide (i = .kept) := by
  have q := (paid_action hc p l r).1 i
  have h := (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) 17).1.symm.trans
    (protected_pointer hc p l r i).2
  have a := (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) 12).1.symm.trans
    (alternative_pointer hc p l r i).2
  change value ((output s i).2.2 17) = true ↔ i = .kept at h
  change value ((output s i).2.2 12) = true ↔ i ≠ .kept at a
  -- Each pair of corresponding cells is definitionally equal after the copy.
  cases right <;> cases kept
  · exact a.trans (by cases i <;> decide)
  · exact h.trans (by cases i <;> decide)
  · exact a.trans (by cases i <;> decide)
  · exact h.trans (by cases i <;> decide)

/-- Each offered query is fixed in advance. Every successful one restores the identical room. -/
theorem dualRead (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Ending) (right a b : Bool) :
    let v := prefixWord w s i
    let z := output s i
    let u := (v.append (tap right a)).append (tap (!right) b)
    paid C hr x u z ↔ a = decide (i = .kept) ∧ b = decide (i = .kept) := by
  intro v z u
  have q : paid C hr x v z := (paid_action hc p l r).1 i
  have read (k d : Bool) (t : Room) :
      Executes step (tap k d) z t ↔ d = decide (i = .kept) ∧ t = z := by
    rw [tap,Seeker.Cells151.readIff]
    change (value (z.2.2 (pin k d)) = true ∧ _) ↔ _
    rw [pairOfPins hc p l r]
  constructor
  · intro yes
    obtain ⟨z1,first,second⟩ := (executes_append step _ _ _ _).mp yes.1
    obtain ⟨z0,prior,one⟩ := (executes_append step _ _ _ _).mp first
    have eq := uniqueEnd v prior q.1
    subst z0
    obtain ⟨ha,eq1⟩ := (read right a z1).mp one
    subst z1
    exact ⟨ha,((read (!right) b z).mp second).1⟩
  · rintro ⟨ha,hb⟩
    have p1 := appendPaid q _ ((read right a z).mpr ⟨ha,rfl⟩) q.2.2.1
      (Seeker.Cells151.cost (.inr (pin right a)))
    exact appendPaid p1 _ ((read (!right) b z).mpr ⟨hb,rfl⟩) q.2.2.1
      (Seeker.Cells151.cost (.inr (pin (!right) b)))

/-- At both original launches the three leaves share one prepared prefix.
    The two tap addresses belong to different physical banks of this receiver. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (side : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site side Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room), let w := Seeker.Domain089.serveThenSettle89.append extra
      ∀ (i : Ending) (right : Bool), let d := decide (i = .kept)
        let u := ((prefixWord w s i).append (tap right d)).append (tap (!right) d)
        paid C hr x u (output s i) ∧ charge u = Seeker.Dispatch.keys ∧
          ∀ ε, bill86 ε u = 3 * ε := by
  intro hr x
  obtain ⟨_,_,_,_,_,_,_,_,_,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc side
  refine ⟨extra,s,?_⟩
  intro w i right d u
  have q := (dualRead hc p l r i right d d).mpr ⟨rfl,rfl⟩
  exact ⟨q,q.2.2.2.1,q.2.2.2.2.1⟩

/-- A single calibrated coordinate of any original two-ring amplitude has mass one half. -/
theorem coordinateHalf (s : Room) (j : Fin 2) : Complex.normSq (unitPair s j) = 1/2 := by
  rw [element]
  obtain ⟨a,b⟩ := signAt s j
  cases a <;> cases b <;>
    norm_num [component, APFMark.Inside.signZ, GaussianInt.toComplex, Complex.normSq_apply,
      Complex.div_ofNat_re, Complex.div_ofNat_im]

/-- Restarting the partner as any ordinary 313 room after each phase record
    puts half of each bin in the forbidden matching coordinate. This even
    allows the room to depend on the record and on which factor was tested. -/
theorem restartMatchingMass (room : Fin 2 → Room) (weights : Fin 2 → ℝ)
    (total : weights 0 + weights 1 = 1) :
    weights 0 * Complex.normSq (unitPair (room 0) 0) +
    weights 1 * Complex.normSq (unitPair (room 1) 1) = 1/2 := by
  rw [coordinateHalf,coordinateHalf]
  linarith

/-- For each normalized two-bit table the signed score in Sib's label
    convention is off-diagonal mass minus diagonal mass, hence 1 - 2d.
    The two forbidden masses can be tested without choosing a split
    between the two allowed outcomes. -/
theorem crossedTwoIff (dYZ dZY : ℝ) (h : 0 ≤ dYZ) (k : 0 ≤ dZY) :
    (1 - 2*dYZ) + (1 - 2*dZY) = 2 ↔ dYZ = 0 ∧ dZY = 0 := by
  constructor
  · intro e
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    norm_num

end Astra.CrossedControl316
