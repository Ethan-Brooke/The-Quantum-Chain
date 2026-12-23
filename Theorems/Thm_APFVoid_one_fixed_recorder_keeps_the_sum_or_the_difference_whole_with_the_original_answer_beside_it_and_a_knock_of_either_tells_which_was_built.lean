/-
name: APFVoid_one_fixed_recorder_keeps_the_sum_or_the_difference_whole_with_the_original_answer_beside_it_and_a_knock_of_either_tells_which_was_built
title: One fixed recorder keeps the sum or the difference whole, with the original answer beside it, and a knock of either tells which was built
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fullBill, wiring, bitsIff, signedFuture, query, signedPin, eventBits: the last wire of the two-port trial changed so that two places show the original answer; the paid futures are exactly those of the chosen number, at the same price.
 2. fineSigns, table, instrument: on the actual leaves of 316 it gives the original answer for either choice.
 3. arrayAddition, ringTest, bothTurnPointer: both numbers add; and a knock of the one and of the other have the same futures exactly for the sum.
 4. named, oldPointerSeparates: on both launches; and the old place, kept as it was, would tell which ring turned.
note: So the original answer serves both, and chooses neither. P10 is not derived and stays counted, once. The room is the original one of 097 or 316, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARecorderOfTheSumOrTheDifferenceWithTwoPlacesForTheOriginalAnswer
import Theorems.Thm_APFSeeker_three_paid_endings_share_one_raw_joint_after_the_copy_and_still_have_different_paid_futures
import Definitions.Def_APFSeeker_S318_TheEndingsAfterTheCopyAndTheirRawJoints

set_option autoImplicit false

namespace Astra.ReceiverRepair318

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local Lead run runAt wireAt last experiment applyWire)

open Seeker.Loss318 Seeker.Close318

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open APFSib.JointSheets

open Astra.RecordRefinement316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem fullBill (d : Bool) (p : paid C hr x w s) :
    Seeker.Persistence307.paid C hr x (writeRecord d w) (recorded d s) :=
  applyWire (experiment p).1 _ (fun _ => rfl)

/-- All original signed bits stay in their old slots. The two extra cells
    are deterministic functions of one of those same bits. -/
theorem wiring (d : Bool) (s : Room) (j : Fin 18) :
    bit (recorded d s) j =
      (if j = 17 then bit (finishAt (only d) s) (pin d (axis d) false)
       else if j = 12 then !bit (finishAt (only d) s) (pin d (axis d) false)
       else bit (finishAt (only d) s) j) := by
  cases d <;> fin_cases j <;> rfl

theorem bitsIff (d : Bool) (s t : Room) :
    bit (recorded d s) = bit (recorded d t) ↔
    bit (finishAt (only d) s) = bit (finishAt (only d) t) := by
  constructor
  · intro h
    funext j
    have e := congrFun h j
    rw [wiring,wiring] at e
    by_cases a : j = 17
    · subst j; rfl
    by_cases b : j = 12
    · subst j; rfl
    simpa [a,b] using e
  · intro h
    funext j
    rw [wiring,wiring,h]

/-- At fixed grid and origin the complete paid future encodes precisely the
    selected signed number. Adding the two pointers discloses no extra bit. -/
theorem signedFuture (d : Bool) (p : paid C hr x w s) (q : paid C hr x v t)
    (g : s.1 = t.1) :
    future C x (writeRecord d w) (writeRecord d v) ↔
      number d (joint s.2) = number d (joint t.2) := by
  rw [withBits (fullBill d p) (fullBill d q) g (fun _ => rfl),bitsIff,
    ← profile _ p q g]
  exact oneNumber d p q g

/-- The old pointer queries are the literal 316 words on the new endpoint. -/
theorem query (d : Bool) (p : paid C hr x w s) (j : Fin 18) :
    remaining C x (writeRecord d w) ⟨gTwo,cellTest90 j⟩ ↔
      bit (recorded d s) j = true := by
  have h := fullBill d p
  exact (atCut h.1 h.2.1 (by rw [h.2.2.2.1]) j).1

theorem signedPin (d : Bool) (p : paid C hr x w s) (i : Fin 2) (neg : Bool) :
    bit (recorded d s) (pin d i neg) =
      decide (component (number d (joint s.2)) i = if neg then -2 else 2) := by
  have h := signTest (only d) (last s) d i neg
  rw [present p, partValue] at h
  rw [wiring]
  cases d <;> fin_cases i <;> cases neg <;> exact h

theorem eventBits (d : Bool) (p : paid C hr x w s) :
    let yes := decide (component (number d (joint s.2)) (axis d) = 2)
    bit (recorded d s) 17 = yes ∧ bit (recorded d s) 12 = !yes := by
  have h := signedPin d p (axis d) false
  rw [wiring] at h
  intro yes
  cases d <;> exact ⟨h,congrArg Bool.not h⟩

/-- The raw sign table is proved from the actual 316 stages and the 318V
    read of the old second ring, before any recorder is applied. -/
theorem fineSigns (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let z := finish s i
    (signAt z 0, signAt z 1) = (match i with
      | .kept => ((true,true),(true,true))
      | .oneKnock => ((true,false),(false,false))
      | .threeKnocks => ((false,true),(false,false))) := by
  have snd := Seeker.Void318.signTable hc p l r i 1
  have stays (y : Room) : signAt (Astra.Apparatus316.coarseRoom y) 1 = signAt y 1 := by
    unfold Astra.Apparatus316.coarseRoom signAt
    rw [(copied _).2.1 1,(Seeker.Frame194.swapCtx y).1]
  rw [Seeker.Void318.out,stays] at snd
  obtain ⟨half,_,_,pd⟩ := identicalTests hc p l r
  have pq := (controls hc (turnPaid p 0) 3 1).2.2.1
  have ak := (stagePaid hc pq (opposite s) 0 (by rw [half]; norm_num)).2
  have a1 := (setting pd 1).2
  have a3 := (setting pd 3).2
  intro z
  change (signAt (finish s i) 0, signAt (finish s i) 1) = _
  cases i with
  | kept =>
    change signAt (finish s .kept) 0 = rotate 0 (signAt (finish s .kept) 1) at ak
    rw [ak,snd]; rfl
  | oneKnock =>
    change signAt (finish s .oneKnock) 0 = rotate 1 (signAt (finish s .oneKnock) 1) at a1
    rw [a1,snd]; rfl
  | threeKnocks =>
    change signAt (finish s .threeKnocks) 0 = rotate 3 (signAt (finish s .threeKnocks) 1) at a3
    rw [a3,snd]; rfl

theorem table (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (d : Bool) (i : Ending) :
    number d (joint (finish s i).2) = shown d i := by
  have h := fineSigns hc p l r i
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  dsimp only [Prod.fst,Prod.snd] at a b
  rw [Seeker.Void318.raw,a,b]
  cases d <;> cases i <;> decide

theorem instrument (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (d : Bool) (i : Ending) :
    let v := writeRecord d (fineWord w s i)
    Seeker.Persistence307.paid C hr x v (recorded d (finish s i)) ∧
    (remaining C x v ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (remaining C x v ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) := by
  intro v
  have f := (readings hc p l r i).1
  have h := eventBits d f
  dsimp only at h
  rw [table hc p l r] at h
  refine ⟨fullBill d f, (query d f 17).trans ?_, (query d f 12).trans ?_⟩
  · rw [h.1]; cases d <;> cases i <;> decide
  · rw [h.2]; cases d <;> cases i <;> decide

/-- The signed quantity carried by each design extends additively over raw arrays. -/
theorem arrayAddition (d : Bool) (X Y : JointM) :
    number d (X+Y) = number d X + number d Y := by
  cases d <;> ext <;> simp [number,productReading,conjReading] <;> ring

/-- The actual either-member knock, followed by the same recorder and tested
    against every paid suffix, distinguishes the two recorder designs. -/
theorem ringTest (d : Bool) (p : paid C hr x w s) :
    future C x (writeRecord d (w.append (nativeWord 0)))
      (writeRecord d (w.append (nativeWord 1))) ↔ d = true := by
  rw [signedFuture d (turnPaid p 0) (turnPaid p 1) rfl,
    Seeker.Void318.raw, Seeker.Void318.raw,
    signTurn s p.2.2.1.2.2 0, signOther s 0 1 (by decide),
    signTurn s p.2.2.1.2.2 1, signOther s 1 0 (by decide)]
  generalize signAt s 0 = left
  generalize signAt s 1 = right
  rcases left with ⟨a,b⟩
  rcases right with ⟨c,e⟩
  cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- A single original cell query on the aligned preparation can test the
    response to turning both rings. The original ending duty selects neither answer. -/
theorem bothTurnPointer (d : Bool) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    remaining C x (writeRecord d w) ⟨gTwo,cellTest90 17⟩ ∧
    (remaining C x (writeRecord d ((w.append (nativeWord 0)).append (nativeWord 1)))
      ⟨gTwo,cellTest90 17⟩ ↔ d = false) := by
  let q := turnPaid p 0
  let t := turnPaid q 1
  rw [query d p, query d t, (eventBits d p).1, (eventBits d t).1,
    Seeker.Void318.raw,Seeker.Void318.raw,signOther (after 0 s) 1 0 (by decide),
    signTurn (after 0 s) q.2.2.1.2.2 1, signTurn s p.2.2.1.2.2 0,signOther s 0 1 (by decide),l,r]
  cases d <;> decide

/-- Both original named launches supply the calibrated starting word for
    the common two-pointer instrument and the direction comparison. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site b Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room),
      let w := Seeker.Domain089.serveThenSettle89.append extra
      paid C hr x w s ∧ signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      ∀ (d : Bool) (i : Ending),
        let v := writeRecord d (fineWord w s i)
        Seeker.Persistence307.paid C hr x v (recorded d (finish s i)) ∧
        (remaining C x v ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
        (remaining C x v ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) := by
  intro hr x
  obtain ⟨_,_,_,_,_,_,_,_,_,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨extra,s,p,l,r,instrument hc p l r⟩

/-- The old cell 12 on a copied held room reads the complement of the
    first sign of the old second ring. This is the literal paid suffix. -/
private theorem oldAlternative (p : paid C hr x w s) :
    remaining C x (w.append Astra.Apparatus316.coarseWord) ⟨gTwo,cellTest90 12⟩ ↔
      (!(signAt s 1).1) = true := by
  let z := Astra.Apparatus316.coarseRoom s
  have h := Astra.Apparatus316.coarsePaid p
  have eq : value (z.2.2 12) = !(signAt z 1).1 := by
    change (Seeker.Domain089.context89 z.2 1).2 2 =
      !(Seeker.Domain089.context89 z.2 1).2 3
    obtain ⟨k,hk⟩ := (Seeker.Reentry303.heldPhase _).mp (h.2.2.1.2.2 1)
    rw [hk]
    fin_cases k <;> rfl
  have same : signAt z 1 = signAt s 1 := by
    unfold z Astra.Apparatus316.coarseRoom signAt
    rw [(copied _).2.1 1,(Seeker.Frame194.swapCtx s).1]
  have cell := (atCut h.1 h.2.1 (by rw [h.2.2.2.1]) 12).1
  change _ ↔ value (z.2.2 12) = true at cell
  rw [eq,same] at cell
  exact cell

/-- A global drop-in replacement preserving this old pointer on the two
    directional controls would still identify which ring turned. -/
theorem oldPointerSeparates (p : paid C hr x w s) (r : signAt s 1 = (false,false)) :
    remaining C x (Seeker.Void318.tested w 0) ⟨gTwo,cellTest90 12⟩ ∧
    ¬ remaining C x (Seeker.Void318.tested w 1) ⟨gTwo,cellTest90 12⟩ := by
  unfold Seeker.Void318.tested
  rw [oldAlternative (turnPaid p 0),oldAlternative (turnPaid p 1),
    signOther s 0 1 (by decide),signTurn s p.2.2.1.2.2 1,r]
  decide

end Astra.ReceiverRepair318
