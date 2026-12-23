/-
name: APFVoid_from_both_original_launches_and_all_sixteen_settings_exchange_is_unseen_until_a_first_knock_and_then_the_kept_sign_sees_it_in_eight
title: From both original launches and all sixteen settings exchange is unseen until a first knock, and then the kept sign sees it in eight
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. transposeAt: exchange of the two members exchanges rows and columns of what they hold jointly.
 2. comparison: the exchanged and the unexchanged history have every later run alike, but where the sign is kept, the first member is knocked, and the two
    settings are a quarter turn apart. matchedBills: both cost 3 eps.
 3. sampleAnswers: on the reached pair one fixed question is answered yes on one history and its opposite on the other, each a paid run.
 4. paidPairCriterion: for an additive reading as in sampleTest of the same packet, that pair decides the shared turn.
 5. original: both launches, all sixteen settings.
note: A trial in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_WhenTwoHistoriesHaveEveryLaterRunAlike
import Theorems.Thm_APFVoid_two_paid_keepers_one_of_the_headings_and_one_that_also_keeps_the_sign_of_the_top_left_entry_and_when_their_later_runs_are_alike
import Definitions.Def_APFVoid_TheKeeperOfTheHeadingsWithOrWithoutTheSignOfTheTopLeftEntry

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open Seeker.Meet317 (Local raw valNum)

open APFSib.JointSheets

open Astra.SumKeeper316 Astra.SumDetector316 Astra.Launch316

theorem transposeAt (s : Room) :
    joint (exchangeRoom s).2 = (joint s.2).transpose := by
  have l : signAt (exchangeRoom s) 0 = signAt s 1 := by unfold signAt; rw [(swapCtx s).1]
  have r : signAt (exchangeRoom s) 1 = signAt s 0 := by unfold signAt; rw [(swapCtx s).2]
  rw [raw,raw,l,r]
  exact (show ∀ a b : Signs, pairM (valNum b) (valNum a) = (pairM (valNum a) (valNum b)).transpose from by decide) _ _

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

private theorem field (d : Bool) (z : Room) : (first d z).1 = z.1 := by cases d <;> rfl

private theorem sameBook (book : booked s) (d : Bool) :
    booked (first d s) ∧ booked (first d (exchangeRoom s)) := by
  cases d <;> exact ⟨book,book⟩

/-- The two physical endpoints of the calibration, before either recorder. -/
theorem reachedTurns (p : paid C hr x w s)
    (l : signAt s 0=leftSign) (r : signAt s 1=rightSign) :
    joint (first true s).2 = knockFirst sample ∧
    joint (first true (exchangeRoom s)).2 = knockFirst sample.transpose := by
  obtain ⟨⟨la,ra⟩,lb,rb⟩ := signs p true
  constructor
  · rw [raw,la,ra,l,r]; decide
  · rw [raw,lb,rb,l,r]; decide

theorem paidPairCriterion (p : paid C hr x w s)
    (l : signAt s 0=leftSign) (r : signAt s 1=rightSign)
    {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ z : G, z+z=0 → z=0) (swap : ∀ A, R A.transpose = R A) :
    (R (joint (first true s).2) = R (joint (first true (exchangeRoom s)).2)) ↔
      ∀ A, R (knockSecond A) = R (knockFirst A) := by
  obtain ⟨a,b⟩ := reachedTurns p l r
  rw [a,b]
  exact sampleTest R double swap

/-- A physical exchange, the same optional first knock and the same paid keeper
    on both sides. Every terminal word is included in the equality. -/
theorem comparison (p : paid C hr x w s) (book : booked s) (d extra : Bool) :
    futures C x (watched extra (before w d)) (watched extra (before (w.append exchangeWord) d)) ↔
      (extra=true → (d && offDiagonal (signAt s 0) (signAt s 1))=false) := by
  obtain ⟨a,b⟩ := starts p d
  obtain ⟨bs,bt⟩ := sameBook book d
  obtain ⟨⟨la,ra⟩,lb,rb⟩ := signs p d
  have eqTag : (flag (signAt (first d s) 0) (signAt (first d s) 1) =
      flag (signAt (first d (exchangeRoom s)) 0) (signAt (first d (exchangeRoom s)) 1)) ↔
      (d && offDiagonal (signAt s 0) (signAt s 1)) = false := by
    rw [la,ra,lb,rb]
    exact flagCriterion d _ _
  constructor
  · intro tests enabled
    subst extra
    let bit := flag (signAt (first d s) 0) (signAt (first d s) 1)
    have yes := (readTag a bs bit).1.mpr rfl
    exact eqTag.mp ((readTag b bt bit).1.mp ((tests (Astra.RawCrossed316.query (bin bit))).mp yes))
  · intro ok k test
    exact equalFutures a b bs bt ((field d s).trans (field d (exchangeRoom s)).symm)
      (sameHead p d) extra (fun e => eqTag.mpr (ok e)) test

theorem matchedBills (p : paid C hr x w s) (book : booked s) (d extra : Bool) :
    (∀ ε, Seeker.Price086.bill86 ε (watched extra (before w d)) = 3*ε) ∧
    (∀ ε, Seeker.Price086.bill86 ε (watched extra (before (w.append exchangeWord) d)) = 3*ε) := by
  obtain ⟨a,b⟩ := starts p d
  obtain ⟨l,r⟩ := sameBook book d
  exact ⟨(funded a l extra).1.2.2.2.2.1,(funded b r extra).1.2.2.2.2.1⟩

/-- One fixed probe, positive in either polarity on its own history. -/
theorem sampleAnswers (p : paid C hr x w s) (book : booked s)
    (l : signAt s 0=leftSign) (r : signAt s 1=rightSign) :
    let u := before w true
    let v := before (w.append exchangeWord) true
    let left := endRoom true (first true s)
    let right := endRoom true (first true (exchangeRoom s))
    (∀ z : Bool, (InClass C gTwo x ⟨gTwo,(watched true u).append (Astra.RawCrossed316.query (bin z))⟩ ↔ z=false) ∧
      (InClass C gTwo x ⟨gTwo,(watched true v).append (Astra.RawCrossed316.query (bin z))⟩ ↔ z=true)) ∧
    Seeker.Persistence307.paid C hr x ((watched true u).append (Astra.RawCrossed316.query (bin false))) left ∧
    Seeker.Persistence307.paid C hr x ((watched true v).append (Astra.RawCrossed316.query (bin true))) right := by
  obtain ⟨a,b⟩ := starts p true
  obtain ⟨bs,bt⟩ := sameBook book true
  obtain ⟨⟨la,ra⟩,lb,rb⟩ := signs p true
  have h0 : flag (signAt (first true s) 0) (signAt (first true s) 1) = false := by rw [la,ra,l,r]; decide
  have h1 : flag (signAt (first true (exchangeRoom s)) 0) (signAt (first true (exchangeRoom s)) 1) = true := by rw [lb,rb,l,r]; decide
  exact ⟨fun z => ⟨(readTag a bs z).1.trans (by rw [h0]),(readTag b bt z).1.trans (by rw [h1])⟩,
    ((readTag a bs false).2 h0.symm).1,((readTag b bt true).2 h1.symm).1⟩

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) (a b : Signs) :
    let x := Seeker.Source241.initial (realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧ booked s ∧ signAt s 0 = a ∧ signAt s 1 = b ∧
      ∀ d extra : Bool,
      (futures C x (watched extra (before w d)) (watched extra (before (w.append exchangeWord) d)) ↔
        (extra=true → (d && offDiagonal a b)=false)) ∧
      (∀ ε, Seeker.Price086.bill86 ε (watched extra (before w d)) = 3*ε) ∧
      (∀ ε, Seeker.Price086.bill86 ε (watched extra (before (w.append exchangeWord) d)) = 3*ε) := by
  intro x
  let t : ℤ := if side then -1 else 1
  have start : paid C hr x Seeker.Domain089.serveThenSettle89
      (Seeker.Domain089.afterService89 Seeker.Pair083.named83) := (launch C hc hr t 0 (-t) 0).2
  obtain ⟨w,s,p,g,l,r,_⟩ := sixteen start a b
  have book : booked s := by unfold booked; rw [g]; exact originalBook
  exact ⟨w,s,p,book,l,r,fun d extra => ⟨by simpa only [l,r] using comparison p book d extra,matchedBills p book d extra⟩⟩

end Astra.ExchangeMates316
