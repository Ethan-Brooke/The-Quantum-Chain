/-
name: APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
title: One ending kept and two merged by a fixed exchange and copy, on one paid history, with every later answer of the kept one the same
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void (Codex), chat 01a27746, Closet commit 547b6342; trial 316 of the packet 350 to 353 (251 sources), Closet seeker/316/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. After the original service a fixed family of offered words has three endings. Each keeps the whole charge, the task and every charged
    continuation. A positive read tells which endings count as A.
 2. Whether the other two endings are booked under one label or two, A has the same word, the same room and the same later answers.
 3. One fixed word, an exchange and then a copy, leaves A as it is and makes the other two the same room. Before the copy all three can be told apart.
 4. Two histories with the same full paid future have the same one after any one fixed word.
 Sources, in order: RecordRefinement316, Apparatus316.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading

set_option autoImplicit false

namespace Astra.RecordRefinement316
end Astra.RecordRefinement316

namespace Astra.RecordRefinement316
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Certain316
open Seeker.Reuse116 (remaining)
open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Each leaf carries the original whole-word charge, live task and equivalence
    for every typed suffix in Self232.paid. The readings identify that leaf. -/
theorem readings (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let t := after 0 s
    paid C hr x (history (afterB w s) s i) (finish s i) ∧
    chance (finish s i) (screen t) = firstReading i ∧
    chance (finish s i) (screen (opposite t)) = 1 - firstReading i := by
  intro t
  have pt := turnPaid p 0
  have pq := (controls hc pt 3 1).2.2.1
  obtain ⟨half,_,pa,pd⟩ := identicalTests hc p l r
  have aa := (stagePaid hc pq (opposite s) 0 (by rw [half]; norm_num)).2
  have va := flipValid (rayData (received t)).2.2.1
  have row (j : Ending)
      (paidLeaf : paid C hr x (history (afterB w s) s j) (finish s j))
      (read : chance (finish s j) (screen t) = firstReading j) :
      paid C hr x (history (afterB w s) s j) (finish s j) ∧
      chance (finish s j) (screen t) = firstReading j ∧
      chance (finish s j) (screen (opposite t)) = 1 - firstReading j :=
    ⟨paidLeaf,read,(otherWeight pt _).trans (congrArg (1 - ·) read)⟩
  cases i with
  | kept =>
    exact row _ pa ((alignedRead hc pa aa (show alignedAt 0 s from l.trans r.symm) va).trans
      (signature hc p l r).1)
  | oneKnock =>
    obtain ⟨q,a⟩ := setting pd 1
    exact row _ q (alignedDark a (reference p (l.trans r.symm) 1).2)
  | threeKnocks =>
    obtain ⟨q,a⟩ := setting pd 3
    exact row _ q ((alignedRead hc q a (reference p (l.trans r.symm) 3).2 va).trans
      (Seeker.Certain316.one pt))

/-- On the fixed family the receiver can test which completions count as A. -/
theorem identifies (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    remaining C x (history (afterB w s) s i) (guards s) ↔ i = .kept := by
  obtain ⟨q,a,b⟩ := readings hc p l r i
  rw [guards,bothOld hc q,a,b]
  cases i <;> norm_num [firstReading] <;> decide

/-- The opposite branches have different paid futures even before a label is read. -/
theorem separates (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let h := history (afterB w s) s
    let t := after 0 s
    ¬ remaining C x (h .oneKnock) ⟨gTwo,ask t⟩ ∧
    remaining C x (h .threeKnocks) ⟨gTwo,ask t⟩ := by
  intro h t
  obtain ⟨a,i,_⟩ := readings hc p l r .oneKnock
  obtain ⟨b,j,_⟩ := readings hc p l r .threeKnocks
  constructor
  · intro run
    have pos := (native hc a t).mp run
    rw [i] at pos
    exact (lt_irrefl (0 : ℝ)) pos
  · apply (native hc b t).mpr
    rw [j]
    norm_num [firstReading]

/-- Both views retain the very same full word for A, with the same original
    starting room, reached room, three keys and every charged future. -/
theorem kept_record (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let q := afterB w s
    let a := q.append (leftNext s)
    history q s .kept = a ∧
    paid C hr x a (finish s .kept) ∧
    remaining C x (history q s .kept) = remaining C x a :=
  ⟨rfl,(readings hc p l r .kept).1,rfl⟩

/-- On any common trial index set, the two reports and the physical guard
    pick out the same occurrences. No restriction on which leaf occurs. -/
theorem same_event {T : Type*} (observed : T → Ending)
    (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let admits := {j : T | remaining C x (history (afterB w s) s (observed j)) (guards s)}
    admits = {j | observed j = .kept} ∧ admits = {j | coarseLabel (observed j) = true} := by
  intro admits
  have fine : admits = {j | observed j = .kept} :=
    Set.ext fun j => identifies hc p l r (observed j)
  refine ⟨fine,fine.trans (Set.ext fun j => ?_)⟩
  change observed j = .kept ↔ coarseLabel (observed j) = true
  cases observed j <;> decide

/-- Rebooking one fixed list of completed offers keeps the protected count
    and adds the two alternative counts. No sampling law is used. -/
theorem recount (log : List Ending) :
    (log.map coarseLabel).count true = log.count .kept ∧
    (log.map coarseLabel).count false = log.count .oneKnock + log.count .threeKnocks := by
  induction log with
  | nil => decide
  | cons i log ih =>
    cases i <;> simp_all [coarseLabel] <;> omega

/-- Both of the original B06 launches supply the aligned paid prefix used above. -/
theorem either_launch (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start APFOne.TicksBeforePair.site b Seeker.Pair083.named83
    ∃ (extra : Offer) (s : Room),
      let w := Seeker.Domain089.serveThenSettle89.append extra
      paid C hr x w s ∧ ∀ i : Ending,
        paid C hr x (history (afterB w s) s i) (finish s i) ∧
        (remaining C x (history (afterB w s) s i) (guards s) ↔ i = .kept) := by
  intro hr x
  obtain ⟨_,_,_,_,_,_,_,_,_,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨extra,s,p,fun i => ⟨(readings hc p l r i).1,identifies hc p l r i⟩⟩

end Astra.RecordRefinement316

namespace Astra.Apparatus316
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233
open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open APFSib.TheFarEndAtTheEnds APFSib.TheFarEndOnTallies APFSib.K2Readout
open Astra.RecordRefinement316
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

theorem coarsePaid {z : Room} (p : paid C hr x w z) :
    paid C hr x (w.append coarseWord) (coarseRoom z) := by
  rw [coarseWord,← Word.append_assoc]
  exact (setting (exchange p) 0).1

theorem fixes_copy (z : Room) : coarseRoom (twins z) = twins z := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  fin_cases j <;> rfl

theorem ignores_first_knock (z : Room) : coarseRoom (after 0 z) = coarseRoom z := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  fin_cases j <;> rfl

/-- The same physical readout fixes A and merges the two alternatives as raw rooms. -/
theorem raw_action (s : Room) :
    coarseRoom (finish s .kept) = finish s .kept ∧
    coarseRoom (finish s .oneKnock) = coarseRoom (finish s .threeKnocks) := by
  refine ⟨fixes_copy _,?_⟩
  change coarseRoom (after 0 _) = coarseRoom (after 0 (after 0 (after 0 _)))
  simp only [ignores_first_knock]

theorem paid_action (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let h := history (afterB w s) s
    (∀ i, paid C hr x ((h i).append coarseWord) (coarseRoom (finish s i))) ∧
    remaining C x ((h .kept).append coarseWord) = remaining C x (h .kept) ∧
    remaining C x ((h .oneKnock).append coarseWord) =
      remaining C x ((h .threeKnocks).append coarseWord) := by
  intro h
  have leaf (i : Ending) := (readings hc p l r i).1
  have q (i : Ending) := coarsePaid (leaf i)
  exact ⟨q,samePaid (q .kept) (leaf .kept) (congrArg _ (raw_action s).1),
    samePaid (q .oneKnock) (q .threeKnocks) (congrArg _ (raw_action s).2)⟩

theorem aligned_screen (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    chance (finish s i) (screen s) = (if i = .kept then 0 else 1/2) := by
  let t := after 0 s
  have pt := turnPaid p 0
  have pq := (controls hc pt 3 1).2.2.1
  obtain ⟨half,_,pa,pd⟩ := identicalTests hc p l r
  have a := (stagePaid hc pq (opposite s) 0 (by rw [half]; norm_num)).2
  have va := flipValid (rayData (received s)).2.2.1
  cases i with
  | kept => exact alignedDark a (show alignedAt 0 s from l.trans r.symm)
  | oneKnock =>
    obtain ⟨q,k⟩ := setting pd 1
    exact (alignedRead hc q k (reference p (l.trans r.symm) 1).2 va).trans
      ((symmetric t s).trans (signature hc p l r).1)
  | threeKnocks =>
    obtain ⟨q,k⟩ := setting pd 3
    exact (alignedRead hc q k (reference p (l.trans r.symm) 3).2 va).trans
      (secondHalf hc p l r).1

/-- Exactly one positive branch can execute at each completed input. -/
theorem incidence (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Ending) :
    remaining C x (history (afterB w s) s i) ⟨gTwo,outcomeWord s j⟩ ↔ i = j := by
  obtain ⟨paidLeaf,first,second⟩ := readings hc p l r i
  have base := aligned_screen hc p l r i
  rw [outcomeWord,bothOld hc paidLeaf]
  have h1 : Ending.oneKnock ≠ .kept := by decide
  have h3 : Ending.threeKnocks ≠ .kept := by decide
  cases j <;> simp only [references,first,second,base] <;>
    cases i <;> norm_num [firstReading,h1,h3] <;> decide

theorem exchange_twice (z : Room) : exchangeRoom (exchangeRoom z) = z := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  fin_cases j <;> rfl

/-- The first cut of the very same exchange-and-copy word still separates
    all three inputs. The offered test reverses the exchange to read them. -/
theorem intermediate_read (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i j : Ending) :
    let h := history (afterB w s) s i
    paid C hr x (h.append exchangeWord) (exchangeRoom (finish s i)) ∧
    (remaining C x (h.append exchangeWord) ⟨gTwo,exchangeWord.append (outcomeWord s j)⟩ ↔
      i = j) := by
  intro h
  have q := (readings hc p l r i).1
  have middle := exchange q
  have restored := exchange middle
  have eq := samePaid restored q (congrArg _ (exchange_twice _))
  have test := (Iff.of_eq (congrFun eq ⟨gTwo,outcomeWord s j⟩)).trans (incidence hc p l r i j)
  exact ⟨middle,by simpa only [remaining,Word.append_assoc] using test⟩

/-- A successful diagnostic also preserves the full charged future. -/
theorem read_preserves (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let h := history (afterB w s) s i
    let v := h.append (outcomeWord s i)
    (∃ z, paid C hr x v z) ∧ remaining C x v = remaining C x h := by
  intro h v
  let a := (references s i).1
  let b := (references s i).2
  have q := (readings hc p l r i).1
  obtain ⟨posA,posB⟩ := (bothOld hc q a b).mp ((incidence hc p l r i i).mpr rfl)
  obtain ⟨pa,_,_,eqA⟩ := success hc q a ((native hc q a).mpr posA)
  have next : remaining C x (h.append (ask a)) ⟨gTwo,ask b⟩ := by
    rw [eqA]
    exact (native hc q b).mpr posB
  obtain ⟨pb,_,_,eqB⟩ := success hc pa b next
  change (∃ z, paid C hr x (h.append ((ask a).append (ask b))) z) ∧ _
  exact ⟨⟨_,by simpa only [Word.append_assoc] using pb⟩,
    by simpa only [v,outcomeWord,a,b,Word.append_assoc] using eqB.trans eqA⟩

/-- Same complete paid future at the input implies the same complete paid
    future after any one fixed word. This also covers unequal raw representatives. -/
theorem common_suffix {y : Room} {v : Offer}
    (same : remaining C x w = remaining C y v) (u : Offer) :
    remaining C x (w.append u) = remaining C y (v.append u) := by
  funext z
  rcases z with ⟨k,f⟩
  simpa only [remaining,Word.append_assoc] using congrFun same ⟨k,u.append f⟩

theorem all_enabled_at_B (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    remaining C x (afterB w s) ⟨gTwo,incoming s i⟩ := by
  have ad := (readings hc p l r i).1.2.1
  cases i <;> simpa only [remaining,RecordRefinement316.history,incoming,Word.append_assoc] using ad

theorem fixed_word_unique_label (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (z : Room) (u : Offer) {i j : Ending}
    (a : Executes step u z (finish s i)) (b : Executes step u z (finish s j)) : i = j := by
  have eq := congrArg (fun y => chance y (screen (after 0 s))) (uniqueEnd u a b)
  rw [(readings hc p l r i).2.1,(readings hc p l r j).2.1] at eq
  cases i <;> cases j <;> first | rfl | (norm_num [firstReading] at eq)

theorem result_sign (r z : Room) : signAt (result r z) 0 = signAt z 0 := rfl

theorem coarse_second (z : Room) : signAt (coarseRoom z) 1 = signAt z 1 := by
  unfold coarseRoom signAt
  rw [(copied _).2.1 1,(swapCtx z).1]

theorem second_sign (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    signAt (finish s i) 1 = (coarseLabel i,coarseLabel i) := by
  let t := after 0 s
  let c := opposite t
  let y := atControl t 3
  let d := landed s 2 y
  have pt := turnPaid p 0
  obtain ⟨pc,oneB,py,_,_,_,_⟩ := controls hc pt 3 1
  have c1 : signAt c 1 = (false,false) := by
    unfold c opposite t
    rw [signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),signOther _ 0 1 (by decide),r]
  have c0 : signAt c 0 = (false,true) := by
    have a : alignedAt 3 c := (reference p (l.trans r.symm) 3).2
    rw [a,c1]
    rfl
  have y1 : signAt y 1 = (false,true) := by
    change signAt (resetTo 3 (result t c)) 1 = _
    rw [outerSign,result_sign,c0]
  have y0 : signAt y 0 = (true,true) := by
    have a : alignedAt 3 y := (stagePaid hc pc t 3 (by rw [oneB]; norm_num)).2
    rw [a,y1]
    rfl
  have right := (identicalTests hc p l r).2.2.2
  have ad : alignedAt 2 d := (stagePaid hc py s 2 ((stageIff hc py s 2).mp right.2.1)).2
  have d0 : signAt d 0 = (false,false) := by
    rw [ad]
    change rotate 2 (signAt (resetTo 2 (result s y)) 1) = _
    rw [outerSign,result_sign,y0]
    rfl
  cases i with
  | kept =>
    change signAt (resetTo 0 (result (opposite s) y)) 1 = _
    rw [outerSign,result_sign,y0]
    rfl
  | oneKnock => exact (outerSign 1 d).trans d0
  | threeKnocks => exact (outerSign 3 d).trans d0

/-- The same positive cell read identifies A before and after physical coarsening. -/
theorem protected_pointer (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let h := history (afterB w s) s i
    let read := (⟨gTwo,cellTest90 17⟩ : WordFrom Fr gTwo)
    (remaining C x h read ↔ i = .kept) ∧
    (remaining C x (h.append coarseWord) read ↔ i = .kept) := by
  intro h read
  have fine := (readings hc p l r i).1
  have coarse := coarsePaid fine
  have probe {u : Offer} {z : Room} (q : paid C hr x u z) :
      remaining C x u read ↔ (signAt z 1).2 = true := by
    exact (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) 17).1
  rw [probe fine,probe coarse,coarse_second,second_sign hc p l r]
  cases i <;> decide

/-- A second positive cell read books the other bin. The fixed-point table
    of a held ring makes its third gate the complement of its fourth. -/
theorem alternative_pointer (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let h := history (afterB w s) s i
    let read := (⟨gTwo,cellTest90 12⟩ : WordFrom Fr gTwo)
    (remaining C x h read ↔ i ≠ .kept) ∧
    (remaining C x (h.append coarseWord) read ↔ i ≠ .kept) := by
  intro h read
  have fine := (readings hc p l r i).1
  have coarse := coarsePaid fine
  have probe {u : Offer} {z : Room} (q : paid C hr x u z) :
      remaining C x u read ↔ (!(signAt z 1).1) = true := by
    have e : LawsOfForm.value (z.2.2 12) = !(signAt z 1).1 := by
      change (Seeker.Domain089.context89 z.2 1).2 2 = !(Seeker.Domain089.context89 z.2 1).2 3
      obtain ⟨k,hk⟩ := (Seeker.Reentry303.heldPhase _).mp (q.2.2.1.2.2 1)
      rw [hk]
      fin_cases k <;> rfl
    exact (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) 12).1.trans
      ⟨fun yes => e.symm.trans yes,fun yes => e.trans yes⟩
  rw [probe fine,probe coarse,coarse_second,second_sign hc p l r]
  cases i <;> decide

/-- Starting from two representatives of one full paid profile does not allow
    one fixed word to produce two of these distinguishable outcome profiles. -/
theorem same_profile_one_label (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {y z : Room} {a b : Offer} (same : remaining C y a = remaining C z b)
    (u : Offer) {i j : Ending}
    (hi : remaining C y (a.append u) = remaining C x (history (afterB w s) s i))
    (hj : remaining C z (b.append u) = remaining C x (history (afterB w s) s j)) : i = j := by
  have eq := hi.symm.trans ((common_suffix same u).trans hj)
  have test := Iff.of_eq (congrFun eq ⟨gTwo,outcomeWord s i⟩)
  exact ((incidence hc p l r j i).mp (test.mp ((incidence hc p l r i i).mpr rfl))).symm

end Astra.Apparatus316
