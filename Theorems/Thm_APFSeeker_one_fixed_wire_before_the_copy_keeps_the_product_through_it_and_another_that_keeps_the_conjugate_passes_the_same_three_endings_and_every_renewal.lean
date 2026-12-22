/-
name: APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
title: One fixed wire before the copy keeps the product through it, and another that keeps the conjugate passes the same three endings and every renewal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker, with Void's Renewal319; trial 319 of the packet 350 to 353 (251 sources), Closet seeker/319/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 1. A fixed wire writes the product of the two held signs where the copy keeps it. On the three endings of Seeker 316 it gives back both old
    answers and every other paid continuation, at three keys.
 2. A second wire writes the conjugate product. On the same three endings nothing tells the two apart. On a fourth preparation, a knock on each
    ring, an old cell does.
 3. The registered service can be run again any number of times after either wire (Void's Renewal319). The three endings keep their answers, and
    the fourth still tells the two wires apart.
 4. On all sums, one bit seen on a knock of both rings is enough for the product classes, given one loss and answers that stay equal under knocks.
 Sources, in order: Serial319, Duty319, Other319, Renewal319.
note: Said of the original two-ring occupant and its alignment (actualJointTwo, alignTwo), or of the finite inputs named. Rows 4020 and 4021 have what that occupant does not meet; so these stand as calculations on it. That the counted joint must do such a test is not claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Theorems.Thm_APFSeeker_three_paid_endings_share_one_raw_joint_after_the_copy_and_still_have_different_paid_futures
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys

set_option autoImplicit false

namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Void318
end Seeker.Void318

namespace Seeker.Serial319
open Seeker.Void318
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

theorem runSaved (p : paid C hr x w s) : paid C hr x (route w) (saved s) :=
  coarsePaid (fixedPaid p).1

theorem bothSigns (s : Room) (j : Fin 2) : signAt (saved s) j = code s := by
  have h := (layout (stored none s) (code s) (forms none s).2).2
  unfold saved coarseRoom signAt
  rw [(copied _).2.1 j,(swapCtx _).1,h]
  generalize code s = u
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem exactSigned (s : Room) : readBack (saved s) = productReading (joint s.2) := by
  rw [readBack,bothSigns]
  exact correct s

theorem keepSigns (p : paid C hr x w s) (q : paid C hr y v t)
    (e : remaining C x w = remaining C y v) : signAt s 1 = signAt t 1 := by
  have h (j : Fin 18) : (value (s.2.2 j) = true ↔ value (t.2.2 j) = true) :=
    (atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j).1.symm.trans
      ((Iff.of_eq (congrFun e ⟨gTwo,cellTest90 j⟩)).trans
      (atCut q.1 q.2.1 (by rw [q.2.2.2.1]) j).1)
  exact Prod.ext (Bool.eq_iff_iff.mpr (h 13)) (Bool.eq_iff_iff.mpr (h 17))

theorem necessary (p : paid C hr x w s) (q : paid C hr y v t)
    (e : remaining C x (route w) = remaining C y (route v)) : reading s = reading t := by
  have h := keepSigns (runSaved p) (runSaved q) e
  rw [bothSigns,bothSigns] at h
  exact (codes s t).mp h

/-- The exact equivalence of *all* paid continuations on a common grid and book. -/
theorem exactProfile (p : paid C hr x w s) (q : paid C hr y v t) (grid : s.1 = t.1) :
    remaining C x (route w) = remaining C y (route v) ↔ reading s = reading t := by
  refine ⟨necessary p q,fun e => ?_⟩
  exact common_suffix (samePaid (fixedPaid p).1 (fixedPaid q).1
    (ReturnTest.agree_gives_same_profile C _ _ (storeAgrees s t grid e))) coarseWord

theorem sharedTurn (p : paid C hr x w s) :
    (∀ i, paid C hr x (route (w.append (nativeWord i))) (saved (after i s))) ∧
    remaining C x (route (w.append (nativeWord 0))) =
      remaining C x (route (w.append (nativeWord 1))) ∧
    remaining C x (route w) ≠ remaining C x (route (w.append (nativeWord 0))) := by
  have h := equalTurns s p.2.2.1.2.2
  exact ⟨fun i => runSaved (turnPaid p i),
    (exactProfile (turnPaid p 0) (turnPaid p 1) rfl).mpr h.1,
    fun e => h.2.1 (necessary p (turnPaid p 0) e)⟩

theorem tooLate (p : paid C hr x w s) :
    coarseRoom (after 0 s) = coarseRoom s ∧
    (∀ u : Offer, remaining C x ((tested w 0).append u) =
      remaining C x ((w.append coarseWord).append u)) ∧
    ¬ ∃ f : Room → GaussianInt,
       f (coarseRoom s) = reading s ∧ f (coarseRoom (after 0 s)) = reading (after 0 s) := by
  have e : coarseRoom (after 0 s) = coarseRoom s := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext j
    fin_cases j <;> rfl
  refine ⟨e,fun u => common_suffix (samePaid (coarsePaid (turnPaid p 0)) (coarsePaid p)
    (congrArg (InClass C gTwo) e)) u,?_⟩
  rintro ⟨f,a,b⟩
  exact (equalTurns s p.2.2.1.2.2).2.1 (a.symm.trans ((congrArg f e.symm).trans b))

/-- Reading the twins as a relative phase alone loses every distinction. -/
theorem phaseBlind (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room)
    (A : Mx 2) (h : valid A) : chance (saved s) A = chance (saved t) A := by
  have align (z : Room) : alignedAt 0 (saved z) := by
    unfold alignedAt
    rw [bothSigns,bothSigns]
    rfl
  exact alignedRead hc (runSaved p) (align s) (align t) h

theorem readBits (z : Room) (f : Signs → Bool) :
    bitAt z (chooseBits f) = f (signAt z 1) := by
  have li (b : Bool) : bitAt z (Keep233.literal b) = b := by cases b <;> rfl
  change _ = f (bitAt z (.var 15),bitAt z (.var 19))
  simp only [chooseBits,mux,li]
  cases bitAt z (.var 15) <;> cases bitAt z (.var 19) <;> rfl

theorem displayed (s : Room) (j : Fin (gTwo.2.dims.2 + 1)) :
    value ((finalRoom s).2.2 j) = display (code s) j := by
  change bitAt (saved s) (chooseBits (fun u => display u j)) = _
  rw [readBits,bothSigns]

theorem positions (s : Room) :
    context89 (finalRoom s).2 0 = stencil (ports (code s)).1 ∧
    context89 (finalRoom s).2 1 = stencil (ports (code s)).2 := by
  let z := finalRoom s
  let u := ports (code s)
  have a (i : Fin 9) :
      value ((firstOf z.2).2 i) = Fin.cases (stencil u.1).1 (stencil u.1).2 i := by
    change value ((finalRoom s).2.2 ⟨i.val,_⟩) = _
    rw [displayed]
    fin_cases i <;> rfl
  have b (i : Fin 9) :
      value ((secondOf z.2).2 i) = Fin.cases (stencil u.2).1 (stencil u.2).2 i := by
    change value ((finalRoom s).2.2 ⟨i.val+9,_⟩) = _
    rw [displayed]
    fin_cases i <;> rfl
  refine ⟨Prod.ext (a 0) (funext fun j => ?_), Prod.ext (b 0) (funext fun j => ?_)⟩
  · exact a j.succ
  · exact b j.succ

theorem pattern (s : Room) :
    patternOf (finalRoom s) = ports (code s) := by
  unfold patternOf signAt
  rw [(positions s).1,(positions s).2]
  generalize code s = u
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem runComplete (p : paid C hr x w s) :
    paid C hr x (complete w) (finalRoom s) ∧ reading (finalRoom s) = reading s := by
  have h := runSaved p
  have own : drawn (finalRoom s) := fun _ => rfl
  have liveR (u : Signs) : held (stencil u) := by
    rcases u with ⟨a,b⟩
    rw [APFOccupant.HeldRing.held_iff]
    cases a <;> cases b <;> simp [stencil]
  have ok : live C hr (finalRoom s) := by
    refine ⟨taskWith C hr (saved s) _ h.2.2.1.1 own,own,?_⟩
    intro j
    fin_cases j
    · exact (positions s).1.symm ▸ liveR _
    · exact (positions s).2.symm ▸ liveR _
  have cost : charge openStep ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators openWire)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  refine ⟨appendPaid h _ ⟨_,⟨trivial,rfl⟩,rfl⟩ ok cost,?_⟩
  rw [← correct s,reading,raw]
  change productReading (rawOf (patternOf (finalRoom s)).1 (patternOf (finalRoom s)).2) = _
  rw [pattern]
  generalize code s = u
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem detectorIff (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) :
    (remaining C x (complete w) ⟨gTwo,detector (patternOf (finalRoom t))⟩ ↔
      reading t ≠ reading s) ∧
    (0 < chance (finalRoom s) (screen (finalRoom t)) ↔ reading t ≠ reading s) := by
  have h : 0 < chance (finalRoom s) (screen (finalRoom t)) ↔ reading t ≠ reading s := by
    rw [lit,pattern,pattern,ne_eq,← codes t s]
    generalize code t = a
    generalize code s = b
    rcases a with ⟨c,d⟩
    rcases b with ⟨e,f⟩
    cases c <;> cases d <;> cases e <;> cases f <;> decide
  exact ⟨(native hc (runComplete p).1 _).trans h,h⟩

theorem completeProfile (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr y v t)
    (grid : s.1 = t.1) :
    remaining C x (complete w) = remaining C y (complete v) ↔ reading s = reading t := by
  constructor
  · intro e
    by_contra h
    have r := (detectorIff hc q s).1.mpr h
    rw [← e] at r
    exact (detectorIff hc p s).1.mp r rfl
  · exact fun e => common_suffix ((exactProfile p q grid).mpr e) openStep

theorem original (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    patternOf (finish s i) = ports (label i) ∧ code (finish s i) = label i := by
  have b (j : Ending) : signAt (finish s j) 1 = (coarseLabel j,coarseLabel j) := by
    have e := signTable hc p l r j 1
    unfold out coarseRoom signAt at e
    rw [(copied _).2.1 1,(swapCtx _).1] at e
    exact e
  have d := (identicalTests hc p l r).2.2.2
  have h : patternOf (finish s i) = ports (label i) := by
    unfold patternOf
    rw [b]
    cases i with
    | kept =>
      have k : signAt (finish s .kept) 0 = (true,true) := by
        rw [← (raw_action s).1]
        exact signTable hc p l r .kept 0
      rw [k]
      rfl
    | oneKnock =>
      have k : alignedAt 1 (finish s .oneKnock) := (setting d 1).2
      unfold alignedAt at k
      rw [k,b]
      rfl
    | threeKnocks =>
      have k : alignedAt 3 (finish s .threeKnocks) := (setting d 3).2
      unfold alignedAt at k
      rw [k,b]
      rfl
  refine ⟨h,Keep233.injective ?_⟩
  rw [correct,reading,raw,show signAt (finish s i) 0 = _ from congrArg Prod.fst h,
    show signAt (finish s i) 1 = _ from congrArg Prod.snd h]
  cases i <;> decide

theorem onSection (p : paid C hr x w s) (h : patternOf s = ports (code s)) :
    context89 (finalRoom s).2 = context89 s.2 ∧
    ReturnTest.agrees (finalRoom s) s ∧
    remaining C x (complete w) = remaining C x w ∧
    ∀ E : Mx 2, chance (finalRoom s) E = chance s E := by
  have eq (j : Fin 2) : context89 s.2 j = stencil (signAt s j) := by
    obtain ⟨i,hi⟩ := (Seeker.Reentry303.heldPhase _).mp (p.2.2.1.2.2 j)
    unfold signAt
    rw [hi]
    fin_cases i <;> rfl
  have ctx : context89 (finalRoom s).2 = context89 s.2 := by
    funext j
    rw [eq]
    fin_cases j
    · exact (positions s).1.trans (congrArg stencil (congrArg Prod.fst h.symm))
    · exact (positions s).2.trans (congrArg stencil (congrArg Prod.snd h.symm))
  have same : ReturnTest.agrees (finalRoom s) s := by
    refine ⟨rfl,fun i => ((runComplete p).1.2.2.1.2.1 i).trans (p.2.2.1.2.1 i).symm,?_⟩
    have part (j : Fin 2) (i : Fin 9) :=
      congrArg (fun z : APFPaper5.K1.SideAndRing.St => (Fin.cases z.1 z.2 i : Bool)) (congrFun ctx j)
    intro k
    fin_cases k
    · exact part 0 0
    · exact part 0 1
    · exact part 0 2
    · exact part 0 3
    · exact part 0 4
    · exact part 0 5
    · exact part 0 6
    · exact part 0 7
    · exact part 0 8
    · exact part 1 0
    · exact part 1 1
    · exact part 1 2
    · exact part 1 3
    · exact part 1 4
    · exact part 1 5
    · exact part 1 6
    · exact part 1 7
    · exact part 1 8
  refine ⟨ctx,same,samePaid (runComplete p).1 p (ReturnTest.agree_gives_same_profile C _ _ same),?_⟩
  intro E
  unfold chance
  rw [ringNumber (s := finalRoom s) (t := s) ctx]

/-- The calibration extends additively to the integer joint. Physical storage
    below is proved on individual inputs, with no unbounded accumulator. -/
theorem calibrationLaw (X Y : JointM) :
    productReading (X + Y) = productReading X + productReading Y ∧
    productReading (knockFirst X) = productReading (knockSecond X) ∧
    productReading (knockFirst (knockSecond X)) = -productReading X := by
  constructor
  · ext <;> simp [productReading] <;> ring
  constructor <;> ext <;> simp [productReading,knockFirst,knockSecond] <;> ring

/-- The existing detector is actually admitted for distinguishable products.
    A dark comparison gives no completed negative record. -/
theorem positive (hc : 1 ≤ C) (p : paid C hr x w s) (t : Room) :
    let u := patternOf (finalRoom t)
    (reading t ≠ reading s →
      Persistence307.paid C hr x ((complete w).append (detector u)) (detected u (finalRoom s))) ∧
    (reading t = reading s → ¬ ∃ z, Executes step (detector u) (finalRoom s) z) := by
  intro u
  have a := (paidTest hc (runComplete p).1 u).2.2.2
  have b := (detectorIff hc p t).1
  exact ⟨fun h => (a.1 (b.mpr h)).1,fun h => a.2 (fun e => b.mp e h)⟩

/-- One fixed circuit restores both paid pointer questions and every other
    continuation of each of the three fine endings. -/
theorem recovered (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let leaf := finish s i
    let f := fine w s i
    paid C hr x f leaf ∧
    paid C hr x (complete f) (finalRoom leaf) ∧
    ReturnTest.agrees (finalRoom leaf) leaf ∧
    remaining C x (complete f) = remaining C x f ∧
    (∀ E : Mx 2, chance (finalRoom leaf) E = chance leaf E) ∧
    (remaining C x (complete f) ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (remaining C x (complete f) ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) ∧
    chance (finalRoom leaf) (screen (after 0 s)) = firstReading i := by
  intro leaf f
  have a := readings hc p l r i
  obtain ⟨h,c⟩ := original hc p l r i
  have e := onSection a.1 (h.trans (congrArg ports c.symm))
  have same : remaining C x (complete f) = remaining C x f := e.2.2.1
  refine ⟨a.1,(runComplete a.1).1,e.2.1,same,e.2.2.2,?_⟩
  rw [same]
  exact ⟨(protected_pointer hc p l r i).1,(alternative_pointer hc p l r i).1,
    (e.2.2.2 _).trans a.2.1⟩

/-- A single extra, physically available, positive question. At the kept
    ending, turn each member once. Cell 12 then passes on the original copy
    and on the repaired copy. The conjugate has stayed constant. -/
theorem contrast (p : paid C hr x w s) (a : patternOf s = ((true,true),(true,true))) :
    let q := doubleWord w
    let u := doubleRoom s
    paid C hr x q u ∧
    paid C hr x (q.append coarseWord) (coarseRoom u) ∧
    paid C hr x (complete q) (finalRoom u) ∧
    conjReading (joint u.2) = conjReading (joint s.2) ∧
    reading u = -reading s ∧ reading u ≠ reading s ∧
    ¬ remaining C x (w.append coarseWord) ⟨gTwo,cellTest90 12⟩ ∧
    remaining C x (q.append coarseWord) ⟨gTwo,cellTest90 12⟩ ∧
    ¬ remaining C x (complete w) ⟨gTwo,cellTest90 12⟩ ∧
    remaining C x (complete q) ⟨gTwo,cellTest90 12⟩ := by
  intro q u
  have e : paid C hr x q u := turnPaid (turnPaid p 0) 1
  have h0 : signAt s 0 = (true,true) := congrArg Prod.fst a
  have h1 : signAt s 1 = (true,true) := congrArg Prod.snd a
  have t0 : signAt u 0 = (false,true) := by
    unfold u doubleRoom
    rw [signOther _ 1 0 (by decide),signTurn s p.2.2.1.2.2 0,h0]
    rfl
  have t1 : signAt u 1 = (false,true) := by
    unfold u doubleRoom
    rw [signTurn _ (turnPaid p 0).2.2.1.2.2 1,signOther _ 0 1 (by decide),h1]
    rfl
  have c : code s = (false,false) := by
    apply Keep233.injective
    rw [correct,reading,raw,h0,h1]
    decide
  have d : code u = (true,true) := by
    apply Keep233.injective
    rw [correct,reading,raw,t0,t1]
    decide
  have cell12 {z : Room} {v : Offer} (f : paid C hr x v z) :
      remaining C x v ⟨gTwo,cellTest90 12⟩ ↔ (!(signAt z 1).1) = true := by
    have b : value (z.2.2 12) = !(signAt z 1).1 := by
      change (context89 z.2 1).2 2 = !(context89 z.2 1).2 3
      obtain ⟨k,hk⟩ := (Seeker.Reentry303.heldPhase _).mp (f.2.2.1.2.2 1)
      rw [hk]
      fin_cases k <;> rfl
    exact (atCut f.1 f.2.1 (by rw [f.2.2.2.1]) 12).1.trans ⟨fun h => b.symm.trans h,fun h => b.trans h⟩
  have old (z : Room) : signAt (coarseRoom z) 1 = signAt z 1 := by
    unfold coarseRoom signAt
    rw [(copied _).2.1 1,(swapCtx _).1]
  have new (z : Room) : signAt (finalRoom z) 1 = (ports (code z)).2 :=
    congrArg Prod.snd (pattern z)
  refine ⟨e,coarsePaid e,(runComplete e).1,?_⟩
  rw [reading,reading,raw,raw,h0,h1,t0,t1,cell12 (coarsePaid p),cell12 (coarsePaid e),
      cell12 (runComplete p).1,cell12 (runComplete e).1,old,old,new,new,h1,t1,c,d]
  decide

theorem pointerBill (p : paid C hr x w s) (j : Fin 18) :
    charge (w.append (cellTest90 j)) = keys ∧
    ∀ ε, bill86 ε (w.append (cellTest90 j)) = 3 * ε := by
  have h := (atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j).2
  refine ⟨h.trans p.2.2.2.1,?_⟩
  intro ε
  exact (congrArg (fun k => ε * calibration gTwo k) h).trans (p.2.2.2.2.1 ε)

theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).val.2 (flatWrite named83) (flatFinish named83) ∧
    satisfies C hr (flatFinish named83) ∧
    paid C hr x serveThenSettle89 (afterService89 named83) ∧
    (∀ i, paid C hr x (complete (serveThenSettle89.append (nativeWord i)))
      (finalRoom (after i (afterService89 named83)))) ∧
    remaining C x (complete (serveThenSettle89.append (nativeWord 0))) =
      remaining C x (complete (serveThenSettle89.append (nativeWord 1))) ∧
    ∃ (extra : Offer) (s : Room),
      let v := serveThenSettle89.append extra
      paid C hr x v s ∧ signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      preserved C hr x v s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,_,l,r,_⟩ := Seeker.Certain316.named C hc b
  have z := recovered hc p l r
  have ax : patternOf (finish s .kept) = ((true,true),(true,true)) :=
    (original hc p l r .kept).1
  obtain ⟨q,_,done,_,_,_,_,_,_,ok⟩ := contrast (z .kept).1 ax
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,
    fun i => (runComplete (turnPaid initial i)).1,
    common_suffix (sharedTurn initial).2.1 openStep,
    extra,s,p,l,r,z,q,done,ok,(pointerBill done 12).2⟩

end Seeker.Serial319

namespace Seeker.Duty319
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Close318 Seeker.Serial319
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- Bind four tests to the physical histories before speaking of a reader. -/
theorem controls (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let a := finish s .kept
    let v := fine w s .kept
    joint a.2 = point 0 ∧
    joint (doubleRoom a).2 = point togetherStep ∧
    joint (finish s .oneKnock).2 = point firstStep ∧
    joint (finish s .threeKnocks).2 = point (3,0) ∧
    ¬ remaining C x (v.append coarseWord) cellQ ∧
    remaining C x ((doubleWord v).append coarseWord) cellQ ∧
    ¬ remaining C x (fine w s .oneKnock) (oldQ s) ∧
    remaining C x (fine w s .threeKnocks) (oldQ s) := by
  intro a v
  have h : patternOf a = ((true,true),(true,true)) := (original hc p l r .kept).1
  have e : paid C hr x v a := (readings hc p l r .kept).1
  have t := contrast e h
  have k (i : Ending) : joint (finish s i).2 =
      Void318.rawOf (ports (label i)).1 (ports (label i)).2 := by
    have m := (original hc p l r i).1
    rw [Void318.raw,show signAt (finish s i) 0 = _ from congrArg Prod.fst m,
      show signAt (finish s i) 1 = _ from congrArg Prod.snd m]
  obtain ⟨_,_,_,_,_,_,x0,x1,_⟩ := t
  refine ⟨k .kept,?_,?_,?_,x0,x1,separates hc p l r⟩
  · have a0 : signAt a 0 = (true,true) := congrArg Prod.fst h
    have a1 : signAt a 1 = (true,true) := congrArg Prod.snd h
    rw [Void318.raw,doubleRoom,signOther _ 1 0 (by decide),signTurn _ e.2.2.1.2.2 0,
      signTurn _ (turnPaid e 0).2.2.1.2.2 1,signOther _ 0 1 (by decide),a0,a1]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [k]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [k]
    ext i j
    fin_cases i <;> fin_cases j <;> decide

theorem calibrated (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    {R : Index → WordFrom Fr gTwo → Prop} (cal : tests C x w s R) (st : stableAnswers R) :
    (∀ g h, R g = R h ↔ productReading (point g) = productReading (point h)) ↔
      ¬ Function.Injective R := by
  obtain ⟨_,_,_,_,a,b,c,d⟩ := controls hc p l r
  obtain ⟨u,v,y,z⟩ := cal
  rw [signIff st]
  refine ⟨And.left,fun loss => ⟨loss,?_,?_⟩⟩
  · intro e
    exact a (u.mp (e.symm ▸ v.mpr b))
  · intro e
    have ee : R firstStep = R (3,0) := shift st e firstStep
    exact c (y.mp (ee.symm ▸ z.mpr d))

/-- A single bit on the double knock is enough on the additive domain,
    given a genuine loss and the earlier stability hypotheses. -/
theorem integer {V : Type*} [AddCommGroup V] [IsAddTorsionFree V]
    (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (R : JointM →+ V) (st : Loss318.stable R) (loss : ¬ Function.Injective R)
    (answer : V → Prop)
    (a : answer (R (joint (finish s .kept).2)) ↔
      remaining C x ((fine w s .kept).append coarseWord) cellQ)
    (b : answer (R (joint (doubleRoom (finish s .kept)).2)) ↔
      remaining C x ((doubleWord (fine w s .kept)).append coarseWord) cellQ) :
    Loss318.exactOn R true ∧ ∀ X, R (knockFirst X) = R (knockSecond X) ∧
      R (knockFirst (knockSecond X)) = -R X := by
  obtain ⟨ha,hb,_,_,no,yes,_⟩ := controls hc p l r
  rw [ha] at a
  rw [hb] at b
  apply Loss318.derived st loss
  refine ⟨point 0,?_⟩
  intro k
  have eq : R (point togetherStep) = R (point 0) := k
  exact no (a.mp (eq ▸ b.mpr yes))

end Seeker.Duty319

namespace Seeker.Other319
open APFOne APFPaper1.Continuation
open LawsOfForm
open APFMark.Inside (Wire twoModulators runWire firstOf secondOf)
open APFOne.OccupiedFlight (charge)
open Seeker.Domain089 (context89)
open Seeker.Dispatch (Room keys)
open APFPaper5.K1.SideAndRing (held)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Serial319
variable {C : NNReal} {hr : Respects C} {x y s t : Room} {w v : Offer}

theorem layoutOther (s : Room) :
    context89 (mirror s).2 0 = context89 s.2 0 ∧
    context89 (mirror s).2 1 = stencil (signAt s 1).swap := by
  have a (i : Fin 9) : (firstOf (mirror s).2).2 i = (firstOf s.2).2 i := by
    fin_cases i <;> rfl
  have b (i : Fin 9) :
      value ((secondOf (mirror s).2).2 i) =
      Fin.cases (stencil (signAt s 1).swap).1 (stencil (signAt s 1).swap).2 i := by
    let j : Fin 18 := ⟨i.val+9,by omega⟩
    change bitAt s (wire.2 j) = _
    have h : ¬ j.val < 9 := by simp [j]
    simp only [wire,if_neg h,readBits]
    unfold j
    fin_cases i <;> rfl
  refine ⟨Prod.ext (congrArg value (a 0)) (funext fun j => ?_),
    Prod.ext (b 0) (funext fun j => ?_)⟩
  · exact congrArg value (a j.succ)
  · exact b j.succ

theorem enter (p : paid C hr x w s) : paid C hr x (w.append lead) (mirror s) := by
  have own : drawn (mirror s) := fun _ => rfl
  have ok : live C hr (mirror s) := by
    refine ⟨taskWith C hr s _ p.2.2.1.1 own,own,?_⟩
    intro j
    fin_cases j
    · exact (layoutOther s).1.symm ▸ p.2.2.1.2.2 0
    · change held (context89 (mirror s).2 1)
      rw [(layoutOther s).2,APFOccupant.HeldRing.held_iff]
      generalize (signAt s 1).swap = u
      rcases u with ⟨a,b⟩
      cases a <;> cases b <;> simp [stencil]
  have cost : charge lead ⊆ keys := by
    change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators wire)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]
    exact Dispatch.wireCost _
  exact appendPaid p _ ⟨_,⟨trivial,rfl⟩,rfl⟩ ok cost

theorem rotateConjugate (s : Room) : reading (mirror s) = quarter (conjReading (joint s.2)) := by
  have a : signAt (mirror s) 0 = signAt s 0 := by unfold signAt; rw [(layoutOther s).1]
  have b : signAt (mirror s) 1 = (signAt s 1).swap := by
    change ((context89 (mirror s).2 1).2 3,(context89 (mirror s).2 1).2 7) = _
    rw [(layoutOther s).2]
    generalize signAt s 1 = u
    rcases u with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  rw [reading,Void318.raw,Void318.raw,a,b]
  generalize signAt s 0 = u
  generalize signAt s 1 = v
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem paidOther (p : paid C hr x w s) :
    paid C hr x (other w) (output s) ∧
    reading (output s) = quarter (conjReading (joint s.2)) :=
  ⟨(runComplete (enter p)).1,(runComplete (enter p)).2.trans (rotateConjugate s)⟩

theorem otherProfile (hc : 1 ≤ C) (p : paid C hr x w s) (q : paid C hr y v t)
    (g : s.1 = t.1) :
    remaining C x (other w) = remaining C y (other v) ↔
      conjReading (joint s.2) = conjReading (joint t.2) := by
  have inj : Function.Injective quarter := by
    intro m n h
    ext
    · exact congrArg (fun z : GaussianInt => z.im) h
    · exact neg_injective (congrArg (fun z : GaussianInt => z.re) h)
  unfold other
  rw [completeProfile hc (enter p) (enter q) g,rotateConjugate,rotateConjugate,inj.eq_iff]

/-- On all three named leaves even the strongest readings used in the serial
    test are unchanged by using the conjugate recorder. -/
theorem sameThree (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (i : Ending) :
    let z := finish s i
    let v := fine w s i
    paid C hr x (other v) (output z) ∧
    ReturnTest.agrees (output z) z ∧
    remaining C x (other v) = remaining C x v ∧
    (∀ E : Mx 2, chance (output z) E = chance z E) ∧
    (remaining C x (other v) ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (remaining C x (other v) ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) := by
  intro z v
  obtain ⟨a,b,c,d,e,f,g,_⟩ := recovered hc p l r i
  have old : paid C hr x v z := a
  have new := (paidOther old).1
  have pat : patternOf z = ports (label i) := (original hc p l r i).1
  have eq : code (mirror z) = code z := by
    rw [codes,rotateConjugate,reading,Void318.raw,show signAt z 0 = _ from congrArg Prod.fst pat,
        show signAt z 1 = _ from congrArg Prod.snd pat]
    cases i <;> decide
  have same : ReturnTest.agrees (output z) z := by
    refine ⟨rfl,fun k => (new.2.2.1.2.1 k).trans (old.2.2.1.2.1 k).symm,?_⟩
    intro j
    exact (displayed (mirror z) j).trans
      ((congrArg (fun u => display u j) eq).trans ((displayed z j).symm.trans (c.2.2 j)))
  have id : remaining C x (other v) = remaining C x v :=
    samePaid new old (ReturnTest.agree_gives_same_profile C _ _ same)
  have ctx : context89 (output z).2 = context89 (finalRoom z).2 := by
    unfold output
    funext k
    fin_cases k
    · exact (positions (mirror z)).1.trans
        ((congrArg (fun u => stencil (ports u).1) eq).trans (positions z).1.symm)
    · exact (positions (mirror z)).2.trans
        ((congrArg (fun u => stencil (ports u).2) eq).trans (positions z).2.symm)
  refine ⟨new,same,id,?_,?_⟩
  · intro E
    refine Eq.trans ?_ (e E)
    change chance (output z) E = chance (finalRoom z) E
    unfold chance
    rw [ringNumber (s := output z) (t := finalRoom z) ctx]
  · rw [id]
    exact ⟨(protected_pointer hc p l r i).1,(alternative_pointer hc p l r i).1⟩

theorem differentTurns (hc : 1 ≤ C) (p : paid C hr x w s) :
    (∀ i, paid C hr x (other (w.append (nativeWord i))) (output (after i s))) ∧
    remaining C x (other (w.append (nativeWord 0))) ≠
    remaining C x (other (w.append (nativeWord 1))) := by
  refine ⟨fun i => (paidOther (turnPaid p i)).1,?_⟩
  rw [ne_eq,otherProfile hc (turnPaid p 0) (turnPaid p 1) rfl]
  rw [Void318.raw,Void318.raw,signTurn _ p.2.2.1.2.2 0,signOther _ 0 1 (by decide),
    signTurn _ p.2.2.1.2.2 1,signOther _ 1 0 (by decide)]
  generalize signAt s 0 = m
  generalize signAt s 1 = n
  rcases m with ⟨a,b⟩
  rcases n with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sameAfterBoth (hc : 1 ≤ C) (p : paid C hr x w s)
    (a : patternOf s = ((true,true),(true,true))) :
    remaining C x (other (doubleWord w)) = remaining C x (other w) := by
  have h := contrast p a
  have g : (doubleRoom s).1 = s.1 := rfl
  exact (otherProfile hc h.1 p g).mpr h.2.2.2.1

theorem lostContrast (hc : 1 ≤ C) (p : paid C hr x w s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) :
    let v := fine w s .kept
    remaining C x (complete (doubleWord v)) ⟨gTwo,cellTest90 12⟩ ∧
    ¬ remaining C x (other (doubleWord v)) ⟨gTwo,cellTest90 12⟩ := by
  intro v
  have f : paid C hr x v (finish s .kept) := (readings hc p l r .kept).1
  have a : patternOf (finish s .kept) = ((true,true),(true,true)) :=
    (original hc p l r .kept).1
  have eq := sameAfterBoth hc f a
  have b := (sameThree hc p l r .kept).2.2.2.2.2
  exact ⟨(contrast f a).2.2.2.2.2.2.2.2.2,
    fun h => b.mp ((congrFun eq ⟨gTwo,cellTest90 12⟩).mp h) rfl⟩

end Seeker.Other319

namespace Astra.Renewal319
open APFOne APFPaper1.Continuation
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (afterService89 serveThenSettle89)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Pair083 (named83 reached83)
open Seeker.Return (satisfies cls)
open Seeker.Repeat098 (end98 repeatWord98)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Seeker.Serial319 (fine complete finalRoom doubleWord doubleRoom)
open Seeker.Other319 (other output)
open Astra.RecordRefinement316 (Ending finish readings)
open LawsOfForm (value)
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- The original keeper brings this actual grid to the literal starting room of 098.
    Its proof uses the settled named launch, independently of the stored signs. -/
theorem keeperAt (g : namedGrid s) :
    Executes step (pKeepTwo site).val.2 s (end98 0 s.2) := by
  have saved := (Seeker.Return.pairRun Seeker.Return.order (flatFinish named83)).2.2.1
  change (afterService89 named83).1 = (flatFinish named83).1 at saved
  have grid : s.1 = (flatFinish named83).1 := g.trans saved
  apply (ServingMotion.executes_iff _ _ _).mpr
  constructor
  · rw [grid]
    rfl
  · apply Prod.ext
    · exact grid.symm
    · rfl

theorem atStart (p : paid C hr x w s) (g : namedGrid s) :
    ReturnTest.agrees s (end98 0 s.2) := by
  have eq := ((ServingMotion.executes_iff _ _ _).mp (keeperAt g)).2
  rw [eq]
  refine ⟨rfl,?_,?_⟩
  · intro i
    rw [p.2.2.1.2.1 i]
    fin_cases i <;> rfl
  · intro j
    exact (congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell
      APFMark.Inside.twoModulators.dims s.2 j)).symm

/-- 098's word contains n+1 complete instances of the registered sameWord. -/
theorem repeatFrom (hc : 1 ≤ C) (m : Seeker.Contact.Memory) (n : ℕ) :
    Executes step (repeatWord98 n) (end98 0 m) (end98 (n+1) m) ∧
    satisfies C hr (end98 (n+1) m) := by
  induction n with
  | zero =>
    have next := Seeker.Repeat098.nextService98 C hc hr 0 m
    exact ⟨next.1,next.2.2⟩
  | succ n ih =>
    have next := Seeker.Repeat098.nextService98 C hc hr (n+1) m
    exact ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,next.1⟩,next.2.2⟩

theorem extendPaid (p : paid C hr x w s) {z : Room} {v : Offer}
    (run : Executes step v s z) (bill : charge v = keys) (met : satisfies C hr z) :
    Seeker.Persistence307.paid C hr x (w.append v) z := by
  have all := (executes_append step w v x z).mpr ⟨_,p.1,run⟩
  have cost : charge (w.append v) = keys := by
    rw [charge_append,p.2.2.2.1,bill,Finset.union_self]
  refine ⟨all,⟨⟨_,all⟩,?_⟩,met,cost,Seeker.Service097.priced97 _ cost,?_⟩
  · change calibration gTwo (charge (w.append v)) ≤ cap C gTwo
    rw [cost,← p.2.2.2.1]
    exact p.2.1.2
  · intro t u
    rw [Seeker.Close124.fitsAfter C _ all,cost]
    rfl

/-- Re-execute the literal keeper on the paid prefix. All its off-list words
    remain readable, and the original full-task and suffix bill are retained. -/
theorem keep (p : paid C hr x w s) (g : namedGrid s) :
    Seeker.Persistence307.paid C hr x (w.append (pKeepTwo site).val.2) (end98 0 s.2) ∧
    (∀ j : Fin 18, (end98 0 s.2).2.2 j = s.2.2 j) := by
  have cl : cls C s = cls C (end98 0 s.2) :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ (atStart p g))
  have met := p.2.2.1.1
  refine ⟨extendPaid p (keeperAt g) rfl ?_,Seeker.Repeat098.offList98 0 _⟩
  intro t h
  exact cl ▸ met t h

/-- Actual execution starts directly at the stored room. The keeper need not
    be inserted. At its own new grid the result equals 098 in every observable
    and preserves all eighteen incoming interior answers. -/
theorem renew (hc : 1 ≤ C) (p : paid C hr x w s) (g : namedGrid s) (n : ℕ) :
    ∃ z : Room, Executes step (repeatWord98 n) s z ∧
      Seeker.Persistence307.paid C hr x (w.append (repeatWord98 n)) z ∧
      ReturnTest.agrees z (end98 (n+1) s.2) ∧
      ∀ j : Fin 18, value (z.2.2 j) = value (s.2.2 j) := by
  have ref := repeatFrom (hr := hr) hc s.2 n
  have mv := Seeker.Return297.moves (repeatWord98 n) (atStart p g)
  obtain ⟨z,hz⟩ := mv.2.mpr ⟨_,ref.1⟩
  have agree := mv.1
  rw [reached83 _ hz,reached83 _ ref.1] at agree
  have cl : cls C z = cls C (end98 (n+1) s.2) :=
    Quot.sound (ReturnTest.agree_gives_same_profile C _ _ agree)
  have met : satisfies C hr z := fun t ht => cl.symm ▸ ref.2 t ht
  exact ⟨z,hz,extendPaid p hz (Seeker.Repeat098.resource98 n) met,agree,
    fun j => (agree.2.2 j).trans (congrArg value (Seeker.Repeat098.offList98 _ _ j))⟩

theorem readAfter (hc : 1 ≤ C) (p : paid C hr x w s) (g : namedGrid s) (n : ℕ) (j : Fin 18) :
    let v := w.append (repeatWord98 n)
    (remaining C x v ⟨gTwo,cellTest90 j⟩ ↔ remaining C x w ⟨gTwo,cellTest90 j⟩) ∧
      ∀ ε, Seeker.Price086.bill86 ε (v.append (cellTest90 j)) = 3*ε := by
  intro v
  obtain ⟨z,_,paidZ,_,same⟩ := renew hc p g n
  have post := atCut paidZ.1 paidZ.2.1 (by rw [paidZ.2.2.2.1]) j
  have pre := atCut p.1 p.2.1 (by rw [p.2.2.2.1]) j
  exact ⟨post.1.trans ((congrArg (· = true) (same j)).to_iff.trans pre.1.symm),
    Seeker.Service097.priced97 _ (post.2.trans paidZ.2.2.2.1)⟩

theorem stored (d : Bool) (p : paid C hr x w s) :
    paid C hr x (variantWord d w) (variantRoom d s) := by
  cases d
  · exact (Seeker.Other319.paidOther p).1
  · exact (Seeker.Serial319.runComplete p).1

/-- The complete renewed grid, including the book, depends only on the
    repetition count at the named launch. -/
theorem commonGrid (n : ℕ) (a b : Seeker.Contact.Memory) :
    (end98 n a).1 = (end98 n b).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun g => (Seeker.Lineage092.normal92 (g,a)
      (CornerScalar.joint (Seeker.Repeat098.gain98 (n+1)) APFPaper6.TwoWays.singlet)).1) ih

-- Grid projection proofs from Seeker.Trial320, keeping this build on its
-- original 319 supplier snapshot.

theorem gridAfter (s : Room) (i : Fin 2) : (after i s).1 = s.1 := rfl

theorem gridDouble (s : Room) : (doubleRoom s).1 = s.1 :=
  (gridAfter (after 0 s) 1).trans (gridAfter s 0)

theorem gridReset (s : Room) (n : ℕ) : (resetTo n s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n h => exact (gridAfter (resetTo n s) 0).trans h

theorem gridLanded (s y : Room) (n : ℕ) : (landed s n y).1 = y.1 :=
  (gridReset (result s y) n).trans (show (result s y).1 = y.1 from rfl)

theorem gridFinish (s : Room) (j : Ending) : (finish s j).1 = s.1 := by
  have h : (atControl (after 0 s) 3).1 = s.1 := by
    unfold atControl
    rw [gridLanded]
    exact (gridAfter (after 0 (after 0 s)) 0).trans
      ((gridAfter (after 0 s) 0).trans (gridAfter s 0))
  cases j <;> simp only [finish, gridReset, gridLanded, h]

theorem variantGrid (s : Room) (d : Bool) (g : namedGrid s) :
    namedGrid (variantRoom d s) := by cases d <;> exact g

/-- All three original endings retain their two old pointers through the
    same registered renewals under either recorder. -/
theorem three (hc : 1 ≤ C) (p : paid C hr x w s) (g : namedGrid s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false))
    (i : Ending) (d : Bool) (n : ℕ) :
    let u := variantWord d (fine w s i)
    let t := variantRoom d (finish s i)
    let v := u.append (repeatWord98 n)
    (∃ z, Executes step (repeatWord98 n) t z ∧ Seeker.Persistence307.paid C hr x v z ∧
      z.1 = (end98 (n+1) named83).1) ∧
    (remaining C x v ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
    (remaining C x v ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) := by
  intro u t v
  have run := stored d (readings hc p l r i).1
  have grid : namedGrid t := variantGrid _ d ((gridFinish s i).trans g)
  obtain ⟨z,h,q,a,_⟩ := renew hc run grid n
  have ptr : (remaining C x u ⟨gTwo,cellTest90 17⟩ ↔ i = .kept) ∧
             (remaining C x u ⟨gTwo,cellTest90 12⟩ ↔ i ≠ .kept) := by
    cases d
    · exact (Seeker.Other319.sameThree hc p l r i).2.2.2.2
    · have orig := (Seeker.Serial319.recovered hc p l r i).2.2.2.2.2
      exact ⟨orig.1,orig.2.1⟩
  exact ⟨⟨z,h,q,a.1.trans (commonGrid _ _ _)⟩,
    (readAfter hc run grid n 17).1.trans ptr.1,(readAfter hc run grid n 12).1.trans ptr.2⟩

/-- From the kept 1111 ending the fourth offer turns both members once.
    The same registered service runs after either recorder even though the
    two original cell 12 answers disagree after every positive repetition. -/
theorem fourth (hc : 1 ≤ C) (p : paid C hr x w s) (g : namedGrid s)
    (l : signAt s 0 = (false,false)) (r : signAt s 1 = (false,false)) (d : Bool) (n : ℕ) :
    let u := variantWord d (doubleWord (fine w s .kept))
    let t := variantRoom d (doubleRoom (finish s .kept))
    (∃ z, Executes step (repeatWord98 n) t z ∧
      Seeker.Persistence307.paid C hr x (u.append (repeatWord98 n)) z ∧
      z.1 = (end98 (n+1) named83).1) ∧
    (remaining C x (u.append (repeatWord98 n)) ⟨gTwo,cellTest90 12⟩ ↔ d = true) := by
  intro u t
  have f := (readings hc p l r .kept).1
  have turns := turnPaid (turnPaid f 0) 1
  have run : paid C hr x u t := stored d turns
  have grid : namedGrid t := variantGrid _ d ((gridDouble _).trans ((gridFinish s .kept).trans g))
  obtain ⟨z,h,q,a,_⟩ := renew hc run grid n
  refine ⟨⟨z,h,q,a.1.trans (commonGrid _ _ _)⟩,(readAfter hc run grid n 12).1.trans ?_⟩
  have old := Seeker.Other319.lostContrast hc p l r
  cases d
  · exact ⟨fun a => (old.2 a).elim,fun e => Bool.noConfusion e⟩
  · exact iff_of_true old.1 rfl

/-- Both named B06 launches reach the required calibrated grid. The word
    whose copies are renewed is the registered original joint protocol. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let x := APFOne.FirstPairRecord.start site b named83
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ namedGrid s ∧ signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      ∀ (d : Bool) (n : ℕ),
        let u := variantWord d (doubleWord (fine w s .kept))
        let t := variantRoom d (doubleRoom (finish s .kept))
        (∃ z, Executes step (repeatWord98 n) t z ∧
          Seeker.Persistence307.paid C hr x (u.append (repeatWord98 n)) z ∧
          z.1 = (end98 (n+1) named83).1) ∧
        (remaining C x (u.append (repeatWord98 n)) ⟨gTwo,cellTest90 12⟩ ↔ d = true) := by
  intro hr x
  obtain ⟨_,mem,_,_,_,_,_,_,_,extra,s,p,g,l,r,_⟩ := Seeker.Certain316.named C hc b
  exact ⟨mem,extra,s,p,g,l,r,fourth hc p g l r⟩

end Astra.Renewal319
