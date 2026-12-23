/-
name: APFAuditor_on_both_original_launches_the_three_forms_of_the_test_agree_every_receiver_gives_one_service_at_one_price_and_the_controls_fall_where_they_should
title: On both original launches the three forms of the test agree, every receiver gives one service at one price, and the controls fall where they should
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. wireReady, sameService: any two receivers run the series with the same keys, the same whole price of three units, the same readings and the same count held.
 2. different, endToEnd: the crossed receiver has the classes and passes only after a change; and from a word forward and a word back the change is found from four answers.
 3. application, named237: all of it on the two named launches.
note: So neither the service nor its price chooses the receiver. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheThreeFormsOfTheTestTogetherWithTheControls
import Theorems.Thm_APFAuditor_a_joint_has_the_classes_of_the_product_exactly_when_one_fixed_paid_word_leads_from_it_to_the_two_blocks_in_a_row_and_one_leads_back
import Theorems.Thm_APFSeeker_a_held_ring_holds_one_way_on_each_of_its_signs_so_a_spare_ring_put_back_to_its_first_sign_costs_as_much_as_one_that_remembers
import Definitions.Def_APFAuditor_AWordFromTheJointToTheTwoBlocksInARowAndAWordBack
import Definitions.Def_APFSeeker_S337_TheWaysHeldByEachRingOfTheThreeReceivers

set_option autoImplicit false

namespace Seeker.Audit237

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

open Audit236

variable {u : Offer} {F : Receiver}

open Seeker.Fifth321 (oldBit)

theorem wireReady (F : Receiver) : ready C hr x s (physical F) := by
  intro v t j e
  obtain ⟨y,i,k,_⟩ := wire (C := C) (hr := hr) (s := s) (x := x) F j e
  exact ⟨y,i,k⟩

theorem sameService (p : paid C hr x w s) (r : patternOf s = rest)
    (F G : Receiver) (n : ℕ) :
    ∃ y z, paid C hr x (path (physical F) w n) y ∧
      paid C hr x (path (physical G) w n) z ∧ y.1 = z.1 ∧
      charge (path (physical F) w n) = charge (path (physical G) w n) ∧
      (∀ ε : NNReal, bill86 ε (path (physical F) w n) = 3 * ε ∧
          bill86 ε (path (physical G) w n) = 3 * ε) ∧
      (∀ D : APFOne.Dist gTwo, D.val y = D.val z) ∧
      (∑ i, tallyN (family89 y.2) i) = 2 ∧
      (∑ i, tallyN (family89 z.2) i) = 2 := by
  obtain ⟨y,i,k,_⟩ := runTrials p r (wire F) n
  obtain ⟨z,j,l,_⟩ := runTrials p r (wire G) n
  have e := k.trans l.symm
  obtain ⟨h,b,_⟩ := Floor336.tie.{0} i j
  exact ⟨y,z,i,j,e,h,b,Count337.listed i j e,Count337.count y,Count337.count z⟩

theorem different (p : paid C hr x w s) (r : patternOf s = rest) :
    exactPaid C x w (physical backwards) ∧
    ¬ fourProbeTest C hr x w s (physical backwards) ∧
    feedback C hr x s w (physical backwards) ∧
    ¬ feedback C hr x s w (physical opposite) ∧
    ¬ feedback C hr x s w (physical extraBit) ∧
    ¬ feedback C hr x s w (physical blank) := by
  have positive := (exactIff p r (wire backwards)).mpr reverseLabel.1
  obtain ⟨j,k,_⟩ := examples p r
  refine ⟨positive,fun e => reverseLabel.2 ((readClock p r (wire backwards)).mp e),
    (connect p r (wireReady backwards)).2.mp positive,?_,?_,?_⟩
  · exact fun e => failsRelative ((exactIff p r (wire opposite)).mp
      ((connect p r (wireReady opposite)).2.mpr e))
  · exact fun e => j.2 ((twoDirections p r (wireReady extraBit)).mp
      ((connect p r (wireReady extraBit)).2.mpr e)).2
  · exact fun e => k.1 ((twoDirections p r (wireReady blank)).mp
      ((connect p r (wireReady blank)).2.mpr e)).1

theorem endToEnd (p : paid C hr x w s) (r : patternOf s = rest)
    (h : ready C hr x s u) (d : presents C hr x s w u) (b : returns C hr x s w u) :
    exactPaid C x w u ∧
    ∃ F : Receiver, acts C hr x s u F ∧
      Function.Injective (row F) ∧
      let A := book (row F)
      undo C hr x s (physical A) (physical A.symm) ∧
      undo C hr x s (physical A.symm) (physical A) ∧
      lineMatch C x w u A ∧ fourProbeTest C hr x w s (u.append (physical A)) ∧
      (∃! R : JointM →+ GaussianInt, ∀ a, R (array a) = decode (A (F a)).2) ∧
      Loss318.exactOn Numbers328.numeric true ∧
      ∀ X, Numbers328.numeric (knockFirst X) = Numbers328.numeric (knockSecond X) ∧
        Numbers328.numeric (knockFirst (knockSecond X)) = -Numbers328.numeric X := by
  obtain ⟨F,g⟩ := extract h
  have z := (twoDirections p r h).mpr ⟨d,b⟩
  have j := (exactIff p r g).mp z
  obtain ⟨i,e⟩ := correct j
  let A := book (row F)
  have fit (a : Pattern) : (A (F a)).2 = phase a := congrArg Prod.snd (congrFun e a)
  have cal : anchored direct Prod.snd := fun a => rightRow a
  obtain ⟨n,k,l⟩ := allHeld (F := direct) working cal
  refine ⟨z,F,g,i,(reversible A).1,(reversible A).2,(matchIff p r g A).mpr e,?_,?_,k,l⟩
  · apply (readClock p r (compose g (wire A))).mpr
    change clocked (book (row F) ∘ F)
    rw [e]
    exact loops working (by decide)
  · have same : (fun a => (A (F a)).2) = (fun a => (direct a).2) := funext fit
    have eq : ∀ a, (A (F a)).2 = (direct a).2 := congrFun same
    change ∃! R : JointM →+ GaussianInt, ∀ a, R (array a) = decode (A (F a)).2
    simp only [eq]
    exact n

theorem application (p : paid C hr x w s) (r : patternOf s = rest) :
    finding237 C hr x w s :=
  ⟨serial p r,fun _ h => ⟨twoDirections p r h,connect p r h⟩,fun F => runTrials p r (wire F),
    (bothCases p (congrArg Prod.fst r) (congrArg Prod.snd r)).1,different p r⟩

theorem named237 (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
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
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      finding237 C hr x w s := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,_⟩ := Joint335.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,initial,extra,s,p,e,l,r,application p (Prod.ext l r)⟩

end Seeker.Audit237
