/-
name: APFAuditor_on_both_original_launches_one_fixed_word_for_each_members_knock_can_follow_the_joint_at_every_setting_and_the_classes_of_the_product_come_out
title: On both original launches one fixed word for each member's knock can follow the joint at every setting, and the classes of the product come out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 240, 21 December 2026, Closet auditor/240, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fromLists, sameSetting, arrives: two lists of knocks that reach one ordered setting have the same paid futures, so the joint's table can be used again.
 2. comparisons: a knock of either from rest gives the same paid futures, and two are told from none.
 3. realize, named: so the classes of the product, on both named launches.
note: It uses the sampled contact of Seeker 342, whose wire was chosen. That a joint must be of this kind is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AListOfKnocksForEachSettingOfTheTwoMembers
import Theorems.Thm_APFAuditor_for_answers_that_can_be_used_again_the_classes_of_the_product_come_out_exactly_when_a_knock_of_either_from_rest_is_the_same_and_two_are_told_from_none
import Definitions.Def_APFAuditor_AnAnswerOnSixteenSettingsThatCanBeUsedAgain

set_option autoImplicit false

namespace Seeker.Check240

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

open Fold240

open Train342 (pin word room)

/-- A fixed suffix per address, with all histories returning to their
    settings up to the complete original paid futures. -/
theorem fromLists {V : Family} {L : List Bool → Offer}
    (covers : ∀ p, ∃ ls, visited home ls = p ∧ V p = L ls)
    (run : ∀ ls, ∃ y, paid C hr x (L ls) y)
    (table : ∀ ls, remaining C x (L ls) = response C x V (visited home ls))
    (stepWord : ∀ i, ∃ d, ∀ ls, L (ls ++ [i]) = (L ls).append d)
    (i : Bool) : later C hr x V (move (member i)) := by
  obtain ⟨d,hd⟩ := stepWord i
  refine ⟨d,fun z => ?_⟩
  obtain ⟨ls,hz,hV⟩ := covers z
  have k : visited home (ls ++ [i]) = move (member i) (visited home ls) := by
    unfold visited
    rw [List.foldl_append]
    rfl
  have f := table (ls ++ [i])
  rw [hd,k] at f
  rw [hz] at f
  rw [hV]
  refine ⟨?_,f⟩
  rw [← hd]
  exact run _

/-- Comparisons on actual reached states with the sampled contact.
    No product comparison is used to prove either comparison. -/
theorem comparisons (p : paid C hr x w s) (f : signAt s 0 = base) :
    remaining C x (word w [true]) = remaining C x (word w [false]) ∧
    remaining C x (word w [false,false]) ≠ remaining C x (word w []) := by
  obtain ⟨a,ag,ae⟩ := Paid342.responds p (pin true)
  obtain ⟨b,bg,be⟩ := Paid342.responds p (pin false)
  obtain ⟨bb,_,bbe⟩ := Paid342.responds b (pin false)
  refine ⟨(Held320.samePattern a b (ag.trans bg.symm) (ae.trans be.symm)).2.1,fun e => ?_⟩
  have o := (bbe.trans (congrArg Pair339.both be)).symm.trans (Held320.recoverPattern bb p e)
  have h : spin (spin (signAt s 0)) = signAt s 0 := congrArg Prod.fst o
  rw [f] at h
  exact (by decide : spin (spin base) ≠ base) h

theorem arrives (a : Pattern) : visited home (route a) = a := Classical.choose_spec (Train342.covers a)

/-- Only equality for two presentations of the SAME ordered setting
    is used to construct the reusable table. -/
theorem sameSetting (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base)
    (ls : List Bool) :
    remaining C x (word w ls) = response C x (pick w) (visited home ls) := by
  obtain ⟨u,g,e⟩ := Train342.execute p f b ls
  obtain ⟨v,k,l⟩ := Train342.execute p f b (route (visited home ls))
  rw [arrives] at l
  exact (Held320.samePattern u v (g.trans k.symm) (e.trans l.symm)).2.1

theorem realize (p : paid C hr x w s) (f : signAt s 0 = base) (b : signAt s 1 = base) :
    later C hr x (pick w) left ∧ later C hr x (pick w) right ∧
    total (response C x (pick w)) := by
  have l := fromLists (V := pick w) (L := word w)
    (fun z => ⟨route z,arrives z,rfl⟩)
    (fun ls => ⟨_,(Train342.execute p f b ls).1⟩)
    (sameSetting p f b)
    (fun i => ⟨give (pin i),fun ls => by unfold word; rw [List.foldl_append]; rfl⟩)
  have a : later C hr x (pick w) left := l true
  have d : later C hr x (pick w) right := l false
  refine ⟨a,d,(paidCriterion a d).mpr ?_⟩
  have k := comparisons p f
  rw [sameSetting p f b [true],sameSetting p f b [false],sameSetting p f b [false,false],
    sameSetting p f b []] at k
  exact k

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
    ∃ (extra : Offer) (s : Room),
      let w := serveThenSettle89.append extra
      paid C hr x w s ∧ s.1 = (afterService89 named83).1 ∧
      signAt s 0 = (false,false) ∧ signAt s 1 = (false,false) ∧
      (∀ ls, paid C hr x (word w ls) (room s ls) ∧
        remaining C x (word w ls) = response C x (pick w) (visited home ls)) ∧
      remaining C x (word w [true]) = remaining C x (word w [false]) ∧
      remaining C x (word w [false,false]) ≠ remaining C x (word w []) ∧
      later C hr x (pick w) left ∧ later C hr x (pick w) right ∧
      total (response C x (pick w)) := by
  intro hr x
  obtain ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,_⟩ := Result341.named C hc b
  exact ⟨a,d,g,t,wr,cl,keep,task,first,extra,s,p,e,l,r,
    fun ls => ⟨(Train342.execute p l r ls).1,sameSetting p l r ls⟩,
    (comparisons p l).1,(comparisons p l).2,realize p l r⟩

end Seeker.Check240
