/-
name: APFSEO_If_one_ring_may_be_two_changes_ahead_two_rings_that_started_alike_can_run_on_for_ever_and_if_four_they_can_settle_a_quarter_turn_apart
title: If one ring may be two changes ahead two rings that started alike can run on for ever, and if four, they can settle a quarter turn apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. finite_lead, chain, same_total: runs put end to end.
 2. common_hub, periods, long_prefix: as long as one likes.
 3. split_from_any: from every common start.
note: The guard on the contact and when it is tried are supplied. An APF SEO side study. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_RunsWithABoundOnTheLeadAndFourThatLeadToOneCommonState
import Theorems.Thm_APFSEO_If_neither_of_two_rings_may_be_more_than_one_gate_change_ahead_of_the_other_then_the_changes_come_in_pairs_one_on_each_ring
import Definitions.Def_APFSEO_HowFarOneRingMayBeAheadOfTheOther

set_option autoImplicit false

namespace SharedOrigin

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

open SerialContact (hub cycle32 we33)

theorem finite_lead {w : ℕ} {l : List Click} (h : bounded w l) : lead w l := by
  intro i
  by_cases e : i ≤ l.length
  · exact h ⟨i,by omega⟩
  · rw [List.take_of_length_le (by omega)]
    have d : closeBy w (l.take l.length) := h ⟨l.length,by omega⟩
    simpa using d

theorem chain {u v y : Rings} {w : ℕ} {l r : List Click}
    (a : block u v w l) (b : block v y w r) (q : closedCount l) :
    block u y w (l ++ r) := by
  obtain ⟨c,d⟩ := SerialContact.append_moves u l r
  rw [a.1,a.2.2.2,b.1] at c
  rw [a.2.1,b.2.1] at d
  refine ⟨c,d,lead_by_blocks a.2.2.1 b.2.2.1 q,?_⟩
  unfold SerialContact.run
  rw [List.foldl_append]
  exact (congrArg (fun x => run x r) a.2.2.2).trans b.2.2.2

theorem same_total {l r : List Click} (a : closedCount l) (b : closedCount r) :
    closedCount (l ++ r) := by
  unfold closedCount at *
  obtain ⟨p,q⟩ := count_append l r
  rw [p,q,a,b]

theorem common_hub (a : St) (ha : held a) :
    ∃ l, block (fire (a,a)) hub 2 l ∧ closedCount l := by
  rcases four _ ha with rfl|rfl|rfl|rfl
  · exact ⟨from0,⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩,by decide⟩
  · exact ⟨from1,⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩,by decide⟩
  · exact ⟨from2,⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩,by decide⟩
  · exact ⟨from3,⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩,by decide⟩

theorem periods (n : ℕ) :
    ∃ l, block hub hub 2 l ∧ closedCount l ∧ l.length = 32*n := by
  induction n with
  | zero => exact ⟨[],⟨rfl,rfl,lead_nil 2,rfl⟩,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨r,b,e,d⟩ := ih
    obtain ⟨v,m,x,y,t,_⟩ := SerialContact.period
    have z : closedCount cycle32 := x.trans y.symm
    have h : block hub hub 2 cycle32 := ⟨v,m,finite_lead (by decide +kernel),t⟩
    refine ⟨r ++ cycle32,chain b h e,same_total e z,?_⟩
    rw [List.length_append,show cycle32.length = 32 by decide,d]
    omega

theorem long_prefix (a : St) (ha : held a) (n : ℕ) :
    ∃ l, block (fire (a,a)) hub 2 l ∧ closedCount l ∧ 32*n ≤ l.length ∧
      (∀ i, ¬ jointRest (run (fire (a,a)) (l.take i))) ∧
      block (fire (a,a)) (z3,z3) 2 (l ++ we33) := by
  obtain ⟨p,g,c⟩ := common_hub a ha
  obtain ⟨r,t,m,d⟩ := periods n
  have f := chain g t c
  have q := same_total c m
  have b : block hub (z3,z3) 2 we33 :=
    ⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩
  refine ⟨p ++ r,f,q,by rw [List.length_append,d];omega,
    SerialContact.no_joint_cut f.1 ?_,chain f b q⟩
  rw [f.2.2.2]
  unfold jointRest
  decide

theorem split_from_any (a : St) (ha : held a) :
    ∃ l, block (fire (a,a)) (z0,z3) 4 l ∧ countA l = countB l + 4 := by
  obtain ⟨p,g,c⟩ := common_hub a ha
  have high : block (fire (a,a)) hub 4 p := by
    refine ⟨g.1,g.2.1,?_,g.2.2.2⟩
    intro k
    have q := g.2.2.1 k
    unfold closeBy at *
    omega
  have r : block hub (z0,z3) 4 exit4 :=
    ⟨by decide +kernel,by decide,finite_lead (by decide +kernel),by decide +kernel⟩
  refine ⟨p ++ exit4,chain high r c,?_⟩
  obtain ⟨x,y⟩ := count_append p exit4
  unfold closedCount at c
  rw [x,y,c,show countA exit4 = 8 by decide,show countB exit4 = 4 by decide]

end SharedOrigin
