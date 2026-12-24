/-
name: APFSeeker_A_request_that_says_what_the_rings_should_be_next_by_the_whole_history_is_done_by_one_fixed_wire_exactly_when_it_goes_by_the_later_words_that_the_history_allows
title: A request that says what the rings should be next, by the whole history, is done by one fixed wire exactly when it goes by the later words that the history allows
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 365 (Closet seeker/365), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. append_future, wire_iff: the criterion.
 2. family, named: one wire serves both original launches and every later cut.
note: Every such request can be served, so this does not pick one. On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ARequestForTheNextRingsAndAWireThatServesItAtEveryCut
import Theorems.Thm_APFSeeker_For_every_table_that_sends_the_eighteen_cells_to_new_ones_there_is_one_free_wire_on_the_live_service_that_does_it_with_the_listed_cells_and_the_grid_as_they_were
import Theorems.Thm_APFSeeker_Both_rings_can_go_one_round_in_one_free_wire_and_the_same_is_had_by_the_one_and_then_the_other_if_nothing_looks_between
import Definitions.Def_APFSeeker_TheEighteenCellsAsATableAndTheExpressionOfATable
import Definitions.Def_APFSeeker_OneRoundOfBothRingsAtOnce

set_option autoImplicit false

namespace Balance365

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

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

variable {y : Room}

/-- The same word can be appended on both sides of a prefix comparison.
    This does not grant the word admission or reset the spent keys. -/
theorem append_future (h : Future C x w y v) (u : Local) :
    Future C x (w.append u) y (v.append u) := by
  intro i q
  rw [Word.append_assoc,Word.append_assoc]
  exact h _

/-- A finite binary table exists exactly for the requests which are constant
    on the actual paid futures of the fixed-grid active domain. -/
theorem wire_iff (C : NNReal) (hr : Respects C) (x base : Room) (D : Local → St × St) :
    (∃ f, Implements C hr x base D f) ↔ Consistent C hr x base D := by
  constructor
  · rintro ⟨f,_,e⟩ w s v t a b same
    obtain ⟨p,g,_,i⟩ := e w s a
    obtain ⟨q,j,_,k⟩ := e v t b
    have grids := (g.trans a.2).trans (j.trans b.2).symm
    exact i.symm.trans (((profile_iff p q grids).mp (append_future same _)).trans k)
  · intro h
    classical
    let seen (z : St × St) := ∃ w s, OnGrid C hr x base w s ∧ pair s = z
    let F : Policy := fun z => if hit : seen z then D (Classical.choose hit) else z
    refine ⟨control F,empty_alone _,?_⟩
    intro w s a
    obtain ⟨p,_,i,j,k⟩ := universal F a.1
    refine ⟨p,i,j,k.trans ?_⟩
    have yes : seen (pair s) := ⟨w,s,a,rfl⟩
    change (if hit : seen (pair s) then D (Classical.choose hit) else pair s) = _
    rw [dif_pos yes]
    obtain ⟨t,b,e⟩ := Classical.choose_spec yes
    exact h _ t w s b a ((profile_iff b.1 a.1 (b.2.trans a.2.symm)).mpr e)

theorem family (F : Policy) (p : Active C hr x w s)
    (ok : held (F (pair s)).1 ∧ held (F (pair s)).2) :
    paid C hr x (pass w (control F)) (put s (control F)) := by
  obtain ⟨a,_,_,_,e⟩ := universal F p
  have h := (paid_iff a).mpr
  rw [← e] at ok
  exact h ok

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

/-- Quantifier order is deliberate. Fix the table first. This very wire
    then serves either original launch and every active extension. -/
theorem named (F : Policy) (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    let hr := respects hc
    let y := start site b named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo y sameWord ∧
    Executes step sameWord.1.2 y (flatFinish named83) ∧
    step gTwo gTwo (writer site) (flatCut b named83) (flatWrite named83) ∧
    Seeker.Return.cls C (flatWrite named83) = (alignTwo C hr site).carrier ∧
    Executes step (pKeepTwo site).1.2 (flatWrite named83) (flatFinish named83) ∧
    Seeker.Return.satisfies C hr (flatFinish named83) ∧
    paid C hr y serveThenSettle89 (afterService89 named83) ∧
    charge (wireAt (gate (control F))) = ∅ ∧
    ∀ w s, Active C hr y w s →
      let z := put s (control F)
      let u := pass w (control F)
      Executes step u y z ∧ InClass C gTwo y ⟨gTwo,u⟩ ∧
      Seeker.Return.satisfies C hr z ∧ charge u = keys ∧
      (∀ ε, bill86 ε u = 3*ε) ∧
      z.1 = s.1 ∧ z.2.1 = s.2.1 ∧ pair z = F (pair s) ∧
      (∀ {i : Ctx} (q : Word Fr gTwo i), InClass C gTwo y ⟨i,u.append q⟩ ↔
        (∃ r, Executes step q z r) ∧ calibration gTwo (keys ∪ charge q) ≤ cap C gTwo) := by
  obtain ⟨a,c,d,e,f,g,h,i,p,_⟩ := Blank362.named C hc b
  refine ⟨a,c,d,e,f,g,h,i,p,empty_alone _,?_⟩
  intro w s q
  obtain ⟨⟨⟨r,t,j,k,u,v⟩,_⟩,_,l,m,n⟩ := universal F q
  exact ⟨r,t,j,k,u,l,m,n,v⟩

end Balance365
