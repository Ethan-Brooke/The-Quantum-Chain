/-
APF Foundation Ledger — private research, Seeker 196
name: APFSeeker_the_original_trial_serves_and_presents_both_relay_members_at_three_keys
title: Both relay members on one original trial, at the original three addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 194, native Trial150, Sib 495 Part 10 and record 155. Supplied original receiver.
status: Proved for private research on the stated readings.
statement: One fixed word independent of phases, both views, the exact existing record 155 tally, the original service and a single serial verification at the same whole cost.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No independent receiver creation.
-/
import Theorems.Thm_APFSeeker_one_native_test_checks_both_banks_and_restores_the_whole_room
import Theorems.Thm_APFSeeker_the_reached_two_context_tally_is_the_held_family_number
import Theorems.Thm_APFSib_the_gap_closed_by_families_a_coin_splits_a_room_into_two_rooms_the_grids_numbers_are_families_numbers_and_T_carries_the_world_to_the_mirror_coins_with_links_turned_over

set_option autoImplicit false

namespace Seeker.Relay196

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators numOfTwo signZ firstOf secondOf readsCell Wire)
open APFPaper6.TurnRule3 (Num4)
open APFPaper6.MarkWorld (relay)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served)
open APFOccupant.AnyRings (CtxN FamilyN waysN tallyN numN numN_parts a_familys_number_is_its_members_sum)
open Seeker.HeldEnd097 (reading97)
open APFPaper5.K1.SideAndRing (held)
open APFSib.Undoing (splitA splitB famSum famPlus Raw Family)
open APFSib.Undoing (two_modulators_read_a_room famSum_pair relay_splits)

theorem familyLink (t : Room) :
    (∀ q ∈ members t, Raw q) ∧
    famSum (members t) = asGrid (numN (tallyN (represented t))) := by
  constructor
  · intro q h
    simp only [members,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact two_modulators_read_a_room _ _
    · rw [← (shown t).1]
      exact two_modulators_read_a_room _ _
  · rw [(heldReadback t).2.2.1,tallyRead,members,famSum_pair]

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room} {a : Pair}

theorem relayFamily (h : served C hr b w s a) :
    members (bank s) = [splitA (reading s), splitB (reading s)] ∧
    famSum (members (bank s)) = relay (reading s) ∧
    Family (relay (reading s)) ∧
    numN (tallyN (represented (bank s))) = asPair (relay (reading s)) := by
  have m := (onPorts h).1
  have e : famSum (members (bank s)) = relay (reading s) := by
    rw [m,famSum_pair,relay_splits]
  have link := familyLink (bank s)
  refine ⟨m,e,⟨members (bank s),link.1,e⟩,?_⟩
  rw [← e,link.2,bothHeadings]

theorem sameTrial (h : served C hr b w s a) :
    Executes step present s (bank s) ∧
    Complete C hr b (w.append storeWord) (bank s) ∧
    Complete C hr b ((w.append storeWord).append (send flip)) (moved flip (bank s)) ∧
    Complete C hr b (w.append present) (bank s) ∧
    (bank s).1 = s.1 ∧ (bank s).2.1 = s.2.1 ∧
    reading (bank s) = splitA (reading s) ∧
    reading (moved flip (bank s)) = splitB (reading s) ∧
    members (bank s) = [splitA (reading s),splitB (reading s)] ∧
    famSum (members (bank s)) = relay (reading s) ∧
    Family (relay (reading s)) ∧
    numN (tallyN (represented (bank s))) = asPair (relay (reading s)) :=
  ⟨presentRuns s,storePaid h,(presentPaid h).1,(presentPaid h).2,
    Knock132.gridFixed 1 s,Prepare150.ownAfter 1 s,(delivered h).1,
    (onPorts h).2.1,relayFamily h⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∃ p : Pattern, ∀ b : Bool,
      let w := startLeg 0 0
      let t := bank home
      HeldGrid138.OriginalRun C hr b 1 ∧ served C hr b w home a ∧
      Executes step present home t ∧
      Complete C hr b (w.append storeWord) t ∧
      Complete C hr b ((w.append storeWord).append (send flip)) (moved flip t) ∧
      Complete C hr b (w.append present) t ∧
      reading t = splitA (reading home) ∧
      reading (moved flip t) = splitB (reading home) ∧
      members t = [splitA (reading home),splitB (reading home)] ∧
      famSum (members t) = relay (reading home) ∧ Family (relay (reading home)) ∧
      numN (tallyN (represented t)) = asPair (relay (reading home)) ∧
      reading97 (represented t) = reading97 (views t) ∧
      (∀ c ∈ represented t, ∀ k, held (c k)) ∧
      (∀ v, InClass C gTwo (launch b) ⟨gTwo,w.append (tested v scratch)⟩ ↔ matchAt t v) ∧
      Complete C hr b (w.append (tested p scratch)) t := by
  obtain ⟨a,ha⟩ := Frame194.originalPair C hc hr
  refine ⟨a,signals (bank home),?_⟩
  intro b
  have h := (ha b).2
  have hm : home.2.1 0 = scratch := namedScratch 0 0
  have check := checkedAfter h scratch hm
  obtain ⟨run,one,two,done,_,_,first,second,both,total,fam,num⟩ := sameTrial h
  exact ⟨(HeldGrid138.named C hc hr b 1).1,h,run,one,two,done,first,second,both,total,fam,num,
    (heldReadback _).2.2.2,(heldReadback _).2.1,fun v => (check v).1,
    (check _).2 (exactSignals _)⟩

end Seeker.Relay196
