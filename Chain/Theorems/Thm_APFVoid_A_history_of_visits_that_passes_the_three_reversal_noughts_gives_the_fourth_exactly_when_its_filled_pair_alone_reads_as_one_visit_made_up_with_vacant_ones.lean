/-
name: APFVoid_A_history_of_visits_that_passes_the_three_reversal_noughts_gives_the_fourth_exactly_when_its_filled_pair_alone_reads_as_one_visit_made_up_with_vacant_ones
title: A history of visits that passes the three reversal noughts gives the fourth exactly when its filled pair alone reads as one visit made up with vacant ones
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 sameRoom, once, identification, original, onSweep.
note: That each history arises so from the one visit is not had from any source. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory
import Theorems.Thm_APFVoid_Three_tests_of_doubling_on_one_pair_hold_only_while_the_reference_has_room_so_a_run_of_two_rounds_or_more_fails_one_of_them_at_its_own_length
import Definitions.Def_APFVoid_TwoEqualPartsRunOnOnePairAndSetAgainstTheirDoubleAChangeThatKeepsTheLengthAndOneReadAfterThePartsHaveMerged

set_option autoImplicit false

noncomputable section

namespace Astra.Isolated046

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open SingleReturn096 (single)

open Compare046 (afterMerge sizes checks)

open RoundVoid096 (reversals check)

theorem sameRoom (p : Tape) (t : Trace) :
    Spent096.same 2 (done p) (finished t single single) ↔
      p.length=t.length ∧ val p=(t.count a:ℤ) := by
  rw [Spent096.terminal (Lone096.endAt p) (Diagonal096.completes _ _ _) 2
    (by rw [four]; norm_num),or_iff_right (by rw [four]; norm_num),
    JointReading096.erased 2 four.ge,List.length_map,slots,List.length_map]
  have k := UnitVoid096.atOne t
  rw [OpenContact096.bind,slots] at k
  unfold single
  rw [← k]
  rfl

theorem once {t : Trace} (h : reversals t) (ne : 0<t.length)
    {F : Tape → Tape} (u : supplies t F) (c : checks t.length F)
    (r : 8≤t.length → (F (stretch t.length 8)).length ≤ t.length) :
    allOnce t := by
  obtain ⟨n,len,v⟩ := (Rounds096.balanced 2 four.ge t).mp h
  have x := ((sameRoom _ _).mp u).2
  rw [v a,len] at x
  rw [len] at c r
  have z := Compare046.atMost c x r
  intro i
  rw [v i]; omega

theorem identification {t : Trace} (h : reversals t) (ne : 0<t.length) :
    check t ↔ ∃ F : Tape → Tape, supplies t F ∧ sizes t.length F ∧
      blank (done (F (stretch t.length 0))) ∧ afterMerge t.length F := by
  constructor
  · intro c
    have k := (RoundVoid096.exactly t).mp ⟨h,c⟩
    refine ⟨id,?_,fun _ e => e,?_,?_⟩
    · apply (sameRoom _ _).mpr
      exact ⟨Balance046.length ne,by rw [id_eq,value,k a]⟩
    · rw [Balance046.zero,id_eq,value]; rfl
    · exact fun _ _ _ _ _ _ _ _ z => z
  · rintro ⟨F,v,s,z,m⟩
    have c : checks t.length F := fun _ _ e => Compare046.fromMerge m z e
    have k := once h ne v c (fun e => (s _ (Balance046.length e)).le)
    exact ((RoundVoid096.exactly t).mpr k).2

theorem original {t : Trace} (h : reversals t) (ne : 0<t.length) :
    check t ↔ supplies t id := by
  constructor
  · intro c
    apply (sameRoom _ _).mpr
    have k := (RoundVoid096.exactly t).mp ⟨h,c⟩
    exact ⟨Balance046.length ne,by rw [id_eq,value,k a]⟩
  · intro v
    refine (identification h ne).mpr ⟨id,v,fun _ e => e,?_,fun _ _ _ _ _ _ _ _ z => z⟩
    rw [Balance046.zero,id_eq,value]; rfl

theorem onSweep {p e} (plan : Pass (input single single) p e) (t : Trace)
    (h : reversals (t++block)) :
    Spent096.same 2 (done (stretch (t++block).length 1))
      (AtStop096.endAt single single p t) ↔ t=[] := by
  obtain ⟨_,_,_,k⟩ := AtStop096.accepted plan t
  have l := Diagonal096.completes (t++block) single single
  have c : Spent096.same 2 (done (stretch (t++block).length 1)) (AtStop096.endAt single single p t)
      ↔ supplies (t++block) id := by
    unfold supplies
    rw [id_eq,Spent096.terminal (Lone096.endAt _) k 2 (by rw [four]; norm_num),
      Spent096.terminal (Lone096.endAt _) l 2 (by rw [four]; norm_num)]
  have ne : 0<(t++block).length := by
    rw [List.length_append,show block.length=4 by rfl]; omega
  rw [c,←original h ne, UnitVoid096.calibrated h, ←SingleReturn096.unitAt plan]
  exact SingleReturn096.noFurther plan h

end Astra.Isolated046
