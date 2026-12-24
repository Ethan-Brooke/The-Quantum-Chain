/-
name: APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
title: One common word on the three paid keys hides every difference of the finished histories or none, and with the references lined up the signed readings are the whole numbers
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 048, the returns already on 096 (Closet void/return-096), 23 December 2026, 18:51. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 dichotomy, agreement, fixed, split, signed, through, cancellation, undo, onto.
note: Which comparison a joint owes is not settled. P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp
import Theorems.Thm_APFVoid_One_word_on_the_three_paid_keys_that_tells_any_two_finished_histories_apart_runs_on_them_all_and_moves_every_edge_by_the_same_amount_so_it_keeps_every_distinction
import Theorems.Thm_APFVoid_Four_coupled_knocks_and_the_old_clearing_restore_the_room_and_the_keys_and_every_paid_answer_of_any_finished_history_the_doubled_one_too
import Definitions.Def_APFVoid_HowFarAWordMovesEachEdgeAndAFinishedHistoryFollowedByAWord
import Definitions.Def_APFVoid_ANumberOfCoupledKnocksAndTheRestOfTheRoundWithTheOldClearing

set_option autoImplicit false

noncomputable section

namespace Astra.Reading048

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

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open Reach047 (can cone back along inverse reflect width)

open APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open TwoWaysGrid (JField zeroJ)

open RouteRim096 (Rim level contrast diagonal)

open Flight047 (R S onward height)

open TwoRouteCounts096 (room probe field)

open RoundVoid096 (reversals check)

open SingleReturn096 (single)

open Order047 (free iffOnward)

open Flight047 (flight coordinates)

open Result047 (target base)

open Keep047 (moved)

open Reuse047 (varies)

open Later048 (time later)

open Common048 (applied)

open Moving048 (answerBack waitOne)

open Strict047 (one two twice)

/-- A common three-key word on this family loses all distinctions or preserves all. -/
theorem dichotomy (w : W) (pay : charge w ⊆ keys) :
    (∀ p q, point 2 (applied p w)=point 2 (applied q w)) ∨
    (∀ p q, point 2 (applied p w)=point 2 (applied q w) ↔ atEnd p=atEnd q) := by
  by_cases h : varies w
  · exact .inr (fun p q => Common048.reflects p q pay h)
  · exact .inl (fun p q => Classical.byContradiction fun e => h ⟨p,q,e⟩)

/-- The same procedure, even with a moving reference and no demand that
    it restore either earlier room. -/
theorem agreement {t : Trace} (h : reversals t) (ne : 0<t.length)
    {w : W} (pay : charge w ⊆ keys) (v : varies w) :
    point 2 ((finished t single single).append w)=point 2 ((done (base t)).append w) ↔
    check t := by
  rw [Result047.extend]
  change point 2 (applied (target t) w)=point 2 (applied (base t) w) ↔ _
  rw [Common048.reflects _ _ pay v,eq_comm,(Result047.nontrivial h ne).2,
    ←RoundVoid096.exactly,and_iff_right h]

theorem fixed : varies answerBack := by
  refine ⟨one,two,?_⟩
  intro h
  have eq := (Keep047.carry _ _ Keep047.zeroOne answerBack).trans
    (h.trans (Keep047.carry _ _ Keep047.oneTwo answerBack).symm)
  have k := (Moving048.distinct _ _).mp eq
  exact Strict047.price.2.2.1.2
    (Keep047.zeroOne.symm.trans (((Keep047.lossless _ _).mpr k).trans Keep047.oneTwo))

theorem split :
    point 2 (twice.append answerBack)=point 2 ((done one).append waitOne) ∧
    point 2 (twice.append answerBack)≠point 2 ((done one).append answerBack) := by
  refine ⟨Later048.reading.2.2.1 2,?_⟩
  exact mt (agreement Separation046.actual.2.1 (by rw [LiveRounds096.number];decide)
    (by rw [(Moving048.common one 2).1];exact Finset.empty_subset _) fixed).mp
    Separation046.actual.2.2

theorem signed (p q : Tape) : sync p q ↔ val p=val q := by
  constructor
  · rintro ⟨i,j,e⟩
    rw [equal,(time i p).2,(time j q).2] at e
    exact e.2
  · intro h
    refine ⟨q.length,p.length,?_⟩
    rw [equal,(time _ _).1,(time _ _).1,(time _ _).2,(time _ _).2]
    exact ⟨Nat.add_comm _ _,h⟩

theorem through (p q s t : Tape) (e : sync p q) (f : sync s t) :
    sync (p++s) (q++t) := by
  rw [signed,together,together,(signed _ _).mp e,(signed _ _).mp f]

theorem cancellation (p q : Tape) :
    sync p q ↔ ∀ t : Tape, blank (done (t++p)) ↔ blank (done (t++q)) := by
  simp only [signed,Balance046.zero,together]
  constructor
  · intro h s
    rw [h]
  · intro h
    have z := h (rev p)
    rw [(opposite p).2] at z
    omega

theorem undo (p : Tape) :
    atEnd (rev p++p)=atEnd (later (2*p.length) []) ∧
    atEnd (p++rev p)=atEnd (later (2*p.length) []) := by
  simp only [equal,(time _ _).1,(time _ _).2,List.length_append,together,(opposite _).1,(opposite _).2,Balance046.nilVal,List.length_nil]
  omega

theorem onto (z : ℤ) : ∃ p : Tape, val p=z :=
  ⟨form z.natAbs z,(shown _ _ (by omega) (by omega)).2⟩

end Astra.Reading048
