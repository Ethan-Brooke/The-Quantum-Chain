/-
name: APFVoid_With_the_three_reversal_noughts_the_fourth_holds_exactly_when_some_load_gives_the_answer_of_a_single_meeting_of_the_first_pair_so_a_doubled_run_may_be_undone_and_miss_it
title: With the three reversal noughts the fourth holds exactly when some load gives the answer of a single meeting of the first pair, so a doubled run may be undone and miss it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 atOne, empty, fixed, calibrated, rangeTest, undoOnImage, undoesButMisses.
note: That a single pair must give just its own answer is not had from any source. P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_Four_yes_or_no_answers_that_reference_and_signal_reach_as_far_are_together_that_each_pair_was_met_once_and_an_order_of_eight_with_no_repeat_side_by_side_meets_each_twice
import Definitions.Def_APFVoid_WhetherReferenceAndSignalReachAsFarAndAnOrderOfEightMeetings

set_option autoImplicit false

noncomputable section

namespace Astra.UnitVoid096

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

open OpenContact096

open RoundVoid096 (reversals check)

theorem atOne (t : Trace) : read t [0] [0]=(t.count a:ℤ) := by
  induction t with
  | nil => rw [zero]; rfl
  | cons i t ih =>
    have v : sign i [0] [0]=(if i=a then 1 else 0) := by
      rcases i with ⟨j,k⟩; cases j <;> cases k <;> decide +kernel
    rw [advance,ih,v,List.count_cons]
    by_cases e : i=a <;> simp [e]
    omega

theorem empty (t : Trace) : read t [] []=0 := by
  induction t with
  | nil => exact zero _ _
  | cons i t ih =>
    have v : sign i [] []=0 := by
      rcases i with ⟨j,k⟩; cases j <;> cases k <;> rfl
    rw [advance,v,ih,zero_add]

theorem fixed {t : Trace} (h : reversals t) (x y : Family) :
    read t x y= (t.count a:ℤ)*read block x y := by
  obtain ⟨n,_,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
  have p : t.Perm (visits n) :=
    List.perm_iff_count.mpr fun i => (r i).trans (LiveRounds096.each n i).symm
  rw [r a,←RoundVoid096.scale,bind,bind,
    JointReading096.decoded 2 four.ge,JointReading096.decoded 2 four.ge]
  exact ((p.map (fun i => Selected096.contact i (input x y))).map unit).sum_eq

theorem calibrated {t : Trace} (h : reversals t) :
    check t ↔ read t [0] [0]=read [a] [0] [0] := by
  have once : check t ↔ allOnce t := (and_iff_right h).symm.trans (RoundVoid096.exactly t)
  rw [once,atOne,atOne]
  have e : [a].count a=1 := by decide +kernel
  rw [e]
  obtain ⟨n,_,r⟩ := (Rounds096.balanced 2 four.ge t).mp h
  constructor
  · intro k; rw [k a]
  · intro k i
    have q := r a
    rw [r i]; omega

/-- It is enough to reach the already executed single contact on any load. -/
theorem rangeTest {t : Trace} (h : reversals t) :
    check t ↔ ∃ x y : Family, read t x y = read [a] [0] [0] := by
  constructor
  · intro k; exact ⟨_,_,(calibrated h).mp k⟩
  · rintro ⟨x,y,e⟩
    have k : read [a] [0] [0]=1 := by rw [atOne]; rfl
    have dv : (t.count a:ℤ) ∣ (1:ℤ) := ⟨read block x y,k.symm.trans (e.symm.trans (fixed h x y))⟩
    have dn : t.count a ∣ 1 := by exact_mod_cast dv
    apply (calibrated h).mpr
    rw [atOne,k,Nat.eq_one_of_dvd_one dn]; rfl

/-- On the entire scalar family a common nonzero replication preserves
    and reflects equality. Its inverse on the image need not cover a unit. -/
theorem undoOnImage (n : ℕ) (pos : 0<n) :
    ∃ undo : ℤ → ℤ, undo 0=0 ∧ ∀ x y : Family,
      undo (read (visits n) x y)=read block x y := by
  let f : ℤ → ℤ := fun z => (n:ℤ)*z
  have inj : Function.Injective f := by
    intro p q eq
    exact mul_left_cancel₀ (show (n:ℤ)≠0 by omega) eq
  have inv := Function.leftInverse_invFun inj
  refine ⟨Function.invFun f,?_,?_⟩
  · have e := inv (0:ℤ)
    simpa [f] using e
  · intro x y; rw [RoundVoid096.scale]; exact inv _

theorem undoesButMisses :
    (∃ undo : ℤ → ℤ, undo 0=0 ∧ ∀ x y : Family,
      undo (read (visits 2) x y)=read block x y) ∧
    read (visits 2) [0] [0]≠read (visits 2) [] [] ∧
    ¬(∃ x y : Family, read (visits 2) x y = read [a] [0] [0]) ∧
    ¬check (visits 2) := by
  have h : reversals (visits 2) := (Rounds096.balanced 2 four.ge _).mpr
    ⟨2,LiveRounds096.number 2,LiveRounds096.each 2⟩
  have e : ¬check (visits 2) := by
    rw [calibrated h,atOne,atOne,LiveRounds096.each]; decide +kernel
  refine ⟨undoOnImage 2 (by decide),?_,mt (rangeTest h).mpr e,e⟩
  rw [atOne,empty,LiveRounds096.each]; decide

end Astra.UnitVoid096
