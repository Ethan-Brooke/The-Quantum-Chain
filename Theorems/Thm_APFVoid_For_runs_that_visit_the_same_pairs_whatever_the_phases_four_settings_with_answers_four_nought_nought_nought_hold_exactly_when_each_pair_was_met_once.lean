/-
name: APFVoid_For_runs_that_visit_the_same_pairs_whatever_the_phases_four_settings_with_answers_four_nought_nought_nought_hold_exactly_when_each_pair_was_met_once
title: For runs that visit the same pairs whatever the phases four settings with answers four nought nought nought hold exactly when each pair was met once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 paid, head, anyTrace, table, exactTest, actual, missing: the first three settings alone let the diagonal pass twice.
note: The restriction on the visits is a premise, and nothing makes one run these tests. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AListOfVisitsToTheFourPairsAndTheFourSettings
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign

set_option autoImplicit false

noncomputable section

namespace Astra.FourChecks096

open APFPaper1.Continuation APFOne

open TwoInputs096 (Phase Pair answer)

open JointFlight096 (Slot route)

open JointReading096 (measured unit)

open EmissionMultiplicity (source)

open Banks096 (onBoth)

theorem paid (C : NNReal) (t : Trace) (p : Prepare) :
    InClass C gTwo source ⟨gTwo,route (slots t p)⟩ ↔ 3≤cap C gTwo :=
  JointFlight096.price _ _

variable (C : NNReal) (ok : 4≤cap C gTwo)

include ok

theorem head (i : Site) (t : Trace) (p : Prepare) :
    shot C (i::t) p = answer (p i) + shot C t p := by
  rw [shot,shot,JointReading096.decoded C ok,JointReading096.decoded C ok]
  simp [slots,unit]

/-- Even a single live visit, or a repeated visit, changes sign under
    common motion. The test by itself cannot count the contacts. -/
theorem anyTrace (t : Trace) (p : Prepare) :
    shot C t (fun i => onBoth (p i)) = -shot C t p := by
  induction t with
  | nil => rw [shot,shot,JointReading096.decoded C ok,JointReading096.decoded C ok]; simp [slots]
  | cons i t ih =>
    rw [head C ok,head C ok,ih]
    have h : answer (onBoth (p i))= -answer (p i) := (TwoInputs096.turns _ _).2.1
    rw [h]; ring

/-- Inversion of four evaluations on the same trace. The counts occur in
    the proof only. No encounter obligation or additivity axiom is used. -/
theorem table (t : Trace) :
    let A : ℤ := t.count a
    let B : ℤ := t.count b
    let D : ℤ := t.count c
    let E : ℤ := t.count d
    mark C t a=A+B+D+E ∧ mark C t b=A-B+D-E ∧
    mark C t c=A+B-D-E ∧ mark C t d=A-B-D+E := by
  induction t with
  | nil =>
    simp [mark,shot,JointReading096.decoded C ok,slots]
  | cons i t ih =>
    have delta :
        answer (reverseAt a i)=1 ∧
        answer (reverseAt b i)=(if i.2 then -1 else 1) ∧
        answer (reverseAt c i)=(if i.1 then -1 else 1) ∧
        answer (reverseAt d i)=(if i.1=i.2 then 1 else -1) := by
      rcases i with ⟨x,y⟩; cases x <;> cases y <;> decide +kernel
    simp only [mark] at ih ⊢
    simp only [head C ok,delta.1,delta.2.1,delta.2.2.1,delta.2.2.2]
    rcases i with ⟨x,y⟩
    cases x <;> cases y <;> simp [a,b,c,d] at ih ⊢ <;> omega

theorem exactTest (t : Trace) : passes C t ↔ allOnce t := by
  have h := table C ok t
  have eq : allOnce t ↔ t.count a=1 ∧ t.count b=1 ∧ t.count c=1 ∧ t.count d=1 := by
    constructor
    · intro k; exact ⟨k _,k _,k _,k _⟩
    · rintro ⟨w,x,y,z⟩ ⟨u,v⟩
      cases u <;> cases v
      · exact w
      · exact x
      · exact y
      · exact z
  rw [eq,passes]
  constructor <;> intro k <;> omega

theorem actual :
    Once096.reading [0,0] [0,0] C=4 ∧ Once096.reading [0,0] [0,2] C=0 ∧
    Once096.reading [0,2] [0,0] C=0 ∧ Once096.reading [0,2] [0,2] C=0 := by
  have f := ContactTests096.fourLikes C ok 0 0
  rw [TwoInputs096.calibration.1,mul_one] at f
  have g := ContactTests096.cancel C ok 0 [0,0] (by simp)
  exact ⟨f,g.2.1,g.1,(ContactTests096.cancel C ok 0 [0,2] (by simp)).1⟩

/-- A control with two repeated diagonal pairs passes the two
    one-sided cancellations and the equal-load reading. -/
theorem missing :
    mark C [a,a,d,d] a=4 ∧ mark C [a,a,d,d] b=0 ∧
    mark C [a,a,d,d] c=0 ∧ mark C [a,a,d,d] d=4 := by
  have h := table C ok [a,a,d,d]
  simpa [a,b,c,d] using h

end Astra.FourChecks096
