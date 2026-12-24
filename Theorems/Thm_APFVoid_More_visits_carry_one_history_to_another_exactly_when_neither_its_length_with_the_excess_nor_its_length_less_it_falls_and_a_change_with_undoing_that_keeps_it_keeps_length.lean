/-
name: APFVoid_More_visits_carry_one_history_to_another_exactly_when_neither_its_length_with_the_excess_nor_its_length_less_it_falls_and_a_change_with_undoing_that_keeps_it_keeps_length
title: More visits carry one history to another exactly when neither its length with the excess nor its length less it falls, and a change with undoing that keeps it keeps length
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 original, paid, cone, both, back, longer, transit, derives, laws, lower, width, reflect.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneHistoryCarriedToAnotherByMoreVisitsAndAChangeOfHistoriesThatFollowsIt
import Theorems.Thm_APFVoid_Moving_an_unrecorded_cut_in_one_history_of_visits_leaves_the_same_word_and_so_every_paid_test_alike_and_a_relabelling_of_whole_readings_done_to_each_part_need_not
import Definitions.Def_APFVoid_TheClassOfAWordUnderEveryPaidContinuationOfItsWholeHistoryAndAHistoryCutInTwo

set_option autoImplicit false

noncomputable section

namespace Astra.Reach047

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

theorem original (p q : Tape) :
    can p q ↔ ∃ t : Tape, point 2 (((play p).append (suffix t)).append finish)=atEnd q := by
  simp only [can,atEnd,done,Divide047.write]

theorem paid (p t : Tape) :
    Seeker.Persistence307.paid 1 Reopen096.hr source
      (((play p).append (suffix t)).append finish) (finalRoom ((t++p).map cell)) := by
  rw [←Divide047.write]; exact Lone096.paid _

theorem cone (p q : Tape) : can p q ↔
    (p.length:ℤ) + val p ≤ (q.length:ℤ) + val q ∧
    (p.length:ℤ) - val p ≤ (q.length:ℤ) - val q := by
  constructor
  · rintro ⟨t,h⟩
    rw [equal,List.length_append,together] at h
    have b := bound t
    omega
  · intro h
    have a := shown (q.length-p.length) (val q-val p) (by omega) (by omega)
    refine ⟨form (q.length-p.length) (val q-val p),(equal _ _).mpr ⟨?_,?_⟩⟩
    · rw [List.length_append,a.1];omega
    · rw [together,a.2];omega

theorem both (p q : Tape) : can p q ∧ can q p ↔ atEnd p=atEnd q := by
  rw [cone,cone,equal];omega

theorem back {p q : Tape} (e : atEnd p=atEnd q) : can p q :=
  ((both p q).mpr e).1

theorem longer {p q : Tape} (s : can p q) (n : atEnd p≠atEnd q) :
    p.length < q.length := by rw [cone] at s;rw [ne_eq,equal] at n;omega

theorem transit {p q r : Tape} (a : can p q) (b : can q r) : can p r := by
  rw [cone] at *;omega

theorem derives {F} (b : respects F) (k : follows F) : along F := by
  rintro p q ⟨t,e⟩
  have j : can (F p) (F (t++p)) := by
    clear e
    induction t with
    | nil => exact back rfl
    | cons i t ih => exact transit ih (k (t++p) i)
  exact transit j (back (b _ _ e))

theorem laws {F} (h : along F) : respects F ∧ follows F := by
  constructor
  · intro p q e
    exact (both _ _).mp ⟨h p q (back e),h q p (back e.symm)⟩
  · intro p i
    exact h _ _ ⟨[i],rfl⟩

theorem lower {F G} (h : along F) (k : along G) (u : inverse F G)
    (p : Tape) : p.length≤(F p).length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons i p ih =>
    have a := (laws h).2 p i
    have n : atEnd (F p)≠atEnd (F (i::p)) := by
      intro e
      have r := (laws k).1 _ _ e
      rw [u,u,equal,List.length_cons] at r;omega
    rw [List.length_cons]
    exact Nat.le_trans (Nat.succ_le_succ ih) (longer a n)

theorem width {F G} (h : along F) (k : along G) (u : inverse F G) (v : inverse G F)
    (p : Tape) : (F p).length=p.length := by
  have l := lower k h v (F p)
  rw [((equal _ _).mp (u p)).1] at l
  exact Nat.le_antisymm l (lower h k u p)

theorem reflect {F G} (h : along F) (k : along G) (u : inverse F G)
    (p q : Tape) : can (F p) (F q) ↔ can p q := by
  refine ⟨fun e => ?_,h p q⟩
  exact transit (back (u p).symm) (transit (k _ _ e) (back (u q)))

end Astra.Reach047
