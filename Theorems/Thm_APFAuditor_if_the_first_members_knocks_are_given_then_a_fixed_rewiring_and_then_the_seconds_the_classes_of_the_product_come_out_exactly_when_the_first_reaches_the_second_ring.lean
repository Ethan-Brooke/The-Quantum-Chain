/-
name: APFAuditor_if_the_first_members_knocks_are_given_then_a_fixed_rewiring_and_then_the_seconds_the_classes_of_the_product_come_out_exactly_when_the_first_reaches_the_second_ring
title: If the first member's knocks are given, then a fixed rewiring, and then the second's, the classes of the product come out exactly when the first reaches the second ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For a reversible change that respects the common knock, and whose first output on each ring comes from one ring.
 1. determine, oneSource: each ring of the output is a turned copy of one ring of the input.
 2. midForm, routed: put between the two blocks, it gives the classes of the product exactly when it carries the first ring to the second.
 3. late: put after both blocks, no reversible change gives them.
note: So the order matters: early, a crossing makes the sum; late, it keeps all sixteen pairs. That the first's setting is so carried to the second is a premise. P10 is not derived and stays counted, once. The room is the original two-ring room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AFixedRewiringPutBetweenTheTwoMembersKnocks
import Theorems.Thm_APFAuditor_on_both_original_launches_the_three_forms_of_the_test_agree_every_receiver_gives_one_service_at_one_price_and_the_controls_fall_where_they_should
import Definitions.Def_APFAuditor_TheThreeFormsOfTheTestTogetherWithTheControls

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

theorem determine (a b : Signs) (e : a.1 = b.1) (f : (spin a).1 = (spin b).1) :
    a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> first | rfl | contradiction

theorem oneSource (g : Pattern → Signs) (e : ∀ a, g (common a) = spin (g a))
    (h : fromOne g) :
    (∀ a : Pattern, g a = advance a.1 (g rest)) ∨
    (∀ a : Pattern, g a = advance a.2 (g rest)) := by
  have d (z : Signs) : g (z,z) = advance z (g rest) := by
    have it (n : ℕ) : g (spin^[n] base,spin^[n] base) = spin^[n] (g rest) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
        exact e (spin^[n] base,spin^[n] base)
    have a := it (Six335.count z)
    rw [Feed335.place] at a
    exact a
  rcases h with h|h
  · left
    intro a
    rw [← d]
    apply determine _ _ (h a)
    rw [← e,← e]
    exact h (common a)
  · right
    intro a
    rw [← d]
    apply determine _ _ (h a)
    rw [← e,← e]
    exact h (common a)

theorem offset (a : Pattern) (z : Signs) :
    advance a.2 (advance a.1 z) = advance (phase a) z := by
  rcases a with ⟨⟨i,j⟩,k,l⟩
  rcases z with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

theorem cancelOffset (a b z : Signs) :
    advance a z = advance b z ↔ a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases z with ⟨m,n⟩
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> decide

theorem midForm (H : Receiver) (h : routing H) (t : crosses H) (a : Pattern) :
    mid H a = ((H rest).1,advance (phase a) (H rest).2) := by
  obtain ⟨i,c,l,r⟩ := h
  have d := oneSource (fun b => (H b).2) (fun b => congrArg Prod.snd (c b)) r
  have e := oneSource (fun b => (H b).1) (fun b => congrArg Prod.fst (c b)) l
  rcases d with d|d
  · rcases e with e|e
    · have bad : H (base,Cycle326.one) = H rest :=
        Prod.ext (e _) (d _)
      exact ((by decide : (base,Cycle326.one) ≠ rest) (i bad)).elim
    · exact Prod.ext (e (a.1,base)) ((congrArg (advance a.2) (d (a.1,base))).trans (offset a _))
  · exact (t (d (Cycle326.one,base))).elim

theorem routed (H : Receiver) (h : routing H) : exactPairs (mid H) ↔ crosses H := by
  constructor
  · intro p f
    have e := (p (Cycle326.one,base) (base,Cycle326.one)).mpr (by decide)
    have z : (H rest).2 = spin (H rest).2 := f.symm.trans (congrArg Prod.snd e)
    exact ((cancelOffset base Cycle326.one (H rest).2).mp z |> (by decide : base ≠ Cycle326.one))
  · intro t a b
    rw [midForm H h t,midForm H h t,← viaPhase]
    exact ⟨fun e => (cancelOffset _ _ _).mp (congrArg Prod.snd e),
      fun e => congrArg (fun k => ((H rest).1, advance k (H rest).2)) e⟩

theorem late (H : Receiver) (h : Function.Injective H) : ¬ exactPairs H := by
  intro e
  exact (by decide : (Cycle326.one,base) ≠ (base,Cycle326.one))
    (h ((e _ _).mpr (by decide)))

end Seeker.Audit237
