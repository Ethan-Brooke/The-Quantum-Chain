/-
name: APFVoid_at_the_three_stops_of_one_prepared_word_the_whole_original_task_reads_the_same_so_no_decoder_of_the_task_gives_the_first_two_values
title: At the three stops of one prepared word the whole original task reads the same, so no decoder of the task gives the first two values
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems. One theorem, registered, is left out: it rests on a file that is not in the Closet. No other statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. allTasks: two rooms of one grid with their records drawn agree on every task of the original domain.
 2. cuts: on both original launches one prepared word has the three stops, each paid and booked, with one task profile.
 3. service: the keeper, and any number of the original services after, keep the task and the eighteen inner values.
 4. noTaskDecoder: so no reading of the task alone gives the values of the first two stops.
note: So the original task does not ask what is held at the three stops. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordAndTheRoomAtTheThreeStopsAndTheWholeTaskProfile
import Theorems.Thm_APFVoid_with_the_first_two_stops_given_an_exchange_blind_adding_reading_has_four_k_beside_the_product_at_the_third_and_of_four_headings_one_rival
import Theorems.Thm_APFSeeker_one_fixed_wire_before_the_copy_keeps_the_product_through_it_and_another_that_keeps_the_conjugate_passes_the_same_three_endings_and_every_renewal
import Definitions.Def_APFVoid_TheThreeStopsTheFourHeadingsAndTheReadingsThatAreRightAtTheFirstTwo
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService

set_option autoImplicit false

namespace Astra.DutyRooms316

open APFOne APFPaper1.Continuation LawsOfForm

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local)

open Seeker.Return (cls satisfies)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Astra.CommonRead316 Astra.HeldCross316 Astra.DutyTrace316

open Astra.Launch316 Astra.SumKeeper316 Astra.SumDetector316

theorem allTasks {C : NNReal} {hr : Respects C} {s t : Room}
    (grid : s.1 = t.1) (left : drawn s) (right : drawn t) : profile C hr s = profile C hr t := by
  have eq (d : Dist gTwo) : d.val s = d.val t := by
    rcases d with ⟨d,⟨v,rfl⟩ | ⟨i,rfl⟩⟩
    · exact congrArg (APFPaper6.TiedGrid.readSide gTwo.1 v) grid
    · change (value (s.2.1 i) || _) = (value (t.2.1 i) || _)
      rw [left i,right i]; rfl
  funext q
  exact eq (Retarget.tasks C hr gTwo q)

theorem cuts (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (realInput side)
    ∃ (w : Local) (s : Room), ∀ j : Fin 3,
      paid C hr x (word w j) (room s j) ∧ booked (room s j) ∧
      (room s j).1 = (afterService89 named83).1 ∧ CommonRead316.signs (room s j) = cut j ∧
      profile C hr (room s j) = profile C hr s := by
  intro x
  let t : ℤ := if side then -1 else 1
  have opening : paid C hr x serveThenSettle89 (afterService89 named83) := (launch C hc hr t 0 (-t) 0).2
  obtain ⟨w,s,p,g,l,r,_⟩ := sixteen opening west.1 west.2
  have a : CommonRead316.signs s = west := Prod.ext l r
  obtain ⟨q,h,b⟩ := atCut p (some false)
  obtain ⟨v,f,c⟩ := atCut q (some true)
  refine ⟨w,s,fun j => ?_⟩
  have main : paid C hr x (word w j) (room s j) ∧ (room s j).1 = s.1 ∧
      CommonRead316.signs (room s j) = cut j := by
    fin_cases j
    · exact ⟨p,rfl,a⟩
    · exact ⟨q,h,b.trans (congrArg (move false) a)⟩
    · exact ⟨v,f.trans h,c.trans (congrArg (move true) (b.trans (congrArg (move false) a)))⟩
  have named := main.2.1.trans g
  exact ⟨main.1,by unfold booked; rw [named]; exact originalBook,named,main.2.2,
    allTasks main.2.1 main.1.2.2.1.2.1 p.2.2.1.2.1⟩

/-- The actual registered keeper preserves the current observable values.
    Every positive finite number of subsequent registered services also keeps
    all eighteen incoming interior answers and the entire original task. -/
theorem service {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (hc : 1 ≤ C) (p : paid C hr x w s) (g : Renewal319.namedGrid s) (n : ℕ) :
    Seeker.Persistence307.paid C hr x (w.append (pKeepTwo site).val.2) (Seeker.Repeat098.end98 0 s.2) ∧
    (∀ j : Fin 18, (Seeker.Repeat098.end98 0 s.2).2.2 j = s.2.2 j) ∧
    ∃ z : Room, Executes step (Seeker.Repeat098.repeatWord98 n) s z ∧
      Seeker.Persistence307.paid C hr x (w.append (Seeker.Repeat098.repeatWord98 n)) z ∧
      ∀ j : Fin 18, value (z.2.2 j) = value (s.2.2 j) := by
  obtain ⟨keep,vals⟩ := Renewal319.keep p g
  obtain ⟨z,run,active,_,cells⟩ := Renewal319.renew hc p g n
  exact ⟨keep,vals,z,run,active,cells⟩

/-- No single decoder of the entire original task domain has even the two
    different calibrated values at entry and after A on this launch. -/
theorem noTaskDecoder {C : NNReal} {hr : Respects C} {s : Room}
    (same : ∀ j : Fin 3, profile C hr (room s j) = profile C hr s) :
    ¬ ∃ read : (SignRequirement.Task C hr → Bool) → GaussianInt,
      read (profile C hr (room s 0)) = headings 0 ∧ read (profile C hr (room s 1)) = headings 1 := by
  rintro ⟨read,h,m⟩
  exact (show headings 0 ≠ headings 1 from by decide)
    (h.symm.trans ((congrArg read ((same 0).trans (same 1).symm)).trans m))

end Astra.DutyRooms316
