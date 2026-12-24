/-
name: APFVoid_One_fixed_wire_copies_both_listed_marks_as_they_are_and_may_still_set_every_inner_mark_and_since_neither_side_can_ever_change_under_it_nothing_is_paid
title: One fixed wire copies both listed marks as they are and may still set every inner mark, and since neither side can ever change under it nothing is paid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 literal, valueAt, side, free, set, reset: where both listed marks read marked the inner marks are set, and otherwise they are left.
note: So the listed marks do not protect the inner ones in this room. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireThatKeepsBothListedMarksAndSetsTheInnerOnes
import Theorems.Thm_APFVoid_A_run_that_makes_only_the_first_of_the_four_meetings_and_is_then_cleared_gives_a_sign_that_changes_at_every_common_turn_and_does_not_cancel_a_member_with_its_reverse
import Definitions.Def_APFVoid_ARunClearedAfterTheFirstMeeting

set_option autoImplicit false

noncomputable section

namespace Astra.Shield096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators runWire sideAt)

open OccupiedFlight (charge)

open Seeker.Dispatch (Room)

open EmissionMultiplicity (W kept)

open HeldPortGate (applyWire acted)

open NativeGuard096 (data choose mux)

open PortGate093 (flag)

theorem literal (e : Setting) (s : Room) :
    Executes step (run e) s (out e s) ∧ (out e s).1=s.1 ∧ (out e s).2.1=s.2.1 := by
  refine ⟨⟨_,⟨trivial,rfl⟩,rfl⟩,rfl,?_⟩
  funext i
  fin_cases i <;> rfl

theorem valueAt (e : Setting) (s : Room) (j : Fin 18) :
    data (out e s) j =
      if value (s.2.1 0) then
        (if value (s.2.1 1) then flag (e j) s else data s j)
      else data s j := by
  have raw : flag (.var (2+j.val)) s=data s j := by fin_cases j <;> rfl
  change flag (choose (.var 0) (choose (.var 1) (e j) (.var (2+j.val))) (.var (2+j.val))) s=_
  rw [mux,mux,raw]
  rfl

theorem side (e : Setting) (s : Room) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i (out e s).2 =
      sideAt twoModulators.dims twoModulators.content i s.2 := by
  have aux (i : Fin 2) (j : Fin 18) :
      (value ((out e s).2.1 i) || !data (out e s) j) =
        (value (s.2.1 i) || !data s j) := by
    rw [(literal _ _).2.2,valueAt]
    have left (a b x y : Bool) :
        (a || !(if a then (if b then x else y) else y)) = (a || !y) := by
      cases a <;> cases b <;> rfl
    have right (a b x y : Bool) :
        (b || !(if a then (if b then x else y) else y)) = (b || !y) := by
      cases a <;> cases b <;> rfl
    fin_cases i
    · exact left (value (s.2.1 0)) (value (s.2.1 1)) _ _
    · exact right (value (s.2.1 0)) (value (s.2.1 1)) _ _
  fin_cases i
  · exact aux 0 0
  · exact aux 1 9

theorem free (e : Setting) : charge (run e)=∅ := by
  classical
  let w := shield e
  have k : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators w) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i mem
    change i ∈ (Finset.univ.filter fun j : Fin 2 => twoModulators = twoModulators ∧
      ∃ h : j.val < 2, (⟨j.val,h⟩ : Fin 2) ∈ APFMark.Inside.canChangeSide twoModulators
        (runWire twoModulators.dims w)) at mem
    obtain ⟨_,hi,room,diff⟩ := (Finset.mem_filter.mp mem).2
    exact diff (side e (kept.1,room) i)
  change (APFMark.Words.keptFrag _ _ _ _).map (inrE gTwo) ∪ ∅ = ∅
  rw [k,Finset.map_empty,Finset.empty_union]

theorem set (s : Room) (h : ∀ i : Fin 2, value (s.2.1 i)=true) (e : Setting) (j : Fin 18) :
    data (out e s) j=flag (e j) s := by
  rw [valueAt]
  exact (if_pos (h 0)).trans (if_pos (h 1))

theorem reset (s : Room) (h : ∀ i : Fin 2, value (s.2.1 i)=true) :
    data (out clear s)=data kept := by
  funext j
  rw [set _ h]
  have k (u : Form) : APFMark.Inside.drawCell (1,17) s.2 (embed u)=u := by
    induction u <;> simp_all [APFMark.Inside.drawCell,embed]
  exact congrArg value (k _)

end Astra.Shield096
