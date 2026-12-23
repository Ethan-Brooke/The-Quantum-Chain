/-
name: APFVoid_Any_yes_or_no_of_the_eighteen_inner_marks_and_any_change_of_them_is_one_original_wire_and_one_listed_read_at_the_three_original_keys
title: Any yes or no of the eighteen inner marks and any change of them is one original wire and one listed read at the three original keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 mux, treeReads, reads, law, writes, fee: by cases on the marks, one at a time.
note: The wire can be large. What is paid is the keys.  The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireForAnyQuestionOfTheInnerMarksAndAnyChangeOfThem
import Theorems.Thm_APFVoid_For_any_two_finite_lists_set_side_by_side_a_rule_that_lets_only_neighbours_meet_and_change_places_always_ends_and_by_then_each_of_the_one_has_met_each_of_the_other_once
import Definitions.Def_APFVoid_TwoListsInOneLineAndThePairsStillToMeet

set_option autoImplicit false

noncomputable section

namespace Astra.NativeGuard096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W)

open OccupiedFlight (charge)

open HeldPortGate (acted)

open PortGate093 (literal flag)

theorem mux (s : Room) (e a b : Expr) :
    flag (choose e a b) s = if flag e s then flag a s else flag b s := by
  change (!(!flag e s || !flag a s) || !(!!flag e s || !flag b s)) = _
  cases flag e s <;> cases flag a s <;> cases flag b s <;> rfl

theorem treeReads (f : Data → Bool) (s : Room) (l : List (Fin 18)) (u : Data)
    (h : ∀ i, i ∉ l → u i=data s i) : flag (tree f l u) s=f (data s) := by
  induction l generalizing u with
  | nil =>
    have eq : u=data s := funext fun i => h i (by simp)
    rw [eq,tree]
    cases f (data s) <;> rfl
  | cons i is ih =>
    have bit : flag (.var (2+i.val)) s = data s i := by fin_cases i <;> rfl
    rw [tree,mux,bit]
    have same : flag (tree f is (Function.update u i (data s i))) s=f (data s) := by
      apply ih
      intro j hj
      by_cases e : j=i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne e]; exact h _ (by simp [hj,e])
    cases hx : data s i <;> rw [hx] at same <;> exact same

theorem reads (f : Data → Bool) (s : Room) : flag (formula f) s = f (data s) :=
  treeReads _ _ _ _ (by intro j hj; simp at hj)

theorem law (test : Data → Bool) (F : Data → Data) (s z : Room) :
    Executes step (ask test F) s z ↔ test (data s)=true ∧ z=output test F s := by
  rw [← reads test s]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨yes,rfl⟩,rfl⟩; exact ⟨yes,rfl⟩
  · rintro ⟨yes,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨yes,rfl⟩,rfl⟩

theorem writes (test : Data → Bool) (F : Data → Data) (s : Room) :
    data (output test F s)=F (data s) ∧ (output test F s).1=s.1 :=
  ⟨funext fun j => reads (fun v => F v j) s,rfl⟩

theorem fee (test : Data → Bool) (F : Data → Data) : charge (ask test F) ⊆ keys := by
  change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (wire test F))) ∪
      ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Seeker.Dispatch.wireCost _)
  intro k h; obtain ⟨a,ha,_⟩ := Finset.mem_map.mp h; exact (Finset.notMem_empty a ha).elim

end Astra.NativeGuard096
