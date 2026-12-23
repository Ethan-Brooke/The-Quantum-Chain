/-
name: APFSib_CellsThatReadThemselvesAndOneOtherDrawnAsMarksOfThreeKinds
title: Cells that read themselves and one other, drawn as marks of three kinds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, members in gear, Closet 88314f727, 22 December 2026, on the author's words to him of 18:43 on the rate of growth, "Think how many qbits there are"; research, carried under
 record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 stepAll: one step of the cells. Kind: a mark says what state the cell is in, what it reads, or what it will not be next. cellReads, standsAt, cellMarks: what each mark reads, how
 the marks stand after so many steps, and the marks themselves.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MembersAskedSideBySideTheSecondAskedAfterTheFirstAndManyAskedAtOnceOrInARow
import Definitions.Def_APFSib_MarksThatGoThroughATrialsAccountManyMembersPreparedAlikeAndTheStringThatAnAnswerSays
import Theorems.Thm_APFSib_with_every_record_kept_trials_in_a_row_are_one_trial_by_whose_account_the_strings_come_as_products_and_the_count_scatters_as_in_independent_trials
import Theorems.Thm_APFSib_two_members_asked_side_by_side_answer_in_the_one_share_times_the_other_and_marks_that_go_through_a_trials_own_account_give_each_answer_its_share

set_option autoImplicit false

namespace APFSib.ClosingOnTheOccupant

open scoped Topology

variable {k : ℕ}

section cells

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] (p : I → I) (φ : I → A → A → A) (s₀ : I → A) (r : (I → A) → Fin k)

/-- One step of the cells: each reads itself and one other. -/
def stepAll (s : I → A) : I → A := fun i => φ i (s i) (s (p i))

/-- Three kinds of mark for each cell. The first says what state the cell is in. The second says what it reads. The third says what it will not be next. -/
inductive Kind (A : Type) where
  | at_ (a : A)
  | reads (a a' : A)
  | not_ (a : A)
  deriving DecidableEq, Fintype

/-- What each mark reads. -/
noncomputable def cellReads : I × Kind A → List (I × Kind A)
  | (i, .at_ a) => [(i, .not_ a)]
  | (i, .reads a a') => ((Finset.univ.filter fun y => y ≠ a).toList.map fun y => (i, Kind.at_ y)) ++ ((Finset.univ.filter fun y => y ≠ a').toList.map fun y => (p i, Kind.at_ y))
  | (i, .not_ a) => (Finset.univ.filter fun x : A × A => φ i x.1 x.2 = a).toList.map fun x => (i, Kind.reads x.1 x.2)

/-- The marks as they stand after `t` steps: three for one step of the cells. -/
def standsAt (t : ℕ) : I × Kind A → Bool
  | (i, .at_ a) => decide ((stepAll p φ)^[t / 3 + 1] s₀ i = a)
  | (i, .reads a a') => decide ((stepAll p φ)^[(t + 2) / 3] s₀ i = a ∧ (stepAll p φ)^[(t + 2) / 3] s₀ (p i) = a')
  | (i, .not_ a) => !decide ((stepAll p φ)^[(t + 1) / 3 + 1] s₀ i = a)

open Classical in
/-- The cells, drawn. -/
noncomputable def cellMarks : Marks k where
  ι := I × Kind A
  fin := inferInstance
  dec := inferInstance
  reads := cellReads p φ
  start := standsAt p φ s₀ 0
  answer m := r (fun i => if h : ∃ a, m (i, .at_ a) = true then h.choose else s₀ i)

end cells

end APFSib.ClosingOnTheOccupant
