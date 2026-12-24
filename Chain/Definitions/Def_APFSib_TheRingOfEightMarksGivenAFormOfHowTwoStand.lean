/-
name: APFSib_TheRingOfEightMarksGivenAFormOfHowTwoStand
title: The ring of eight marks given a form of how two stand
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 put together (Closet sib/Research/P10_put_together_2026-12-23), 23 December 2026, 12:38, on the author's words to him of 12:26, "Ok, can we put this all together and then derive the missing pieces?"; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Marks, outs: the eight marks as they rest, and the two outputs. AtThePlace: the ring settled, and turned as the calculus says when the form is crossed. on, restAt: as many quarters on as both have gone, and the rest with given outputs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFCalculus_the_calculus_of_the_inputs_in_seven_lines_from_the_Laws_of_Form_definitions_alone_and_no_reading_it_keeps_counts_marks_or_tells_which_was_drawn_first
import Definitions.Def_APFCalculus_ARowOfMarksTheRingOfEightMarksAndItsTurnWhenWhatItIsGivenIsCrossed
import Definitions.Def_APFSib_ARingBetweenTwoWhatItIsGivenAndWhatIsReadOfTheFamilyOfEach
import Theorems.Thm_APFSib_if_a_ring_between_two_goes_one_quarter_on_or_stays_at_a_step_of_either_and_what_is_read_adds_in_each_then_it_is_read_off_the_pairs_of_their_two_numbers_and_turns_alike

set_option autoImplicit false

namespace APFSib.TheCalculussRing

open APFSib.Proposition APFSib.PutTogether APFCalculus LawsOfForm

/-- the eight marks as they rest -/
abbrev Marks := Fin 8 → Bool

/-- the ring's two outputs: its third mark and its seventh -/
def outs (s : Marks) : Stand := (s 2, s 6)

/-- The ring at the place, given the form `f` of how the two stand: it is settled, it stays while the form is not crossed, and it turns
as the calculus says when a step of either crosses it. -/
structure AtThePlace (f : Stand → Stand → Bool) (r : Stand → Stand → Marks) : Prop where
  settled : ∀ x y, eightStep (f x y) (r x y) = r x y
  one : ∀ x y, r (knock x) y = if f (knock x) y = f x y then r x y else (turn (f x y, r x y)).2
  other : ∀ x y, r x (knock y) = if f x (knock y) = f x y then r x y else (turn (f x y, r x y)).2

/-- as many quarters on as the one has gone and the other has gone -/
def on : Stand → Stand → Stand
  | (false, false), y => y
  | (true, false), y => knock y
  | (true, true), y => knock (knock y)
  | (false, true), y => knock (knock (knock y))

/-- the rest with those outputs -/
def restAt (q : Stand) : Marks := ring (!q.1 && q.2) (!q.1 && !q.2) q.1 (!q.1) (q.1 && !q.2) (q.1 && q.2) q.2 (!q.2)

end APFSib.TheCalculussRing
