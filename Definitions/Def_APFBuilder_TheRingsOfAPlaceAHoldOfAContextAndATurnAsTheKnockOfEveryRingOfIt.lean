/-
name: APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
title: The rings of a place, a hold of a context, and a turn as the knock of every ring of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, the ring between two from the sentences on a hold and on the raw form (Closet builder/651), 23 December 2026, 15:20. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: Rings, OfItsOwnRings, quarter, turnAs, turn, run, Holds, back, apart, DoesNotShow. And runs of holds of one context.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AReadingOfWhatTwoHoldTogether
import Theorems.Thm_APFSib_If_what_two_hold_together_is_only_the_rings_that_both_own_a_turn_of_either_is_one_and_the_same_turn_for_any_reader_and_with_what_is_read_adding_P10s_two_sentences_follow

set_option autoImplicit false

namespace APFBuilder.TheCommonKnock651

open APFSib.TheCalculussRing APFSib.PutTogether APFSib.Proposition APFSib.WhoseRing APFAuditor.Paths300

variable {ι : Type}

/-- how every ring at a place stands -/
abbrev Rings (ι : Type) := ι → Stand

/-- **(h):** what a hold of a context rearranges is rings of that context. `K` says which rings are in it. -/
def OfItsOwnRings (K : ι → Bool) (g : Rings ι → Rings ι) : Prop := ∀ q r, K r = false → g q r = q r

/-- **(o):** a quarter turn, for an occupant that reads its two outputs one way round or the other -/
def quarter (way : Bool) (s : Stand) : Stand := if way then knock s else knock (knock (knock s))

/-- **(t):** a turn of an occupant takes every ring of its context a quarter on, at once -/
def turnAs (way : Bool) (K : ι → Bool) (q : Rings ι) : Rings ι := fun r => if K r then quarter way (q r) else q r

/-- a turn, with the one orientation -/
def turn (K : ι → Bool) : Rings ι → Rings ι := turnAs true K

/-- a run of turns of either of two -/
def run (mine yours : ι → Bool) (q : Rings ι) : Hist → Rings ι
  | [] => q
  | true :: h => turn mine (run mine yours q h)
  | false :: h => turn yours (run mine yours q h)

/-- any run of holds of one context -/
inductive Holds (K : ι → Bool) : Rings ι → Rings ι → Prop
  | nothing (q : Rings ι) : Holds K q q
  | more {q p : Rings ι} (g : Rings ι → Rings ι) (h : OfItsOwnRings K g) (t : Holds K q p) : Holds K q (g p)

/-- as many quarters back as `s` is on -/
def back (s : Stand) : Stand := if on s s = rest then s else knock (knock s)

/-- how the one ring stands to the other -/
def apart (p s : Stand) : Stand := on p (back s)

/-- `g` does not show in how the rings of `K` stand to one another -/
def DoesNotShow (g : Rings ι → Rings ι) (K : ι → Bool) : Prop := ∀ (q : Rings ι) (r s : ι), K r = true → K s = true → apart (g q r) (g q s) = apart (q r) (q s)

end APFBuilder.TheCommonKnock651
