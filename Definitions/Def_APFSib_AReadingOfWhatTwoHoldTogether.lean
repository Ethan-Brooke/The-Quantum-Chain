/-
name: APFSib_AReadingOfWhatTwoHoldTogether
title: A reading of what two hold together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what two hold together (Closet sib/Research/What_two_hold_together_2026-12-23), 23 December 2026, 14:09, message 673. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: OfWhatTheyHoldTogether, Sums. Of the rings that both own, all of them at once and in any way at all. And marks side by side that add.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhoseRingItIs
import Theorems.Thm_APFSib_If_each_ring_is_the_ones_or_the_others_or_both_of_theirs_or_nobodys_and_that_does_not_change_and_what_is_read_of_each_adds_and_cancels_then_P10s_two_sentences_follow

set_option autoImplicit false

namespace APFSib.HoldTogether

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.WhoseRing APFAuditor.Paths300

variable {G : Type}

variable {V₀ V₁ : Type}

/-- What is read of one of the one's with one of the other's, after any run of steps, is read of the rings that they hold together: all of
them at once, in any way at all. -/
def OfWhatTheyHoldTogether (J : Family V₀ → Family V₁ → G) : Prop :=
  ∀ k l, ∃ (n : ℕ) (z : Fin n → Hist → Stand) (read : (Fin n → Stand) → G), (∀ i, Whose true true (z i)) ∧
    ∀ h, read (fun i => z i h) = J {(k, (pos h).1)} {(l, (pos h).2)}

variable [AddCommGroup G]

/-- marks side by side add, and that is all -/
def Sums {W : Type} (F : Family W → G) : Prop := ∀ s t, F (s + t) = F s + F t

variable [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]

end APFSib.HoldTogether
