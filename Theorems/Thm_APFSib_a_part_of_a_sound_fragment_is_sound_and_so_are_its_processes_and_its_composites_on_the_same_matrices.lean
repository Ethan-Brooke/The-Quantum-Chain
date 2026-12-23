/-
name: APFSib_a_part_of_a_sound_fragment_is_sound_and_so_are_its_processes_and_its_composites_on_the_same_matrices
title: A part of a sound fragment is sound, and so are its processes and its composites, on the same matrices
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one occupant and every finite protocol on its contexts, Closet 4c8c72e70, 23 December 2026, on the author's words to him of 09:58 and 10:05; research, carried under record 196. Definitions are placed
 apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_part_of_a_sound_fragment_is_sound: items (i) to (iv) pass to every part.
 2. the_processes_of_a_part: item (vi) passes to processes of the part that act as processes of the whole do.
note:  K1 to K5 do not pass to a part. Only the conclusions do. No chance is claimed: item (iv) is a share of whole bills, as in record 259. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_APartOfAFragmentAndTheMatricesItTakesFromTheWhole

set_option autoImplicit false

namespace APFSib.PartOfAFragment

open APFTarget

theorem a_part_of_a_sound_fragment_is_sound {P F : Fragment} (i : PartOf P F) (h : SoundTarget F) : SoundTarget P :=
  h.map (soundOfPart i)

/-- **2. Item (vi) passes too:** processes of the part that act as processes of the whole. -/
theorem the_processes_of_a_part {P F : Fragment} (i : PartOf P F) (R : SoundRep F) (A : Processes P) (B : Processes F)
    (pr : A.Pr → B.Pr) (same : ∀ p s, i.st (A.act p s) = B.act (pr p) (i.st s)) (h : ProcessRep R B) :
    ProcessRep (soundOfPart i R) A := fun p => by
  obtain ⟨r, K, one, k⟩ := h (pr p)
  exact ⟨r, K, one, fun s => by
    show R.ρ (i.st (A.act p s)) = _
    rw [same]; exact k _⟩

end APFSib.PartOfAFragment
