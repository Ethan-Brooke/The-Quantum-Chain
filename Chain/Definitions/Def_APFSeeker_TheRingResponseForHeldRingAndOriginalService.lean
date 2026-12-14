/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 138
name: APFSeeker_TheRingResponseForHeldRingAndOriginalService
title: Ring response in the held ring and original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 138, RingResponse138.lean and its original source and build records.
statement: Defines ring response data for held ring and original service, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_original_settled_service_realizes_the_counted_quarter_turn_for_three_addresses
import Theorems.Thm_APFOccupant_on_n_rings_every_run_of_ring_knocks_and_ring_exchanges_has_one_ring_per_column_so_none_puts_a_number_held_on_one_ring_onto_two

set_option autoImplicit false

namespace Seeker.RingResponse138

open APFOccupant.RingWords APFOccupant.AnyRings APFOccupant.RingWordsSpread Matrix

open APFPaper5.K1.SideAndRing (held)

open Seeker.Domain089 (context89 family89 afterService89)

open Seeker.Pair083 (named83)

noncomputable abbrev reading (m : Seeker.Contact.Memory) : Fin 2 → ℂ :=
  toCN (numN (tallyN (family89 m)))

noncomputable def relay : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, -Complex.I]

noncomputable def ports (q : APFPaper6.TurnRule3.Num4) : Fin 2 → ℂ :=
  ![(q.r : ℂ) + Complex.I * q.x, (q.y : ℂ) + Complex.I * q.z]

end Seeker.RingResponse138
