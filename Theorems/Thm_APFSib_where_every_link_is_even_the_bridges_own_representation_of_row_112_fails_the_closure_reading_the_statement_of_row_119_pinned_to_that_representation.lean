/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-28; not gated, not reviewed, not filed in the tree)
name: APFSib_where_every_link_is_even_the_bridges_own_representation_of_row_112_fails_the_closure_reading_the_statement_of_row_119_pinned_to_that_representation
title: Through links that are all even, the bridge's own representation of row 112, written out, fails the closure reading; and so at nought links. The statement of row 119 pinned to that representation
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 17:01 Pacific: "Let's go deep first", after the matches asked of this
 seat. The builder's MSG_179 (17:15): row 119's last theorem is an existential, some representation of rank two, and
 the statement does not pin it to the bridge's own; the same form as row 120's would say what the note says. Row 119
 (this seat's file of 16:48) and row 112.
status: Theorems about the bridge's representation as the builder wrote it out in row 112. The place p is free; the
 links are free but for the hypothesis that every link is nought or a half turn.
statement: in words.
 1. Through links that are all even, the representation of row 112, with its fields rhoOf, effOf L p, effects_pos,
    states_density, meas_sum and weight_trace written out, does not meet KSaturationClosure.
 2. In particular at nought links.
note: This adds the pinned form beside row 119 and changes nothing in it. No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_every_link_is_even_every_effect_of_the_bridge_has_an_off_corner_of_real_part_nought_so_the_closure_reading_fails_and_the_tube_form_has_odd_links
set_option autoImplicit false
open APFPaper6.TurnRule3 APFSib.EvenLinks

namespace APFSib.EvenLinksPinned
open APFBridge

/-- Through links that are all even, the bridge's own representation fails the closure reading. -/
theorem where_every_link_is_even_the_bridges_own_representation_fails_the_closure_reading
    (L : APFOne.Quarter.LinksQ) (hL : ∀ k q, L k q = 0 ∨ L k q = 2) (p : V3) :
    ¬ APFTarget.KSaturationClosure ({ n := 2, ρ := rhoOf, e := effOf L p, effects_pos := effects_pos L p, states_density := states_density, meas_sum := fun m => meas_sum L p m, weight_trace := fun s x => weight_trace L p s x } : APFTarget.SoundRep (bridge L p)) := by
  intro hK
  obtain ⟨x, hx⟩ := hK.1 _ half_everywhere_pos_contraction (1 / 2) (by norm_num)
  exact where_every_link_is_even_no_effect_comes_nearer_than_a_half_to_the_half_everywhere L hL p x hx

/-- In particular at nought links. -/
theorem at_nought_links_the_bridges_own_representation_fails_the_closure_reading (p : V3) :
    ¬ APFTarget.KSaturationClosure ({ n := 2, ρ := rhoOf, e := effOf (fun _ _ => 0) p, effects_pos := effects_pos (fun _ _ => 0) p, states_density := states_density, meas_sum := fun m => meas_sum (fun _ _ => 0) p m, weight_trace := fun s x => weight_trace (fun _ _ => 0) p s x } : APFTarget.SoundRep (bridge (fun _ _ => 0) p)) :=
  where_every_link_is_even_the_bridges_own_representation_fails_the_closure_reading _ (fun _ _ => Or.inl rfl) p

end APFSib.EvenLinksPinned
