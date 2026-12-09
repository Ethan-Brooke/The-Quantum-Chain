/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_K3s_named_hypothesis_gives_one_central_element_squaring_to_minus_one_and_holds_for_some_quarter_turn_just_when_the_map_is_faithful_and_the_algebra_has_one
title: K3's named hypothesis gives exactly one central element squaring to minus one, and holds for some quarter-turn just when the map is faithful and the algebra has one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's descent of 06:04 today and its converse of 06:29, both imported. Paper 5
 Supplement v7.33, as those two files cite it, read and not edited. The author's word is named in the page of
 2026-12-03 that carries this file.
status: PROVED as stated. For any rings. Nothing here is a world. The descent of 06:04 and its converse of 06:29, said on the named proposition.
statement: in words. If a quarter-turn on a faithful image is given, exactly one element of the algebra is sent
 to it, and that element is central and squares to minus one. And some element of the target is a quarter-turn
 on a faithful image just when the map is faithful and the algebra has a central element squaring to minus one.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_K3sHypothesisUnderTheCutAQuarterTurnOnAFaithfulImageAsOneNamedPropositionAndACentralSquareRootOfMinusOne
import Theorems.Thm_APFSib_the_descent_read_backwards_a_quarter_turn_keeps_a_faithful_image_just_when_it_lies_in_it_and_one_exists_just_when_the_algebra_has_a_central_element_squaring_to_minus_one

set_option autoImplicit false

namespace APFSib.K3CutThm

open APFSib.K3Cut

/-- A quarter-turn on a faithful image comes from exactly one element, which is central and squares to
minus one. -/
theorem the_named_hypothesis_gives_exactly_one_central_element_squaring_to_minus_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) (J : B) (h : QuarterTurnOnAFaithfulImage π J) :
    ∃ j : A, π j = J ∧ (∀ a : A, j * a = a * j) ∧ j * j = -1 ∧ ∀ j' : A, π j' = J → j' = j :=
  APFSib.Descent.the_quarter_turn_descends_to_exactly_one_central_element_that_squares_to_minus_one
    π h.1 J h.2.1 h.2.2.1 h.2.2.2

/-- Some element is a quarter-turn on a faithful image just when the map is faithful and the algebra has a
central element squaring to minus one. -/
theorem the_named_hypothesis_holds_for_some_quarter_turn_just_when_the_map_is_faithful_and_the_algebra_has_a_central_square_root_of_minus_one
    {A B : Type*} [Ring A] [Ring B] (π : A →+* B) :
    (∃ J : B, QuarterTurnOnAFaithfulImage π J) ↔
      Function.Injective π ∧ HasCentralSquareRootOfMinusOne A := by
  constructor
  · rintro ⟨J, hπ, hJ, hcomm, hclos⟩
    exact ⟨hπ,
      (APFSib.DescentBackwards.a_faithful_image_has_a_quarter_turn_that_commutes_with_it_and_keeps_it_just_when_the_algebra_has_a_central_element_squaring_to_minus_one
        π hπ).mp ⟨J, hJ, hcomm, hclos⟩⟩
  · rintro ⟨hπ, j, hj, hc⟩
    exact ⟨π j, hπ,
      APFSib.DescentBackwards.a_central_element_squaring_to_minus_one_is_sent_to_a_quarter_turn_that_commutes_with_the_image_and_keeps_it
        π j hj hc⟩

end APFSib.K3CutThm
