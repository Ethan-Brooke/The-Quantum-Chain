/-
name: APFSEO_AWireThatFindsOutWhetherARingIsSettledAndThenCrossesOrGoesARound
title: A wire that finds out whether a ring is settled and then crosses or goes a round
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Does a crossing have to wait for the previous one to finish?" (Closet apf-seo/mobius-completion-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: detect, choose, chooseBoth. One for each ring, and both together.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheNineBitsOfARingAndWhichOfThemTellThatItIsSettled
import Theorems.Thm_APFSEO_On_a_ring_crossed_only_when_settled_five_of_its_nine_bits_are_needed_and_enough_to_tell_that_it_is_settled_and_once_it_may_be_crossed_early_all_nine_are_needed

set_option autoImplicit false

namespace CompletionStudy

open LawsOfForm APFPaper5.K1

open APFPaper5.K1.SideAndRing (St held knock)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open OwnMotion

open APFMark.Inside (runWire thenWire)

open APFMark.Wired (one_wire_after_another_is_a_wire)

open WireCheck (G Mem Wire2 see mux branch)

open ReentryStudy (gate lit)

def detect (i : Fin 2) : LawsOfForm.Expr :=
  let base := 2 + 9*i.val
  branch (.var base) fun a => branch (.var (base+2)) fun b =>
  branch (.var (base+6)) fun c => branch (.var (base+7)) fun d =>
  branch (.var (base+8)) fun e =>
    if detector a b c d e then .cross .blank else .blank

def choose (i : Fin 2) : Wire2 :=
  (fun k => .var k.val,fun j => branch (detect i) fun b =>
    if b then (feedbackAt i).2 j else (refreshAt i).2 j)

def chooseBoth : Wire2 := thenWire G.dims (choose 0) (choose 1)

end CompletionStudy
