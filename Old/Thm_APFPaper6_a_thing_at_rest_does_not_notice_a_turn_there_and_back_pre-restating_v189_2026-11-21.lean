/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_a_thing_at_rest_does_not_notice_a_turn_there_and_back
title: A thing with a steady turn in place, at no wave number, in a place that also holds there and back: two cycles are what they would be with no holding there, times a whole number
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JoinedHands (pass 77). The author's "OK, let’s do that." of 2026-11-19 18:55 HST, to
 this seat's "Next I would send a thing with mass through a there-and-back patch".
consumes_inputs: none.
statement: a steady turn is stood for by whole numbers cm and sm, a there-and-back turn by cg and sg. The
 two turns taken together one way are stood for by cm cg less sm sg, and sm cg and cm sg; together the
 other way, by cm cg and sm sg, and sm cg less cm sg. Take a wave of no wave number (its cycle's number
 has only a plain part a) joined to its mirror partner. A cycle with the two turns together one way, then
 a cycle with them together the other way, gives both numbers what two cycles with the steady turn alone
 give, times cg squared and sg squared.
reading: beside something that holds there and back, a thing at rest turns exactly as it would far from
 it. Its clock is not slowed, so it is not drawn in from rest. By machine it is not (pass 80).
not_claimed: anything for a wave with a wave number: there the holding is noticed (by machine and by hand,
 pass 80). That a thing with mass is a wave with a steady turn in place: that is the lead of pass 77.
 Anything about gravity.
-/
import Definitions.Def_APFPaper6_JoinedHands
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem at_rest_a_turn_there_and_back_is_not_noticed (cm sm cg sg a : ℤ) (ψ : Num4 × Num4) :
    joinPair (cm * cg + sm * sg) (sm * cg - cm * sg) ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
        (joinPair (cm * cg - sm * sg) (sm * cg + cm * sg) ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ) =
      (nscale (cg ^ 2 + sg ^ 2)
          (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
            (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ)).1,
        nscale (cg ^ 2 + sg ^ 2)
          (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩)
            (joinPair cm sm ⟨a, 0, 0, 0⟩ (mirrorZ ⟨a, 0, 0, 0⟩) ψ)).2) := by
  ext <;> simp only [joinPair, mirrorZ, qmul, nadd, nscale] <;> ring

end APFPaper6.TurnRule3
