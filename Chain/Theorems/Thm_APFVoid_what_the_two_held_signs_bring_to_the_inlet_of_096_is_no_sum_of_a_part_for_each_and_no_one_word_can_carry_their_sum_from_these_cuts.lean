/-
name: APFVoid_what_the_two_held_signs_bring_to_the_inlet_of_096_is_no_sum_of_a_part_for_each_and_no_one_word_can_carry_their_sum_from_these_cuts
title: What the two held signs bring to the inlet of 096 is no sum of a part for each, and no one word can carry their sum from these cuts
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held rings into the 096 merge (Closet void/held-rings-into-merge-096), 23 December 2026, message 034; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is
 dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. beforeMerge: one reading of the inlet is four times the sum of the signs.
 2. noSeparateInlets: yet the whole field there is not a fixed field with one part for each sign.
 3. commonWord, noCommonTransfer: one word run from two of these cuts leaves one grid, so it cannot deliver their sums.
note: So the two do not come in apart and add. They are asked together and then sent. It bears on whether "rings side by side add" is shown here: it is not. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheInletOf096ForEachPairOfHeldSigns
import Theorems.Thm_APFVoid_two_held_signs_of_096_reach_the_original_merge_as_their_sum_with_no_record_of_either_and_an_opposite_pair_has_every_paid_future_of_no_pair
import Definitions.Def_APFVoid_FivePreparationsOfTwoSignsOrNoneOn096AndTheWholeWordOfEach

set_option autoImplicit false

noncomputable section

namespace Astra.HeldInletComparison

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open TwoWaysGrid (JField onlyAtJ)

open TicksBeforePair (site)

open WriterBoundary (addField)

open HeldPortGate (count sign)

open HeldPortFlight (launch finish position)

open HeldIntoMerge (Offer ready sum route)

theorem beforeMerge (a b : Bool) : signal (inlet a b) = 4*sign a + 4*sign b := by
  unfold inlet
  rw [HeldPortFlight.launched]
  cases a <;> cases b <;> decide +kernel

private theorem distribute (F G : JField) : readPort (addField F G) = readPort F + readPort G := rfl

private theorem fourValues (a b : Bool) :
    readPort (inlet a b) = if !a && !b then -8 else 0 := by
  unfold inlet
  rw [HeldPortFlight.launched]
  cases a <;> cases b <;> decide +kernel

/-- Every fixed background plus two independently varied fields satisfies the
rectangle identity at each coordinate. The reference at port zero violates it. -/
theorem noSeparateInlets :
    ¬ ∃ (ref : JField) (L R : Bool → JField), ∀ a b,
      inlet a b = addField (addField ref (L a)) (R b) := by
  rintro ⟨ref,L,R,h⟩
  have eqn (a b : Bool) := congrArg readPort (h a b)
  simp only [fourValues,distribute] at eqn
  have nn := eqn false false
  have np := eqn false true
  have pn := eqn true false
  have pp := eqn true true
  norm_num at nn np pn pp
  omega

theorem commonWord {g : Ctx} (w : Word Fr gTwo g) (o p : Offer) (u v : St g)
    (left : Executes step w (ready o) u) (right : Executes step w (ready p) v) :
    u.1 = v.1 := by
  exact FourPortMerge.sameGridAfter w _ _ _ _
    ((HeldIntoMerge.setup o).2.2.trans (HeldIntoMerge.setup p).2.2.symm) left right

-- In particular a common word finishing all of these held cuts cannot be
-- responsible for the distinct spatial signals even if its mark memory varies.

theorem noCommonTransfer :
    ¬ ∃ w : EmissionMultiplicity.W, ∀ o : Offer, ∃ t,
      Executes step w (ready o) t ∧ (t.1.2 site site).1.x = 16*sum o := by
  rintro ⟨w,h⟩
  obtain ⟨x,l,xv⟩ := h (some (false,false))
  obtain ⟨y,r,yv⟩ := h (some (true,true))
  have same := congrArg (fun s : TiedGrid.St => (s.2 site site).1.x) (commonWord w _ _ _ _ l r)
  change (x.1.2 site site).1.x = (y.1.2 site site).1.x at same
  rw [xv,yv] at same
  exact (by decide : (16:ℤ)*sum (some (false,false)) ≠ 16*sum (some (true,true))) same

end Astra.HeldInletComparison
