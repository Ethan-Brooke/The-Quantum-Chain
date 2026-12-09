/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_TheRecordOfAPairReadTogether
title: The record of two ways read together as one pair of records, K1's table on such pairs, and a score that agrees with K1's ruled score on pairs read together
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 08:56 Pacific: "the two way product is a clue - lets solve the conlict before we
 move on", of call 34 (NOTE_from_Sib_the_product_rule_…_2026-11-27). Read with the author's rulings: two things
 at one place hold pairs of their two numbers and sums of such pairs (2026-11-20 00:55 HST); jointness starts at
 pairs, and readings taken together are a family read together (2026-11-27 05:21); ruling B (the score of two
 distinctions is the cost of the records both are party to).
status: SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. sideMark i a: a side's distinction is party to the record a exactly when a is that side's own record.
 2. pairMarks m1 m2 (i, j) (a1, a2): a pair of distinctions, one of each way read together, is party to the
    pair of records (a1, a2) exactly when the first is party to a1 and the second to a2.
 3. pairTable eps: K1's table (atomTable) of the four corners read together, each pair of records weighted by
    what the two records cost together, eps + eps.
 4. sideUnit s: the unit number of a way on side s.
 5. K1OnPairs8 G eps: a score on a joint that agrees with K1's ruled score of pairs read together: between
    joints wholly at two corners it is K1's score of the two pairs, and at the unit of a corner it is K1's
    score of that pair with itself.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFSib_MakingsAsEffectsAndK1AtTheCornersOfAJoint

set_option autoImplicit false

namespace APFSib.Score

open APFPaper6.TurnRule3

/-- 1. A side's distinction is party to a record exactly when it is that side's own record. -/
def sideMark (i a : Bool) : Bool := decide (i = a)

/-- 2. A pair of distinctions read together is party to a pair of records exactly when each is party to its
own. -/
def pairMarks {ι1 ι2 W1 W2 : Type} (m1 : ι1 → W1 → Bool) (m2 : ι2 → W2 → Bool) :
    ι1 × ι2 → W1 × W2 → Bool := fun i a => m1 i.1 a.1 && m2 i.2 a.2

/-- 3. K1's table of the four corners read together, each pair of records weighted by `eps + eps`. -/
def pairTable (eps : ℝ) : Bool × Bool → Bool × Bool → ℝ :=
  APFPaper5.K1.atomTable (fun _ : Bool × Bool => eps + eps) (pairMarks sideMark sideMark)

/-- 4. The unit number of a way on side `s`. -/
def sideUnit : Bool → Num4
  | true => ⟨1, 0, 0, 0⟩
  | false => ⟨0, 0, 1, 0⟩

/-- 5. A score on a joint that agrees with K1's ruled score of pairs read together. -/
def K1OnPairs8 (G : Fin 8 → Fin 8 → ℝ) (eps : ℝ) : Prop :=
  (∀ (c c' : Bool × Bool) (J J' : APFPaper6.TwoWays.Joint2), c ≠ c' → WhollyAt c J → WhollyAt c' J' →
      form8 G J J' = pairTable eps c c') ∧
    ∀ c : Bool × Bool, form8 G (cornerUnit c) (cornerUnit c) = pairTable eps c c

end APFSib.Score
