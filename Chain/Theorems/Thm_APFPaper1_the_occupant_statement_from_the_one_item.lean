/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-18; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_the_occupant_statement_from_the_one_item
title: From the one item, a protocol that draws exactly a family is its occupant at epsilon for each record; and where every part can be drawn alone, the occupant statement holds in full
inputs_revision: 2026-11-17.4
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the dig into B06 the author asked for on 2026-11-17, with his rulings of 2026-11-18 05:29 HST (a
 distinction is recorded one way) and 05:48 HST (every protocol pays epsilon for each record it keeps, and
 nothing else). Consulted before typing: as listed in Def_APFPaper1_DrawsExactly. Existing Lean:
 Thm_APFPaper1_what_drawing_is_keeping_gives (isOccupantOf_of_exact_keeper,
 occupant_statement_of_exact_keepers, pass 115: the same conclusions from protocols that keep exactly what
 a family needs); Thm_APFPaper5_K1_source_counted_family (sourceNeeds_mono).
standing: CONDITIONAL THEOREMS on the candidate of pass 115 (Def_APFPaper1_DrawingIsKeeping) and the
 candidates of Def_APFPaper1_DrawsExactly. The typings are this seat's and are NOT RULED. Nothing here is
 an input, and nothing is proposed for the inputs by this file.
what this file says:
 1. exact_keeper_of_drawsExactly. With "every record kept is drawn" (clause (R)), a protocol that draws
    exactly a family maintains exactly the records the family needs. Pass 115 took that as a hypothesis;
    here it follows from what the protocol draws.
 2. keeps_nothing_of_draws_nothing. With (R), a protocol that draws no tested distinction keeps no record.
 3. isOccupantOf_of_drawsExactly. With the one item, a protocol that draws exactly a family is an occupant
    of it with each record at epsilon: it keeps no record the family does not need, its bill is the cost of
    the records it keeps, and no protocol that draws the family bills less. That is B06's sentence 7, with
    sentence 9, for a protocol whose family is everything it draws.
 4. occupant_statement_of_parts_drawn_alone. With the one item, where the protocol draws exactly its family
    and every part of the family, the empty part included, can be drawn alone: the occupant statement in
    full (B06's sentences 7, 8, 9 and 10 as typed on file).
what this file does NOT say:
 - That the occupant draws nothing outside its family, or that every part can be drawn alone. Both are
   hypotheses here. The second is an existence claim about which protocols there are.
 - That the weaker existence claim on file (some protocol keeps exactly what a part needs) is not enough.
   It is enough: that is pass 115.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
   Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Definitions.Def_APFPaper1_DrawsExactly
import Theorems.Thm_APFPaper1_what_drawing_is_keeping_gives

set_option autoImplicit false

open APFPaper1.Continuation APFPaper5.K1

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- (R): a protocol that draws exactly a family maintains exactly the records the family needs. -/
theorem exact_keeper_of_drawsExactly (tested : D → Prop)
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (q : P) (S : Finset D)
    (hq : DrawsExactly maintained sufficient usesToRealize tested q S) :
    maintained q = sourceNeeds maintained sufficient usesToRealize S := by
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨T, _, htested, hserve, hneed⟩ := hdrawn q r hr
    have hsub : T ⊆ S := fun d hd => hq.2 d (htested d hd) (hserve d hd)
    exact sourceNeeds_mono maintained sufficient usesToRealize hsub hneed
  · intro a ha
    exact ha q hq.1

/-- (R): a protocol that draws no tested distinction keeps no record. -/
theorem keeps_nothing_of_draws_nothing (tested : D → Prop)
    (hdrawn : EveryRecordIsDrawn maintained sufficient usesToRealize tested)
    (q : P) (hq : DrawsExactly maintained sufficient usesToRealize tested q ∅) :
    maintained q = ∅ := by
  by_contra hne
  obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨T, hT, htested, hserve, _⟩ := hdrawn q r hr
  obtain ⟨d, hd⟩ := hT
  have hmem : d ∈ (∅ : Finset D) := hq.2 d (htested d hd) (hserve d hd)
  exact absurd hmem (by simp)

/-- The one item: a protocol that draws exactly a family is an occupant of it, each record at epsilon. -/
theorem isOccupantOf_of_drawsExactly (tested : D → Prop) (kept : P → Finset Record) (eps : ℝ)
    (h : DrawingIsKeeping wholeResource calibration maintained sufficient usesToRealize tested kept
      eps)
    (p : P) (S : Finset D) (hp : DrawsExactly maintained sufficient usesToRealize tested p S) :
    IsOccupantOf wholeResource calibration maintained sufficient usesToRealize
      (fun _ : Record => eps) p S :=
  isOccupantOf_of_exact_keeper wholeResource calibration maintained sufficient usesToRealize kept eps
    h.1 h.2.2.2 h.2.2.1.le p S
    (exact_keeper_of_drawsExactly maintained sufficient usesToRealize tested h.2.1 p S hp)

/-- The one item, where the protocol draws exactly its family and every part of the family, the empty
part included, can be drawn alone: the occupant statement in full. -/
theorem occupant_statement_of_parts_drawn_alone (tested : D → Prop) (kept : P → Finset Record)
    (eps : ℝ)
    (h : DrawingIsKeeping wholeResource calibration maintained sufficient usesToRealize tested kept
      eps)
    (p : P) (S0 : Finset D)
    (hp : DrawsExactly maintained sufficient usesToRealize tested p S0)
    (hparts : EveryPartDrawnAlone maintained sufficient usesToRealize tested S0) :
    OccupantStatementInFull wholeResource calibration maintained sufficient usesToRealize
      (fun _ : Record => eps) eps p S0 := by
  obtain ⟨q0, hq0⟩ := hparts ∅ (Finset.empty_subset S0)
  refine occupant_statement_of_exact_keepers wholeResource calibration maintained sufficient
    usesToRealize kept eps h.1 h.2.2.2 h.2.2.1 q0
    (keeps_nothing_of_draws_nothing maintained sufficient usesToRealize tested h.2.1 q0 hq0) p S0
    (exact_keeper_of_drawsExactly maintained sufficient usesToRealize tested h.2.1 p S0 hp)
    (fun S hS _ => ?_)
  obtain ⟨q, hq⟩ := hparts S hS
  exact ⟨q, exact_keeper_of_drawsExactly maintained sufficient usesToRealize tested h.2.1 q S hq⟩

end

end APFPaper1.Source
