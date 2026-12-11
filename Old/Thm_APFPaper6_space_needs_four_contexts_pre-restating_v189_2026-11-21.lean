/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_space_needs_four_contexts
title: Where each context's records lie in one line, two records with no order between them share no context, so it takes four contexts to have them; two contexts alone are a clock with no inside; and in the regular pattern the mirror is a symmetry of the order while no symmetry turns the layers over
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_JointRecordOrder; Def_APFPaper6_OrderCone; Thm_APFPaper6_far_takes_records.
 Paper 3 v3.23:1693 ("Each selection event adds one step to that order"), 1622-1650 (irreversibility needs
 two independent interfaces). Paper 6 Supplement v2.26:994-1008, the signature theorem: Step 1 (the
 timelike direction is the direction of unrecoverable accumulation), Step 2 (spacelike directions are
 those along which variation is reversible; interface operations apply symmetrically in space), Step 3
 (exactly one time direction, citing Paper 3 Supplement section 5; that section, read whole at v1.15, has
 no such statement). The other seat's crossing world (pass 132: two contexts joined there and back) was
 read as a memo; its Lean was not available to this seat and nothing is imported from it.
consumes_inputs: none.
statement: (unordered_records_share_no_context, unordered_records_need_four_contexts) if any two records
 a context is party to are ordered, two records neither of which is before the other share no context, and
 their bonds are at least two apart. (two_contexts_alone_have_no_inside) if all records are between the same
 two contexts, every later record is on the cone. In the regular pattern: (records_of_one_pair_are_in_one_line)
 the records of one pair of contexts are ordered. (two_records_at_one_layer_have_no_order,
 and_are_at_least_two_contexts_apart) two different records at one layer have no order between them and
 their bonds are at least two apart. (layer_mono) a later record is at no earlier layer.
 (the_mirror_is_a_symmetry) exchanging the two ways is a symmetry of the order that keeps every layer and
 reverses every bond. (no_symmetry_turns_the_layers_over) no symmetry of the order reverses every layer.
reading: two contexts joined by joint records give an order of records, and it is a single line: a clock,
 with nothing inside any cone and no room for a rate. Records with no order between them, which is what
 "elsewhere" is in an order, need two pairs of contexts with no context in common. The last two results are
 the order form of the signature theorem's first two steps: the direction across contexts can be turned
 over and the direction of the records cannot. Its third step is not tested here.
not_claimed: that each context's records lie in one line (it is a hypothesis here; Paper 3 says it in
 prose); that there is exactly one time direction; anything about the other seat's crossing world, whose
 crossing keeps no record and so is not a joint record in this sense.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_far_takes_records
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.JointRecords

open APFPaper6.OrderCone

theorem unordered_records_share_no_context {E : Type*} [PartialOrder E] (bond : E → ℤ)
    (hline : ∀ (c : ℤ) (e f : E), PartyTo bond c e → PartyTo bond c f → e ≤ f ∨ f ≤ e)
    (e f : E) (hef : ¬ e ≤ f) (hfe : ¬ f ≤ e) : ¬ SharesContext bond e f := by
  intro hs
  obtain ⟨c, hc1, hc2⟩ := (sharesContext_iff_partyTo bond e f).mp hs
  rcases hline c e f hc1 hc2 with h | h
  · exact hef h
  · exact hfe h

/-- Two records with no order between them are between two pairs of contexts with none in common. -/
theorem unordered_records_need_four_contexts {E : Type*} [PartialOrder E] (bond : E → ℤ)
    (hline : ∀ (c : ℤ) (e f : E), PartyTo bond c e → PartyTo bond c f → e ≤ f ∨ f ≤ e)
    (e f : E) (hef : ¬ e ≤ f) (hfe : ¬ f ≤ e) :
    bond e + 2 ≤ bond f ∨ bond f + 2 ≤ bond e := by
  have h := unordered_records_share_no_context bond hline e f hef hfe
  unfold SharesContext at h
  omega

/-- Two contexts alone are a clock: every later record is on the cone and none is inside. -/
theorem two_contexts_alone_have_no_inside {E : Type*} [PartialOrder E] (bond : E → ℤ)
    (hline : ∀ (c : ℤ) (e f : E), PartyTo bond c e → PartyTo bond c f → e ≤ f ∨ f ≤ e)
    (hone : ∀ e f : E, bond e = bond f) (e f : E) (h : e ≤ f) : OnCone e f := by
  refine ⟨h, ?_⟩
  intro a _ b _ _
  exact hline (bond a) a b (Or.inl rfl) (Or.inl (hone a b))

theorem records_of_one_pair_are_in_one_line (e f : ℤ × ℤ) (h : bond e = bond f) :
    e ≤ f ∨ f ≤ e :=
  a_contexts_records_are_in_one_line (bond e) e f (Or.inl rfl) (Or.inl h)

theorem two_records_at_one_layer_have_no_order (e f : ℤ × ℤ) (hl : layer e = layer f)
    (hne : e ≠ f) : ¬ e ≤ f ∧ ¬ f ≤ e := by
  unfold layer at hl
  constructor
  · intro h
    have h1 := (Prod.le_def.mp h).1
    have h2 := (Prod.le_def.mp h).2
    exact hne (Prod.ext (by omega) (by omega))
  · intro h
    have h1 := (Prod.le_def.mp h).1
    have h2 := (Prod.le_def.mp h).2
    exact hne (Prod.ext (by omega) (by omega))

theorem and_are_at_least_two_contexts_apart (e f : ℤ × ℤ) (hl : layer e = layer f)
    (hne : e ≠ f) : bond e + 2 ≤ bond f ∨ bond f + 2 ≤ bond e := by
  have hd : e.1 ≠ f.1 ∨ e.2 ≠ f.2 := by
    by_contra hcon
    apply hne
    apply Prod.ext
    · by_contra h1
      exact hcon (Or.inl h1)
    · by_contra h2
      exact hcon (Or.inr h2)
  unfold layer at hl
  unfold bond
  omega

theorem layer_mono (e f : ℤ × ℤ) (h : e ≤ f) : layer e ≤ layer f := by
  have h1 := (Prod.le_def.mp h).1
  have h2 := (Prod.le_def.mp h).2
  unfold layer
  omega

/-- Exchanging the two ways is a symmetry of the order: it keeps every layer and reverses every bond. -/
theorem the_mirror_is_a_symmetry :
    ∃ g : ℤ × ℤ ≃o ℤ × ℤ, ∀ e : ℤ × ℤ, layer (g e) = layer e ∧ bond (g e) = - bond e := by
  refine ⟨OrderIso.prodComm, fun e => ?_⟩
  unfold layer bond
  simp only [OrderIso.coe_prodComm, Prod.fst_swap, Prod.snd_swap]
  constructor <;> omega

/-- No symmetry of the order turns the layers over. -/
theorem no_symmetry_turns_the_layers_over :
    ¬ ∃ g : ℤ × ℤ ≃o ℤ × ℤ, ∀ e : ℤ × ℤ, layer (g e) = - layer e := by
  rintro ⟨g, hg⟩
  have h1 : (((0 : ℤ), (0 : ℤ)) : ℤ × ℤ) ≤ ((1 : ℤ), (0 : ℤ)) :=
    Prod.le_def.mpr ⟨by norm_num, le_rfl⟩
  have h2 := layer_mono _ _ (g.monotone h1)
  rw [hg, hg] at h2
  unfold layer at h2
  norm_num at h2

end APFPaper6.JointRecords
