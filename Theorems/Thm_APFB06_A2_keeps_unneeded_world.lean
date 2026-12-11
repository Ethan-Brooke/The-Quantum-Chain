/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-14; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFB06_A2_keeps_unneeded_world
title: In the residue world A2 holds at the protocol binding and the protocol it selects for the pair keeps a record the pair does not need
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Thm_APFB06_subadditivity_worlds and Thm_APFB06_count_worlds (the residue world).
 Def_APFB07a_ProtocolBinding (seat 01WrrBvu) and RULING_A2_protocol_binding_2026-11-13.
 Thm_APFB07a_realized_keeps_needed (what the selected protocol keeps under the availability clause).
consumes_inputs: none as hypotheses. A2's declared form is PROVED of supplied data at the protocol
 binding, which certifies nothing about the physical input.
statement: in APFB06.ResidueWorld, with realized S the cheapest admitted protocol serving S:
 (A2_at_protocol_binding) A2's declared form holds at the protocol binding with capacity 3.
 (realized_pair) the protocol selected for the pair dA, dB is the one that keeps all three records.
 (realized_pair_keeps_unneeded) it keeps the record rj, which the pair does not need.
reading: at the affirmed binding A2 picks a cheapest admitted protocol. Whether that protocol keeps only
 what its family needs is the availability clause again, not a consequence of A2.
not_claimed: that the world is a physical context; that the selected protocol is the occupant's; that A2
 as the author means it allows this world.
-/
import Theorems.Thm_APFB06_count_worlds
import Theorems.Thm_APFB07a_realized_keeps_needed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
open APFPaper1.Source

namespace APFB06.ResidueWorld

open Classical in
/-- The cheapest admitted protocol for each family. -/
noncomputable def realized (S : Finset Dist) : {p : Pr // p ∈ protocols ()} :=
  if ∀ d ∈ S, d.val St.b = false then pA
  else if ∀ d ∈ S, d.val St.b = true then pB
  else pAB

theorem realized_serves (S : Finset Dist) : ServesFam (realized S) S := by
  unfold realized
  split_ifs with h1 h2
  · exact servesA S h1
  · exact servesB S h2
  · exact servesAll S

theorem realized_bill_le_three (S : Finset Dist) :
    ((calibration () (wholeRes () (realized S)) : NNReal) : ℝ) ≤ 3 := by
  unfold realized
  split_ifs with h1 h2
  · rw [bill_pA]
    norm_num
  · rw [bill_pB]
    norm_num
  · rw [bill_pAB]

theorem realized_bill_le (S : Finset Dist) (p : {p : Pr // p ∈ protocols ()})
    (hp : ServesFam p S) :
    ((calibration () (wholeRes () (realized S)) : NNReal) : ℝ) ≤
      ((calibration () (wholeRes () p) : NNReal) : ℝ) := by
  unfold realized
  split_ifs with h1 h2
  · rw [bill_pA]
    exact bill_ge_one p
  · rw [bill_pB]
    exact bill_ge_one p
  · obtain ⟨d, hd, hdb⟩ := exists_false_of_not_all_true S h2
    obtain ⟨e, he, heb⟩ := exists_true_of_not_all_false S h1
    rw [bill_pAB, bill_of_both p (keeps_ra_of_serves p S hp d hd hdb)
      (keeps_rb_of_serves p S hp e he heb)]

/-- A2's declared form at the protocol binding, on the supplied data. -/
theorem A2_at_protocol_binding :
    APFB07a.A2Selection (Interface := Finset Dist)
      (Configuration := fun _ => {p : Pr // p ∈ protocols ()})
      (fun S p => APFB07a.protocolAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
        (uses ()) (3 : ℝ) S p)
      (fun _ p => APFB07a.protocolBill (wholeRes ()) (calibration ()) p) realized := by
  intro S
  exact ⟨⟨realized_serves S, realized_bill_le_three S⟩, fun p hp => realized_bill_le S p hp.1⟩

theorem realized_pair : realized ({dAd} ∪ {dBd}) = pAB := by
  have h1 : ¬ ∀ d ∈ ({dAd} ∪ {dBd} : Finset Dist), d.val St.b = false := fun h => by
    have h' := h dBd (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    rw [dBd_b] at h'
    cases h'
  have h2 : ¬ ∀ d ∈ ({dAd} ∪ {dBd} : Finset Dist), d.val St.b = true := fun h => by
    have h' := h dAd (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    rw [dAd_b] at h'
    cases h'
  unfold realized
  rw [if_neg h1, if_neg h2]

/-- The protocol A2 selects for the pair keeps a record the pair does not need. -/
theorem realized_pair_keeps_unneeded :
    Rc.rj ∈ keptP (realized ({dAd} ∪ {dBd})) ∧
      Rc.rj ∉ ({dAd} ∪ {dBd} : Finset Dist).biUnion fam := by
  rw [realized_pair]
  constructor
  · show Rc.rj ∈ kept Pr.pab
    decide
  · rw [Finset.union_biUnion, Finset.singleton_biUnion, Finset.singleton_biUnion]
    show Rc.rj ∉ (({Rc.ra} : Finset Rc) ∪ {Rc.rb})
    decide

end APFB06.ResidueWorld
