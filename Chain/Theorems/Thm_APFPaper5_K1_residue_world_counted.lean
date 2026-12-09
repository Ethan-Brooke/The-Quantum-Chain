/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-15; not
 gated, not reviewed, not released, not built in the ledger repo)
name: APFPaper5_K1_residue_world_counted
title: In the residue world, where all eight declared forms hold, the pair is a counted family with a joint record and K1's typed conditions hold for its score
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-15 06:55 HST: "1", in answer to this seat's "1. Derive the record ledger item by
 item from the eight." And 07:00 HST: "Would like the goal here to be adding the work to our p2m
 foundation… thinking it would be ideal to bolt on the Ks to that model? The goal is a P2m that takes us
 from first principals to quantum and gauge form". Read as: state the K layer on the foundation's own
 data. RULING_ledger_item_by_item_and_the_goal_2026-11-15.
 The world: Thm_APFB06_subadditivity_worlds (APFB06.ResidueWorld, this seat, 2026-11-13) and
 Thm_APFB06_worlds_meet_B02_r2 (B02 with its second sentence). Nothing in the world is changed.
consumes_inputs: none as hypotheses. Declared forms are PROVED of supplied data, which certifies nothing
 about the physical inputs.
the world, in short: two distinctions dA and dB; three records ra, rb, rj; one protocol keeps ra and bills
 1, one keeps rb and bills 1, one keeps all three and bills 3. Capacity 3, floor 1.
theorems:
 - (ra_needed, rb_needed, ra_not_needed, rb_not_needed, rj_needed, rj_not_needed_allA, rj_not_needed_allB)
   what families need.
 - (novel_A_over_allB, novel_B_over_allA, pair_counted_first_typed) the pair is within capacity and each
   member is support-novel over the other.
 - (pair_has_own_paid_record, pair_is_counted) the pair is a counted family, as ruled, for any cost of
   records under which ra and rb cost something.
 - (leastBill_ra, leastBill_rb, leastBill_rj) the least bills are 1, 1 and 3. The least bill of rj is the
   whole bill of the only protocol that keeps it; counting records, as the bills of this world do
   (bill_eq_number_kept), rj would cost 1.
 - (pair_is_counted_leastBill) counted with each record costing its least bill.
 - (rj_is_joint, both_party_to_rj) rj is a joint record and both members are party to it.
 - (world_meets_eight_and_counted_pair_meets_K1) all eight declared forms hold, B02 with its second
   sentence; the pair is counted; K1's typed conditions hold for its score with least bills.
what this closes: the item owed since pass 42, a world meeting the eight with a counted family and a joint
 record. Before this pass K1's statement needed a record ledger, and this world is not typed as one.
not claimed: that this world is a physical context; independence or consistency for the physical inputs as
 the author means them; K1 as Paper 5 states it (the role exchange is the identity). The least bill is NOT
 RULED. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper5_K1_on_source_data
import Theorems.Thm_APFB06_subadditivity_worlds
import Theorems.Thm_APFB06_worlds_meet_B02_r2

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1

namespace APFB06.ResidueWorld

instance instFintypeRc : Fintype Rc :=
  ⟨{Rc.ra, Rc.rb, Rc.rj}, fun r => by cases r <;> simp⟩

/-- The pair as an indexed family: dA at `false`, dB at `true`. -/
def pairD : Bool → Dist
  | false => dAd
  | true => dBd

theorem pairD_b (i : Bool) : (pairD i).val St.b = i := by cases i <;> rfl

/-- A protocol that keeps ra and rb keeps rj: it is the pair's protocol. -/
theorem keeps_rj_of_both (p : Pr) (h1 : keeps p Rc.ra) (h2 : keeps p Rc.rb) : keeps p Rc.rj := by
  cases p
  · have h2' : Rc.rb = Rc.ra := h2
    cases h2'
  · have h1' : Rc.ra = Rc.rb := h1
    cases h1'
  · trivial

/-! ### What families need -/

theorem ra_needed (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false) :
    Rc.ra ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  obtain ⟨d, hd, hdb⟩ := hA
  intro p hp
  exact keeps_ra_of_serves p S hp d hd hdb

theorem rb_needed (S : Finset Dist) (hB : ∃ d ∈ S, d.val St.b = true) :
    Rc.rb ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  obtain ⟨d, hd, hdb⟩ := hB
  intro p hp
  exact keeps_rb_of_serves p S hp d hd hdb

theorem ra_not_needed (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) :
    Rc.ra ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pb Rc.ra := h pB (servesB S hS)
  have h2 : Rc.ra = Rc.rb := h1
  cases h2

theorem rb_not_needed (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) :
    Rc.rb ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pa Rc.rb := h pA (servesA S hS)
  have h2 : Rc.rb = Rc.ra := h1
  cases h2

theorem rj_needed (S : Finset Dist) (hA : ∃ d ∈ S, d.val St.b = false)
    (hB : ∃ d ∈ S, d.val St.b = true) : Rc.rj ∈ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro p hp
  exact keeps_rj_of_both p.val (ra_needed S hA p hp) (rb_needed S hB p hp)

theorem rj_not_needed_allA (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) :
    Rc.rj ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pa Rc.rj := h pA (servesA S hS)
  have h2 : Rc.rj = Rc.ra := h1
  cases h2

theorem rj_not_needed_allB (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) :
    Rc.rj ∉ sourceNeeds (maint ()) (suff ()) (uses ()) S := by
  intro h
  have h1 : keeps Pr.pb Rc.rj := h pB (servesB S hS)
  have h2 : Rc.rj = Rc.rb := h1
  cases h2

/-! ### Support novelty -/

theorem novel_A_over_allB (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = true) (hne : S.Nonempty) :
    supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dAd := by
  refine ⟨1, one_pos, fun p hp hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuff⟩
  obtain ⟨d, hd⟩ := hne
  have hra : keeps p.val Rc.ra := hsub hsuff
  have hrb : keeps p.val Rc.rb := keeps_rb_of_serves p S hp d hd (hS d hd)
  have h3 := bill_of_both p hra hrb
  have hc : cost S ≤ 1 := cost_le_one_of_allB S hS
  have hbill' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost S + 1 := hbill
  rw [h3] at hbill'
  linarith

theorem novel_B_over_allA (S : Finset Dist) (hS : ∀ d ∈ S, d.val St.b = false) (hne : S.Nonempty) :
    supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S dBd := by
  refine ⟨1, one_pos, fun p hp hbill => ?_⟩
  rintro ⟨sigma, hsub, hsuff⟩
  obtain ⟨d, hd⟩ := hne
  have hrb : keeps p.val Rc.rb := hsub hsuff
  have hra : keeps p.val Rc.ra := keeps_ra_of_serves p S hp d hd (hS d hd)
  have h3 := bill_of_both p hra hrb
  have hc : cost S ≤ 1 := cost_le_one_of_allA S hS
  have hbill' : ((calibration () (wholeRes () p) : NNReal) : ℝ) ≤ cost S + 1 := hbill
  rw [h3] at hbill'
  linarith

/-! ### The pair -/

theorem rest_b (i : Bool) (d : Dist) (hd : d ∈ (Finset.univ.erase i).image pairD) :
    d.val St.b = !i := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  rw [pairD_b]
  cases i <;> cases j <;> first | rfl | exact absurd rfl hji

theorem rest_nonempty (i : Bool) : ((Finset.univ.erase i).image pairD).Nonempty :=
  ⟨pairD (!i), Finset.mem_image.mpr ⟨!i, Finset.mem_erase.mpr ⟨by cases i <;> decide,
    Finset.mem_univ _⟩, rfl⟩⟩

theorem whole_has_A : ∃ d ∈ Finset.univ.image pairD, d.val St.b = false :=
  ⟨pairD false, Finset.mem_image_of_mem pairD (Finset.mem_univ _), rfl⟩

theorem whole_has_B : ∃ d ∈ Finset.univ.image pairD, d.val St.b = true :=
  ⟨pairD true, Finset.mem_image_of_mem pairD (Finset.mem_univ _), rfl⟩

/-- The pair is within capacity, each member is tested and each is support-novel over the other. -/
theorem pair_counted_first_typed :
    familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) 3
        (Finset.univ.image pairD) ∧
      (∀ i : Bool, (fun _ : Dist => True) (pairD i)) ∧
      ∀ i : Bool, supportNovel (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
        ((Finset.univ.erase i).image pairD) (pairD i) := by
  refine ⟨⟨⟨pAB, servesAll _⟩, cost_le_three _⟩, fun _ => trivial, fun i => ?_⟩
  cases i
  · exact novel_A_over_allB _ (fun d hd => rest_b false d hd) (rest_nonempty false)
  · exact novel_B_over_allA _ (fun d hd => rest_b true d hd) (rest_nonempty true)

/-- Each record that some protocol keeps has a least bill of at least 1. -/
theorem one_le_leastBill (r : Rc) (hne : ∃ p : {p : Pr // p ∈ protocols ()}, r ∈ maint () p) :
    (1 : ℝ) ≤ leastBill (wholeRes ()) (calibration ()) (maint ()) r :=
  le_leastBill (wholeRes ()) (calibration ()) (maint ()) r 1 hne (fun p _ => bill_ge_one p)

/-- Each member has a record of its own that costs something: ra for dA, rb for dB. -/
theorem pair_has_own_paid_record (w : Rc → ℝ) (hra : 0 < w Rc.ra) (hrb : 0 < w Rc.rb) :
    SourceHasOwnPaidRecord w (maint ()) (suff ()) (uses ()) pairD := by
  intro i
  cases i
  · refine ⟨Rc.ra, hra, ra_needed _ ⟨dAd, Finset.mem_singleton_self _, rfl⟩,
      ra_not_needed _ (fun d hd => rest_b false d hd)⟩
  · refine ⟨Rc.rb, hrb, rb_needed _ ⟨dBd, Finset.mem_singleton_self _, rfl⟩,
      rb_not_needed _ (fun d hd => rest_b true d hd)⟩

/-- The pair is a counted family, as ruled, for any cost of records under which ra and rb cost
something. -/
theorem pair_is_counted (w : Rc → ℝ) (hra : 0 < w Rc.ra) (hrb : 0 < w Rc.rb) :
    SourceCounted w (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) (fun _ => True) 3
      pairD :=
  ⟨pair_counted_first_typed, pair_has_own_paid_record w hra hrb⟩

/-- The pair is a counted family with each record costing its least bill. -/
theorem pair_is_counted_leastBill :
    SourceCounted (leastBill (wholeRes ()) (calibration ()) (maint ())) (wholeRes ())
      (calibration ()) (maint ()) (suff ()) (uses ()) (fun _ => True) 3 pairD :=
  pair_is_counted _
    (lt_of_lt_of_le one_pos (one_le_leastBill Rc.ra ⟨pA, (rfl : Rc.ra = Rc.ra)⟩))
    (lt_of_lt_of_le one_pos (one_le_leastBill Rc.rb ⟨pB, (rfl : Rc.rb = Rc.rb)⟩))

/-- The least bills of the three records: 1 for ra, 1 for rb, 3 for rj. Only the pair's protocol keeps
rj, so the least bill of rj is that protocol's whole bill. -/
theorem leastBill_ra : leastBill (wholeRes ()) (calibration ()) (maint ()) Rc.ra = 1 := by
  apply le_antisymm
  · have h := leastBill_le_bill (wholeRes ()) (calibration ()) (maint ()) Rc.ra pA
      (rfl : Rc.ra = Rc.ra)
    rw [bill_pA] at h
    exact h
  · exact one_le_leastBill Rc.ra ⟨pA, (rfl : Rc.ra = Rc.ra)⟩

theorem leastBill_rb : leastBill (wholeRes ()) (calibration ()) (maint ()) Rc.rb = 1 := by
  apply le_antisymm
  · have h := leastBill_le_bill (wholeRes ()) (calibration ()) (maint ()) Rc.rb pB
      (rfl : Rc.rb = Rc.rb)
    rw [bill_pB] at h
    exact h
  · exact one_le_leastBill Rc.rb ⟨pB, (rfl : Rc.rb = Rc.rb)⟩

theorem leastBill_rj : leastBill (wholeRes ()) (calibration ()) (maint ()) Rc.rj = 3 := by
  apply le_antisymm
  · have h := leastBill_le_bill (wholeRes ()) (calibration ()) (maint ()) Rc.rj pAB trivial
    rw [bill_pAB] at h
    exact h
  · apply le_leastBill (wholeRes ()) (calibration ()) (maint ()) Rc.rj 3 ⟨pAB, trivial⟩
    rintro ⟨q, hq⟩ hp
    cases q
    · have h' : Rc.rj = Rc.ra := hp
      cases h'
    · have h' : Rc.rj = Rc.rb := hp
      cases h'
    · have h : ((calibration () (wholeRes () (⟨Pr.pab, hq⟩ : {p : Pr // p ∈ protocols ()})) : NNReal) : ℝ)
          = 3 := bill_pAB
      exact le_of_eq h.symm

/-- rj is a joint record: the pair needs it and neither member needs it alone. -/
theorem rj_is_joint :
    Rc.rj ∈ sourceNeeds (maint ()) (suff ()) (uses ()) (Finset.univ.image pairD) ∧
      Rc.rj ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dAd} ∧
      Rc.rj ∉ sourceNeeds (maint ()) (suff ()) (uses ()) {dBd} := by
  refine ⟨rj_needed _ whole_has_A whole_has_B, rj_not_needed_allA _ ?_, rj_not_needed_allB _ ?_⟩
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    rfl
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    rfl

/-- Both members are party to the joint record. -/
theorem both_party_to_rj (i : Bool) :
    PartyTo (sourceKeeps (maint ()) (suff ()) (uses ()) pairD) i Rc.rj := by
  refine ⟨Finset.univ.erase i, ?_, ?_⟩
  · unfold sourceKeeps
    apply @decide_eq_true _ (Classical.propDecidable _)
    rw [Finset.insert_erase (Finset.mem_univ i)]
    exact rj_needed _ whole_has_A whole_has_B
  · unfold sourceKeeps
    apply @decide_eq_false _ (Classical.propDecidable _)
    cases i
    · exact rj_not_needed_allB _ (fun d hd => rest_b false d hd)
    · exact rj_not_needed_allA _ (fun d hd => rest_b true d hd)

/-- In a world where all eight declared forms hold, B02 with its second sentence, the pair is a counted
family with a joint record, and K1's typed conditions hold for its score, each record costing its least
bill. -/
theorem world_meets_eight_and_counted_pair_meets_K1 :
    EightHold ∧
      APFB02.B02SourceMeaning_r2 (Context := Unit) (X := fun _ => St) (Q := fun _ => Pr)
        (P := fun g => {p : Pr // p ∈ protocols g}) (Record := fun _ => Rc)
        K Delta maint suff uses ∧
      SourceCounted (leastBill (wholeRes ()) (calibration ()) (maint ())) (wholeRes ())
        (calibration ()) (maint ()) (suff ()) (uses ()) (fun _ => True) 3 pairD ∧
      (IsBilinear (VP := Bool → ℝ) (VE := Bool → ℝ)
          (tableForm (sourcePartyScore (leastBill (wholeRes ()) (calibration ()) (maint ()))
            (maint ()) (suff ()) (uses ()) pairD)) ∧
        FaithfulNonnegDiagonal
          (tableForm (sourcePartyScore (leastBill (wholeRes ()) (calibration ()) (maint ()))
            (maint ()) (suff ()) (uses ()) pairD))
          (LinearEquiv.refl ℝ (Bool → ℝ))) :=
  ⟨eight_hold, meets_B02_r2, pair_is_counted_leastBill,
    source_counted_family_meets_K1_leastBill _ _ _ _ _ _ _ _ pair_is_counted_leastBill⟩

end APFB06.ResidueWorld
