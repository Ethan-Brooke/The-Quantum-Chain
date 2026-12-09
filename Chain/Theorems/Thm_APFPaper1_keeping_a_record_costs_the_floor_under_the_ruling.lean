/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_keeping_a_record_costs_the_floor_under_the_ruling
title: The narrow floor typed by records, from the declared forms of B03 and B05 with "Holding nothing costs nothing", resting on the author's ruling as he said it: every record a protocol keeps is the record of some tested distinction, and used for it
inputs_revision: 2026-11-17.4
restated: 2026-11-17 20:13 HST, for bundle v52, at the author's word of 20:04 HST, "yes, thats perect", to this
 seat's question "Shall I push those two now and then build v52 with them aboard?"
 (RULING_push_the_two_then_build_v52_2026-11-17). HEADER ONLY. Every line after this comment is the file as
 in bundle v51 (sha256 8d299343c72eb826a094684fd6f4efab27c755c1138c7b569b6aa2a81acda6f5), kept in Old/ as
 Thm_APFPaper1_keeping_a_record_costs_the_floor_under_the_ruling_pre-restating_v52_2026-11-17.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED.
 Changed in this header: the revision named on the inputs_revision line, and this entry. Nothing else.
 WHAT HAPPENED: FOUNDATION_INPUTS revision 2026-11-17.4 was installed on 2026-11-17 at 19:11 HST (sha256
 641cb7725112dc24168d4b5342e8ab94feb8f7cb8803ded1fbb8ac1daf6316c8;
 INSTALL_RECEIPT_FOUNDATION_INPUTS_2026-11-17.4_2026-11-17). Two sentences were added to the end of B06's
 current wording: "A process that keeps no record changes nothing that is recorded. Every record a protocol
 keeps is the record of some tested distinction or family of tested distinctions, and is used for it." It
 changes no other wording and no declared Lean form. There is no installed revision 2026-11-17.3.
 HOW TO READ THE REST OF THIS HEADER: it was written before that install and is left as written. Where it
 says of either of those two sentences, or of what this seat's drafts call a record pinning its side, no
 free gain, the still recorded side (HeldFamilyPinned, NoFreeGain, RecordedSideStill), or of the sentence
 that every record a protocol keeps is some tested distinction's and used for it, that it is proposed, a
 ruling carried as a named hypothesis, NOT RULED, not installed or not an input: that is no longer so. The
 sentence is in the inputs at revision 2026-11-17.4. In the second sentence joint records count, by the
 author's ruling of 18:25 HST; the typing the inputs file names for it, as proposed and NOT RULED, is the
 family reading of pass 113 (EveryRecordIsNeededForATestedFamily), not the typings of passes 110, 111 or
 112. NOTHING ELSE that this header calls a candidate, a reading, a ruling or a hypothesis was installed:
 "every word of a context is a process", "a protocol maintains what its fragments keep" and the bill as a
 sum are the author's rulings and not inputs; SufficientSupportIsUsed, the clause "within capacity", and
 this seat's two conditions (the empty set of records is sufficient for no distinction; a positive lower
 bound on the costs of single distinctions) are this seat's and not ruled. The new text has no declared Lean
 form; definition nodes are the builder seat's. So everything here stands as before, each theorem on its
 named hypotheses or on its supplied world, and the Lean forms this seat typed for the new text are
 candidates: the inputs file marks their fidelity as proposed, not certified. A supplied world that breaks
 either new sentence is not a world of the inputs at revision 2026-11-17.4, whatever this header says of an
 earlier revision.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-17 16:03 HST: "yes thats orrect", in answer to "Is every record a protocol
 keeps the record of some tested distinction, and used for it?" (RULING_every_record_a_protocol_keeps_
 is_a_tested_distinctions_and_used_for_it_2026-11-17). Pass 110 typed the derivation under a condition
 wider than that sentence (SufficientSupportIsUsed: every sufficient set a protocol maintains, for any
 distinction, is used). This file types it under the sentence itself.
 Consulted: as listed in Thm_APFPaper1_keeping_a_record_costs_the_floor_from_B05 (pass 110), and Paper 1
 Supplement v9.28, 1668: "the adopted uniform singleton-cost hypothesis on the queried domain".
standing: ORDINARY MATHEMATICS ON SUPPLIED DATA. `EveryRecordIsUsedForATestedDistinction` is the
 author's ruling of 16:03 HST as this seat types it; it is not an input. Two conditions are this seat's
 and NOT RULED:
 (a) NothingSufficesWithoutARecord: the empty set of records is sufficient for no distinction;
 (b) a uniform positive lower bound on the costs of single distinctions. With finitely many
     distinctions it follows from B03's declared form (uniform_singleton_cost_of_finite).
statement:
 - (uniform_singleton_cost_of_finite) with finitely many distinctions, B03's positivity is uniform.
 - (supportNovel_empty_of_records_used) with holding nothing free, the ruling, (a) and (b), every
   distinction is support-novel over the empty family.
 - (bill_ge_floor_of_keeping_a_record) with B05 as well: every protocol that maintains a record bills at
   least eps.
 - (protocol_that_keeps_a_record_bills_the_floor_under_the_ruling) the same on words, where a protocol
   maintains what its fragments keep.
 - (GainWorld.keeping_a_record_bills_the_floor_under_the_ruling) the hypotheses hold together in the gain
   world, which meets the eight declared forms.
not_claimed: (a) or (b) in general; that every word is a protocol; the floor typed by sides; pinning; no
 free gain; the bill as a sum. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper1_keeping_a_record_costs_the_floor_from_B05

set_option autoImplicit false

open APFPaper1.Continuation

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- The author's ruling of 2026-11-17 16:03 HST, typed: every record a protocol maintains is in a
maintained set that is sufficient for some tested distinction, within capacity alone, and that the
protocol uses for it. -/
def EveryRecordIsUsedForATestedDistinction (tested : D → Prop) (C : ℝ) : Prop :=
  ∀ (p : P) (r : Record), r ∈ maintained p → ∃ d : D, tested d ∧
    familyAdmissible wholeResource calibration maintained sufficient usesToRealize C {d} ∧
    ∃ sigma : Set Record, sigma ⊆ maintained p ∧ r ∈ sigma ∧ sufficient p sigma d ∧
      usesToRealize p d sigma

/-- The empty set of records is sufficient for no distinction. NOT RULED. -/
def NothingSufficesWithoutARecord : Prop :=
  ∀ (p : P) (d : D), ¬ sufficient p ∅ d

/-- With finitely many distinctions, B03's positivity is uniform. -/
theorem uniform_singleton_cost_of_finite [Fintype D]
    (hB03 : ∀ d : D,
      0 < familyCost wholeResource calibration maintained sufficient usesToRealize {d}) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ d : D,
      eta ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d} := by
  by_cases h : Nonempty D
  · obtain ⟨d0, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset D)
      (fun d => familyCost wholeResource calibration maintained sufficient usesToRealize {d})
      ⟨Classical.choice h, Finset.mem_univ _⟩
    exact ⟨_, hB03 d0, fun d => hmin d (Finset.mem_univ d)⟩
  · exact ⟨1, one_pos, fun d => absurd ⟨d⟩ h⟩

/-- With holding nothing free, the ruling, and the two conditions: every distinction is support-novel
over the empty family. -/
theorem supportNovel_empty_of_records_used (tested : D → Prop) (C : ℝ)
    (hfree : HoldingNothingFree wholeResource calibration maintained)
    (hN : EveryRecordIsUsedForATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C)
    (hnon : NothingSufficesWithoutARecord (P := P) sufficient)
    (hunif : ∃ eta : ℝ, 0 < eta ∧ ∀ d : D,
      eta ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (d : D) :
    supportNovel wholeResource calibration maintained sufficient usesToRealize ∅ d := by
  have h0 := familyCost_empty_eq_zero wholeResource calibration maintained sufficient usesToRealize
    hfree
  obtain ⟨eta, hpos, hle⟩ := hunif
  refine ⟨eta / 2, half_pos hpos, ?_⟩
  intro q _ hbill
  rintro ⟨sigma, hsub, hsuff⟩
  rw [h0, zero_add] at hbill
  by_cases hm : (maintained q).Nonempty
  · obtain ⟨r, hr⟩ := hm
    obtain ⟨e, _, _, s, hs, _, hsf, hu⟩ := hN q r hr
    have hserve : ∀ e' ∈ ({e} : Finset D), ∃ s' : Set Record,
        s' ⊆ maintained q ∧ sufficient q s' e' ∧ usesToRealize q e' s' := by
      intro e' he'
      rw [Finset.mem_singleton.mp he']
      exact ⟨s, hs, hsf, hu⟩
    have h1 := familyCost_le_bill wholeResource calibration maintained sufficient usesToRealize {e}
      q hserve
    have h2 := hle e
    linarith
  · have hempty : maintained q = ∅ := Set.not_nonempty_iff_eq_empty.mp hm
    rw [hempty] at hsub
    have hsig : sigma = ∅ := Set.subset_empty_iff.mp hsub
    rw [hsig] at hsuff
    exact hnon q d hsuff

/-- With B05, holding nothing free, the ruling and the two conditions: every protocol that maintains a
record bills at least eps. -/
theorem bill_ge_floor_of_keeping_a_record [DecidableEq D] (tested : D → Prop) (C eps : ℝ)
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => R) (Record := fun _ => Record) (fun _ => wholeResource) (fun _ => calibration)
      (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize) (fun _ => tested)
      (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree wholeResource calibration maintained) (hC : 0 ≤ C)
    (hN : EveryRecordIsUsedForATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C)
    (hnon : NothingSufficesWithoutARecord (P := P) sufficient)
    (hunif : ∃ eta : ℝ, 0 < eta ∧ ∀ d : D,
      eta ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (p : P) (hne : (maintained p).Nonempty) :
    eps ≤ (calibration (wholeResource p) : ℝ) := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨d, ht, hd, sigma, hsub, _, hsuff, hu⟩ := hN p r hr
  have hnov := supportNovel_empty_of_records_used wholeResource calibration maintained sufficient
    usesToRealize tested C hfree hN hnon hunif d
  have hfl := individual_floor_of_holding_nothing_free wholeResource calibration maintained
    sufficient usesToRealize tested C eps hB05 hfree hC d ht hd hnov
  have hserve : ∀ e ∈ ({d} : Finset D), ∃ s : Set Record,
      s ⊆ maintained p ∧ sufficient p s e ∧ usesToRealize p e s := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨sigma, hsub, hsuff, hu⟩
  exact le_trans hfl (familyCost_le_bill wholeResource calibration maintained sufficient
    usesToRealize {d} p hserve)

end

end APFPaper1.Source

namespace APFPaper1.NarrowOnWords

open APFPaper1.Source

universe uC uF uK
variable {Context : Type uC} {Frag : Context → Context → Type uF}
  {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]

/-- The narrow floor typed by records, for protocols, under the ruling: where a protocol maintains what
its fragments keep, every protocol whose fragments keep a record bills at least eps. -/
theorem protocol_that_keeps_a_record_bills_the_floor_under_the_ruling (g : Context)
    {R D : Type*} [DecidableEq D]
    (protocols : Set (WordFrom Frag g))
    (resource : WordFrom Frag g → R) (calibration : R → NNReal)
    (maintained : {p : WordFrom Frag g // p ∈ protocols} → Set (Rec g))
    (sufficient : {p : WordFrom Frag g // p ∈ protocols} → Set (Rec g) → D → Prop)
    (usesToRealize : {p : WordFrom Frag g // p ∈ protocols} → D → Set (Rec g) → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (tested : D → Prop) (C eps : ℝ)
    (hmaint : ∀ p : {p : WordFrom Frag g // p ∈ protocols},
      maintained p = (↑(keptByFragments keptFrag g p.val.2) : Set (Rec g)))
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D)
      (P := fun _ => {p : WordFrom Frag g // p ∈ protocols})
      (R := fun _ => R) (Record := fun _ => Rec g) (fun _ p => resource p.val)
      (fun _ => calibration) (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize)
      (fun _ => tested) (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained)
    (hC : 0 ≤ C)
    (hN : EveryRecordIsUsedForATestedDistinction
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
      sufficient usesToRealize tested C)
    (hnon : NothingSufficesWithoutARecord
      (P := {p : WordFrom Frag g // p ∈ protocols}) sufficient)
    (hunif : ∃ eta : ℝ, 0 < eta ∧ ∀ d : D, eta ≤ familyCost
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
      sufficient usesToRealize {d})
    (p : {p : WordFrom Frag g // p ∈ protocols})
    (hk : keptByFragments keptFrag g p.val.2 ≠ ∅) :
    eps ≤ (calibration (resource p.val) : ℝ) := by
  have hne : (maintained p).Nonempty := by
    rw [hmaint p]
    exact Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hk)
  exact bill_ge_floor_of_keeping_a_record
    (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
    sufficient usesToRealize tested C eps hB05 hfree hC hN hnon hunif p hne

end APFPaper1.NarrowOnWords

namespace APFB06.GainWorld

open APFPaper1.Source

theorem every_record_is_used_for_a_tested_distinction :
    EveryRecordIsUsedForATestedDistinction (wholeRes ()) (calibration ()) (maint ()) (suff ())
      (uses ()) (fun _ : Dist => True) 2 := by
  intro p r hr
  have hadm : ∀ d : Dist, familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
      (uses ()) 2 {d} := by
    intro d
    refine ⟨⟨pAR, fun e _ => ⟨maint () pAR, fun _ h => h, all_in_pAR _, trivial⟩⟩, ?_⟩
    show fcost {d} ≤ 2
    rw [cost_single]
    norm_num
  cases r with
  | ra => exact ⟨dAd, trivial, hadm dAd, maint () p, fun _ h => h, hr, hr, trivial⟩
  | rr => exact ⟨dRd, trivial, hadm dRd, maint () p, fun _ h => h, hr, hr, trivial⟩

/-- In the gain world the floor on keeping a record follows from the declared forms under the ruling. -/
theorem keeping_a_record_bills_the_floor_under_the_ruling (p : Pr ())
    (hne : (maint () p).Nonempty) : (1 : ℝ) ≤ (calibration () (wholeRes () p) : ℝ) :=
  bill_ge_floor_of_keeping_a_record (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
    (fun _ : Dist => True) 2 1
    (fun _ => ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩)
    holding_nothing_free (by norm_num) every_record_is_used_for_a_tested_distinction
    (fun _ d (h : recOf d ∈ (∅ : Set Rc)) => (Set.mem_empty_iff_false _).mp h)
    ⟨1, one_pos, fun d => (cost_single d).ge⟩ p hne

end APFB06.GainWorld
