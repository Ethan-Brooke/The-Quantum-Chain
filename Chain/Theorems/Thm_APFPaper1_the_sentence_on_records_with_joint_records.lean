/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_the_sentence_on_records_with_joint_records
title: The sentence on records typed so that joint records count: every record a protocol keeps is kept for some nonempty tested family the protocol serves, and no protocol that keeps only its other records serves that family; the floor on keeping a record follows under it
inputs_revision: 2026-11-17.4
restated: 2026-11-17 20:13 HST, for bundle v52, at the author's word of 20:04 HST, "yes, thats perect", to this
 seat's question "Shall I push those two now and then build v52 with them aboard?"
 (RULING_push_the_two_then_build_v52_2026-11-17). HEADER ONLY. Every line after this comment is the file of
 pass 113, which was in no bundle (sha256 054e061a301245d9c0fdfedc22819cad1becbe67985b9bf4d03025d1031214ab),
 kept in Old/ as
 Thm_APFPaper1_the_sentence_on_records_with_joint_records_pass113_not-bundled_2026-11-17.lean. No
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
 ALSO NO LONGER SO in this header: "in no bundle" (it is in bundle v52); the wording of the sentence, to
 which the author added "or family of tested distinctions" at 18:37 HST
 (RULING_the_second_sentence_reads_distinction_or_family_2026-11-17). The family reading defined here is the
 typing the inputs file names for the sentence, as proposed; it is still NOT RULED as the typing and is not
 a declared form.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-17 18:25 HST: "yes, joint records count", in answer to "Shall I type the
 family reading, so that a record a pair needs counts?"
 (RULING_joint_records_count_2026-11-17). His sentence of 16:03 HST: every record a protocol keeps is the
 record of some tested distinction, and is used for it.
 Consulted before typing: Paper 1 Supplement v9.28, 1824 and 2625 (support novelty is judged against
 near-optimal protocols); 2628-2640, "Minimizer nonuniqueness: two distinctions may share one record in
 one near-optimal protocol and use distinct records in another equally near-optimal protocol": what a
 distinction needs is protocol-relative there; the definition of coupled composition and interface cost
 (2416-2424) and C4 (7313), "Linking costs extra, both to make and to keep". Codebank: core.py
 check_L_nc, check_L_Omega_sign (and its fence: the capacity surplus and the entanglement diagnostic are
 different objects). Existing Lean: Def_APFPaper5_K1_SourcePartyScore (SourceServes, sourceNeeds: the
 records every protocol serving a family maintains); Thm_APFPaper1_familyCost_mono;
 Thm_APFPaper1_keeping_a_record_costs_the_floor_under_the_ruling (pass 111);
 Thm_APFPaper1_the_sentence_on_records_read_strictly (pass 112); the worlds
 Thm_APFB06_residue_world_with_a_do_nothing_protocol, Thm_APFB06_two_ways_world, Thm_APFB06_twins_world,
 Thm_APFB06_kept_not_used_world, Thm_APFB06_idle_world, Thm_APFB06_gain_world.
standing: ORDINARY MATHEMATICS ON SUPPLIED DATA. `EveryRecordIsNeededForATestedFamily` is this seat's
 typing of the author's sentence with his ruling that joint records count; it is not an input, and the
 typing is NOT RULED. Need is typed per protocol (no protocol keeping only its other records serves the
 family), not as sourceNeeds (every protocol serving the family keeps the record): the second is stronger
 (needed_for_family_of_sourceNeeds) and fails where a distinction can be recorded two ways. Two
 conditions are this seat's and NOT RULED, as in pass 111: NothingSufficesWithoutARecord, and a uniform
 positive lower bound on the costs of single distinctions.
statement:
 - (EveryRecordIsNeededForATestedFamily) the family reading. The family is nonempty.
 - (EveryKeeperServesATestedDistinction) what pass 111 uses of the sentence: a protocol that keeps a
   record serves some tested distinction that is within capacity alone.
 - (keeper_serves_of_used, keeper_serves_of_family) the form on file gives it; the family reading
   gives it.
 - (supportNovel_empty_of_keeper_serves, bill_ge_floor_of_keeper_serves) pass 111's two theorems under
   that weaker hypothesis. (bill_ge_floor_of_keeping_a_record_family) hence under the family reading: with
   B05's declared form, holding nothing free and the two conditions, every protocol that keeps a record
   bills at least the floor.
 - (needed_for_family_of_sourceNeeds) a record that a family needs, kept by a protocol serving the
   family, is needed in that protocol.
 - (not_family_of_nothing_tested) with nothing tested, the family reading fails as soon as some
   protocol keeps a record.
not claimed:
 - That the family reading is the author's sentence. That the sentence is an input.
 - That the family reading follows from, or gives, the strict reading of pass 112. Neither is proved.
 - Anything about entanglement, tensor products, the carriers or K3. A joint record is a record on the
   ledger.
 - No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
   is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
-/
import Theorems.Thm_APFPaper1_the_sentence_on_records_read_strictly
import Theorems.Thm_APFPaper1_familyCost_mono
import Definitions.Def_APFPaper5_K1_SourcePartyScore

set_option autoImplicit false

open APFPaper1.Continuation

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- The author's sentence of 2026-11-17 16:03 HST with his ruling of 18:25 HST that joint records count,
typed: every record a protocol maintains is kept for some nonempty family of tested distinctions,
within capacity, that the protocol serves, and no protocol that maintains only its other records serves that
family. NOT RULED as the typing. -/
def EveryRecordIsNeededForATestedFamily (tested : D → Prop) (C : ℝ) : Prop :=
  ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
    familyAdmissible wholeResource calibration maintained sufficient usesToRealize C S ∧
    (∀ d ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
    ∀ q : P, maintained q ⊆ maintained p \ {r} →
      ¬ ∀ d ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained q ∧ sufficient q sigma d ∧ usesToRealize q d sigma

/-- What pass 111 uses of the sentence: a protocol that maintains a record serves some tested
distinction that is within capacity alone. -/
def EveryKeeperServesATestedDistinction (tested : D → Prop) (C : ℝ) : Prop :=
  ∀ p : P, (maintained p).Nonempty → ∃ d : D, tested d ∧
    familyAdmissible wholeResource calibration maintained sufficient usesToRealize C {d} ∧
    ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- The form on file gives it. -/
theorem keeper_serves_of_used (tested : D → Prop) (C : ℝ)
    (h : EveryRecordIsUsedForATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C) :
    EveryKeeperServesATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C := by
  rintro p ⟨r, hr⟩
  obtain ⟨d, ht, hadm, sigma, hs, _, hsf, hu⟩ := h p r hr
  exact ⟨d, ht, hadm, sigma, hs, hsf, hu⟩

/-- The family reading gives it. -/
theorem keeper_serves_of_family (tested : D → Prop) (C : ℝ)
    (h : EveryRecordIsNeededForATestedFamily wholeResource calibration maintained sufficient
      usesToRealize tested C) :
    EveryKeeperServesATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C := by
  rintro p ⟨r, hr⟩
  obtain ⟨S, ⟨e, he⟩, ht, hadm, hserve, _⟩ := h p r hr
  refine ⟨e, ht e he, ⟨⟨p, fun d hd => ?_⟩, ?_⟩, hserve e he⟩
  · rw [Finset.mem_singleton.mp hd]
    exact hserve e he
  · exact le_trans (familyCost_mono wholeResource calibration maintained sufficient
      usesToRealize (Finset.singleton_subset_iff.mpr he) hadm.1) hadm.2

/-- Pass 111's first theorem under the weaker hypothesis: every distinction is support-novel over the
empty family. -/
theorem supportNovel_empty_of_keeper_serves (tested : D → Prop) (C : ℝ)
    (hfree : HoldingNothingFree wholeResource calibration maintained)
    (hK : EveryKeeperServesATestedDistinction wholeResource calibration maintained sufficient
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
  · obtain ⟨e, _, _, s, hs, hsf, hu⟩ := hK q hm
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

/-- Pass 111's second theorem under the weaker hypothesis: every protocol that maintains a record bills
at least eps. -/
theorem bill_ge_floor_of_keeper_serves [DecidableEq D] (tested : D → Prop) (C eps : ℝ)
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => R) (Record := fun _ => Record) (fun _ => wholeResource) (fun _ => calibration)
      (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize) (fun _ => tested)
      (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree wholeResource calibration maintained) (hC : 0 ≤ C)
    (hK : EveryKeeperServesATestedDistinction wholeResource calibration maintained sufficient
      usesToRealize tested C)
    (hnon : NothingSufficesWithoutARecord (P := P) sufficient)
    (hunif : ∃ eta : ℝ, 0 < eta ∧ ∀ d : D,
      eta ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (p : P) (hne : (maintained p).Nonempty) :
    eps ≤ (calibration (wholeResource p) : ℝ) := by
  obtain ⟨d, ht, hd, sigma, hsub, hsuff, hu⟩ := hK p hne
  have hnov := supportNovel_empty_of_keeper_serves wholeResource calibration maintained sufficient
    usesToRealize tested C hfree hK hnon hunif d
  have hfl := individual_floor_of_holding_nothing_free wholeResource calibration maintained
    sufficient usesToRealize tested C eps hB05 hfree hC d ht hd hnov
  have hserve : ∀ e ∈ ({d} : Finset D), ∃ s : Set Record,
      s ⊆ maintained p ∧ sufficient p s e ∧ usesToRealize p e s := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨sigma, hsub, hsuff, hu⟩
  exact le_trans hfl (familyCost_le_bill wholeResource calibration maintained sufficient
    usesToRealize {d} p hserve)

/-- The floor on keeping a record under the family reading. -/
theorem bill_ge_floor_of_keeping_a_record_family [DecidableEq D] (tested : D → Prop) (C eps : ℝ)
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => R) (Record := fun _ => Record) (fun _ => wholeResource) (fun _ => calibration)
      (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize) (fun _ => tested)
      (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree wholeResource calibration maintained) (hC : 0 ≤ C)
    (hF : EveryRecordIsNeededForATestedFamily wholeResource calibration maintained sufficient
      usesToRealize tested C)
    (hnon : NothingSufficesWithoutARecord (P := P) sufficient)
    (hunif : ∃ eta : ℝ, 0 < eta ∧ ∀ d : D,
      eta ≤ familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (p : P) (hne : (maintained p).Nonempty) :
    eps ≤ (calibration (wholeResource p) : ℝ) :=
  bill_ge_floor_of_keeper_serves wholeResource calibration maintained sufficient usesToRealize tested
    C eps hB05 hfree hC
    (keeper_serves_of_family wholeResource calibration maintained sufficient usesToRealize tested C
      hF)
    hnon hunif p hne

/-- A record that a family needs (every protocol serving the family maintains it), kept by a protocol,
is needed in that protocol: no protocol that maintains only its other records serves the family. -/
theorem needed_for_family_of_sourceNeeds (p : P) (r : Record) (S : Finset D)
    (hr : r ∈ APFPaper5.K1.sourceNeeds maintained sufficient usesToRealize S) :
    ∀ q : P, maintained q ⊆ maintained p \ {r} →
      ¬ ∀ d ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained q ∧ sufficient q sigma d ∧ usesToRealize q d sigma := by
  intro q hsub hq
  exact (hsub (hr q hq)).2 rfl

/-- With nothing tested, the family reading fails as soon as some protocol keeps a record. -/
theorem not_family_of_nothing_tested (C : ℝ) (p : P) (r : Record) (hr : r ∈ maintained p) :
    ¬ EveryRecordIsNeededForATestedFamily wholeResource calibration maintained sufficient
      usesToRealize (fun _ : D => False) C := by
  intro h
  obtain ⟨S, ⟨e, he⟩, ht, _⟩ := h p r hr
  exact ht e he

end

end APFPaper1.Source
