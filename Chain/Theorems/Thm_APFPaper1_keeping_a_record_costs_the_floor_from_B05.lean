/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-17; not
 gated, not reviewed, not released, not built on the build machine, in no bundle)
name: APFPaper1_keeping_a_record_costs_the_floor_from_B05
title: A pull-back. The narrow floor typed by records follows from the declared forms of B03 and B05 with "Holding nothing costs nothing", for protocols whose records each serve a tested distinction and whose sufficient support is used
inputs_revision: 2026-11-17.4
restated: 2026-11-17 20:13 HST, for bundle v52, at the author's word of 20:04 HST, "yes, thats perect", to this
 seat's question "Shall I push those two now and then build v52 with them aboard?"
 (RULING_push_the_two_then_build_v52_2026-11-17). HEADER ONLY. Every line after this comment is the file as
 in bundle v51 (sha256 9074c8429873f7b3f38ef7d24f1eeee6ac8d63db3e6dac100f0844ccdc7a6c74), kept in Old/ as
 Thm_APFPaper1_keeping_a_record_costs_the_floor_from_B05_pre-restating_v52_2026-11-17.lean. No declaration
 is changed. THE RESTATED BYTES ARE NOT RELEASED.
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
source: the author, 2026-11-17 15:52 HST: "lets take a stab at some pullbacks - any opportunities to derive
 or simplify these?" "These" are the four rulings carried as hypotheses of the K layer and not as inputs:
 the bill as a sum; the narrow floor; a record pins its side; no free gain.
 Consulted before writing (15:55 to 15:57 HST):
 - Paper 1 Supplement v9.28, 1675: the relation of the per-distinction floor to the per-realignment
   (transition) floor "is hypothesis-to-hypothesis, not derivation"; "No theorem in this supplement
   derives the transition floor from the distinction floor". 1816-1824: the marginal floor and support
   novelty. 1899: P4, the per-realignment floor, a hypothesis.
 - Codebank: apf/core.py, check_L_epsilon_star (333-350): the floor is MD's content, not a theorem of A1;
   read at the transition level it is the per-realignment floor, an identification "under that named
   reading, not a derivation". apf/class_transition.py:27, EPS_MIN.
 - Existing Lean: Thm_APFPaper1_holding_nothing_costs_nothing (individual_floor_of_holding_nothing_free:
   with B05 and holding nothing free, a tested distinction that is support-novel over nothing and within
   capacity alone costs at least eps); Thm_APFPaper1_familyCost_subadditive_of_join (familyCost_le_bill);
   Def_APFPaper1_NarrowFloorOnWords (the narrow floor by records and by sides, pass 107);
   Def_APFB06_FreeOnWords (a protocol maintains what its fragments keep, pass 105).
standing: ORDINARY MATHEMATICS ON SUPPLIED DATA. The declared forms of B03 and B05 are hypotheses here, as
 are "Holding nothing costs nothing" in this seat's form (HoldingNothingFree) and two bridging
 conditions that are NOT RULED and are not inputs:
 (a) SufficientSupportIsUsed: a protocol uses every sufficient set of records it maintains;
 (b) EveryRecordServes: every record a protocol maintains lies with a sufficient maintained set for some
     tested distinction that is within capacity alone.
statement:
 - (supportNovel_empty_of_pos) with holding nothing free and (a), a distinction of positive cost is
   support-novel over the empty family. So B03 supplies the guard that B05 asks for.
 - (bill_ge_floor_of_serves) with B05, holding nothing free and (a): a protocol that maintains a
   sufficient set for a tested distinction of positive cost, within capacity alone, bills at least eps.
 - (bill_ge_floor_of_maintains_a_record) with B03, B05, holding nothing free, (a) and (b): every protocol
   that maintains a record bills at least eps.
 - (protocol_that_keeps_a_record_bills_the_floor) the same on words, where a protocol maintains what its
   fragments keep: every protocol whose fragments keep a record bills at least eps. This is the narrow
   floor typed by records (MakingARecordCostsTheFloor of pass 107), for protocols.
 - (GainWorld.keeping_a_record_bills_the_floor_from_the_declared_forms) the hypotheses hold together in a
   supplied world that meets the eight declared forms: the gain world.
reading: the narrow floor typed by records is B05's floor read on a protocol. It is not a separate
 hypothesis where (a) and (b) hold. This does NOT derive the floor typed by sides (changing a recorded
 side costs the floor): that is the transition floor, which the Supplement says no theorem derives from
 the distinction floor, and which the moving, swap and gain worlds break.
not_claimed: (a) or (b); that every word of a context is a protocol of the class B05 speaks of; anything
 about a word that is not such a protocol; the floor by sides; pinning; no free gain; the bill as a sum.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived.
axioms: within propext, Classical.choice, Quot.sound. No sorry.
restated: 2026-11-17, for bundle v51. The author ruled at 16:03 HST that every record a protocol keeps is
 the record of some tested distinction, and used for it
 (RULING_every_record_a_protocol_keeps_is_a_tested_distinctions_and_used_for_it_2026-11-17). His ruling
 gives `EveryRecordServes`; the clause "within capacity alone" in it is this seat's. It does NOT give
 `SufficientSupportIsUsed`, which is wider than his sentence and stays NOT RULED. The derivation on his
 sentence as said is Thm_APFPaper1_keeping_a_record_costs_the_floor_under_the_ruling. Nothing else in this
 header is changed. Every byte after this comment is the byte of the file as first written.
-/
import Theorems.Thm_APFPaper1_holding_nothing_costs_nothing
import Theorems.Thm_APFPaper1_familyCost_subadditive_of_join
import Definitions.Def_APFB06_FreeOnWords
import Theorems.Thm_APFB06_gain_world
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open APFPaper1.Continuation

namespace APFPaper1.Source

section
variable {D P R Record : Type*}
variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- A protocol uses every sufficient set of records it maintains. NOT RULED. -/
def SufficientSupportIsUsed : Prop :=
  ∀ (p : P) (sigma : Set Record) (d : D), sigma ⊆ maintained p → sufficient p sigma d →
    usesToRealize p d sigma

/-- Every record a protocol maintains lies with a sufficient maintained set for some tested distinction
that is within capacity alone. NOT RULED. -/
def EveryRecordServes (tested : D → Prop) (C : ℝ) : Prop :=
  ∀ (p : P) (r : Record), r ∈ maintained p → ∃ d : D, tested d ∧
    familyAdmissible wholeResource calibration maintained sufficient usesToRealize C {d} ∧
    ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d

/-- With holding nothing free and sufficient support used, a distinction of positive cost is
support-novel over the empty family. -/
theorem supportNovel_empty_of_pos (hfree : HoldingNothingFree wholeResource calibration maintained)
    (huse : SufficientSupportIsUsed maintained sufficient usesToRealize) (d : D)
    (hpos : 0 < familyCost wholeResource calibration maintained sufficient usesToRealize {d}) :
    supportNovel wholeResource calibration maintained sufficient usesToRealize ∅ d := by
  have h0 := familyCost_empty_eq_zero wholeResource calibration maintained sufficient usesToRealize
    hfree
  refine ⟨familyCost wholeResource calibration maintained sufficient usesToRealize {d} / 2,
    half_pos hpos, ?_⟩
  intro p _ hbill
  rintro ⟨sigma, hsub, hsuff⟩
  have hserve : ∀ e ∈ ({d} : Finset D), ∃ s : Set Record,
      s ⊆ maintained p ∧ sufficient p s e ∧ usesToRealize p e s := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨sigma, hsub, hsuff, huse p sigma d hsub hsuff⟩
  have hle := familyCost_le_bill wholeResource calibration maintained sufficient usesToRealize {d} p
    hserve
  rw [h0, zero_add] at hbill
  linarith

/-- B05's floor read on a protocol: a protocol that maintains a sufficient set for a tested distinction
of positive cost, within capacity alone, bills at least eps. -/
theorem bill_ge_floor_of_serves [DecidableEq D] (tested : D → Prop) (C eps : ℝ)
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => R) (Record := fun _ => Record) (fun _ => wholeResource) (fun _ => calibration)
      (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize) (fun _ => tested)
      (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree wholeResource calibration maintained) (hC : 0 ≤ C)
    (huse : SufficientSupportIsUsed maintained sufficient usesToRealize)
    (d : D) (ht : tested d)
    (hd : familyAdmissible wholeResource calibration maintained sufficient usesToRealize C {d})
    (hpos : 0 < familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (p : P) (sigma : Set Record) (hsub : sigma ⊆ maintained p) (hsuff : sufficient p sigma d) :
    eps ≤ (calibration (wholeResource p) : ℝ) := by
  have hnov := supportNovel_empty_of_pos wholeResource calibration maintained sufficient
    usesToRealize hfree huse d hpos
  have hfl := individual_floor_of_holding_nothing_free wholeResource calibration maintained
    sufficient usesToRealize tested C eps hB05 hfree hC d ht hd hnov
  have hserve : ∀ e ∈ ({d} : Finset D), ∃ s : Set Record,
      s ⊆ maintained p ∧ sufficient p s e ∧ usesToRealize p e s := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    exact ⟨sigma, hsub, hsuff, huse p sigma d hsub hsuff⟩
  exact le_trans hfl (familyCost_le_bill wholeResource calibration maintained sufficient
    usesToRealize {d} p hserve)

/-- With B03, B05, holding nothing free and the two bridging conditions: every protocol that maintains
a record bills at least eps. -/
theorem bill_ge_floor_of_maintains_a_record [DecidableEq D] (tested : D → Prop) (C eps : ℝ)
    (hB03 : ∀ d : D,
      0 < familyCost wholeResource calibration maintained sufficient usesToRealize {d})
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D) (P := fun _ => P)
      (R := fun _ => R) (Record := fun _ => Record) (fun _ => wholeResource) (fun _ => calibration)
      (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize) (fun _ => tested)
      (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree wholeResource calibration maintained) (hC : 0 ≤ C)
    (huse : SufficientSupportIsUsed maintained sufficient usesToRealize)
    (hrec : EveryRecordServes wholeResource calibration maintained sufficient usesToRealize tested C)
    (p : P) (hne : (maintained p).Nonempty) :
    eps ≤ (calibration (wholeResource p) : ℝ) := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨d, ht, hd, sigma, hsub, hsuff⟩ := hrec p r hr
  exact bill_ge_floor_of_serves wholeResource calibration maintained sufficient usesToRealize tested
    C eps hB05 hfree hC huse d ht hd (hB03 d) p sigma hsub hsuff

end

end APFPaper1.Source

/-! ### On words -/

namespace APFPaper1.NarrowOnWords

open APFPaper1.Source

universe uC uF uK
variable {Context : Type uC} {Frag : Context → Context → Type uF}
  {Rec : Context → Type uK} [∀ g, DecidableEq (Rec g)]

/-- The narrow floor typed by records, for protocols: where a protocol maintains what its fragments
keep, every protocol whose fragments keep a record bills at least eps. -/
theorem protocol_that_keeps_a_record_bills_the_floor (g : Context) {R D : Type*} [DecidableEq D]
    (protocols : Set (WordFrom Frag g))
    (resource : WordFrom Frag g → R) (calibration : R → NNReal)
    (maintained : {p : WordFrom Frag g // p ∈ protocols} → Set (Rec g))
    (sufficient : {p : WordFrom Frag g // p ∈ protocols} → Set (Rec g) → D → Prop)
    (usesToRealize : {p : WordFrom Frag g // p ∈ protocols} → D → Set (Rec g) → Prop)
    (keptFrag : (g h k : Context) → Frag h k → Finset (Rec g))
    (tested : D → Prop) (C eps : ℝ)
    (hmaint : ∀ p : {p : WordFrom Frag g // p ∈ protocols},
      maintained p = (↑(keptByFragments keptFrag g p.val.2) : Set (Rec g)))
    (hB03 : ∀ d : D, 0 < familyCost
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
      sufficient usesToRealize {d})
    (hB05 : APFB05.MarginalFloor (Context := Unit) (D := fun _ => D)
      (P := fun _ => {p : WordFrom Frag g // p ∈ protocols})
      (R := fun _ => R) (Record := fun _ => Rec g) (fun _ p => resource p.val)
      (fun _ => calibration) (fun _ => maintained) (fun _ => sufficient) (fun _ => usesToRealize)
      (fun _ => tested) (fun _ => C) (fun _ => eps))
    (hfree : HoldingNothingFree
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained)
    (hC : 0 ≤ C)
    (huse : SufficientSupportIsUsed maintained sufficient usesToRealize)
    (hrec : EveryRecordServes
      (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
      sufficient usesToRealize tested C)
    (p : {p : WordFrom Frag g // p ∈ protocols})
    (hk : keptByFragments keptFrag g p.val.2 ≠ ∅) :
    eps ≤ (calibration (resource p.val) : ℝ) := by
  have hne : (maintained p).Nonempty := by
    rw [hmaint p]
    exact Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hk)
  exact bill_ge_floor_of_maintains_a_record
    (fun p : {p : WordFrom Frag g // p ∈ protocols} => resource p.val) calibration maintained
    sufficient usesToRealize tested C eps hB03 hB05 hfree hC huse hrec p hne

end APFPaper1.NarrowOnWords

/-! ### The hypotheses hold together: the gain world -/

namespace APFB06.GainWorld

open APFPaper1.Source

theorem holding_nothing_free : HoldingNothingFree (wholeRes ()) (calibration ()) (maint ()) := by
  refine ⟨pOf [], ?_, ?_⟩
  · rw [hkept, keptP_pOf]
    simp
  · rw [hbill, keptP_pOf]
    simp

theorem every_record_serves :
    EveryRecordServes (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      (fun _ : Dist => True) 2 := by
  intro p r hr
  have hadm : ∀ d : Dist, familyAdmissible (wholeRes ()) (calibration ()) (maint ()) (suff ())
      (uses ()) 2 {d} := by
    intro d
    refine ⟨⟨pAR, fun e _ => ⟨maint () pAR, fun _ h => h, all_in_pAR _, trivial⟩⟩, ?_⟩
    show fcost {d} ≤ 2
    rw [cost_single]
    norm_num
  cases r with
  | ra => exact ⟨dAd, trivial, hadm dAd, maint () p, fun _ h => h, hr⟩
  | rr => exact ⟨dRd, trivial, hadm dRd, maint () p, fun _ h => h, hr⟩

/-- In the gain world the floor on keeping a record follows from the declared forms by the theorem
above: its hypotheses hold together in a world that meets the eight declared forms. -/
theorem keeping_a_record_bills_the_floor_from_the_declared_forms (p : Pr ())
    (hne : (maint () p).Nonempty) : (1 : ℝ) ≤ (calibration () (wholeRes () p) : ℝ) :=
  bill_ge_floor_of_maintains_a_record (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
    (fun _ : Dist => True) 2 1
    (fun d => by
      show 0 < fcost {d}
      rw [cost_single]
      exact one_pos)
    (fun _ => ⟨one_pos, fun S d _ _ _ hnov => floor_holds S d hnov⟩)
    holding_nothing_free (by norm_num) (fun _ _ _ _ _ => trivial) every_record_serves p hne

end APFB06.GainWorld
