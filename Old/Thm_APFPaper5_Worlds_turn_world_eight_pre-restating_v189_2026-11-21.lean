/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_turn_world_eight
title: The turn world meets the eight declared forms, B02 as revised, the extensional joint class on the physical domain and the held-relation reading, on the same data on which a hold moves
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_TurnWorld). The declared forms of FOUNDATION_INPUTS.json B01 to
 B07b, B02 in the revised form (APFB02.B02SourceMeaning_r2). The other Claude seat's definitions, copied
 unchanged from its bundle v6: Def_APFB06_ExtensionalJoint, Def_APFB06_PhysicalDomain,
 Def_APFB06_AlignmentHoldsRelation (the joint-class reading of 2026-11-13 and the held-relation reading of
 2026-11-13 17:23 HST, as that seat typed them). The author, 2026-11-14 15:48 HST: "Yes".
consumes_inputs: none as hypotheses. Declared forms and readings are PROVED of supplied data, which certifies
 nothing about the physical inputs.
statement: (eight_hold) on the data of the turn world: B01 for facts read on the quotient; B02 as revised;
 B03; B04 with capacity 2; B05 with floor 1; B06 at the extensional joint class on the physical domain, for
 the occupant's alignment carrying dA and dR; A2 and BW with one admissible configuration.
 (alignment_holds_relation) the occupant's alignment holds a relation: dR is support-novel over dA.
 (wBoth_serves, occupant_runs_wBoth) the protocol that keeps both records serves every family of tasks and
 is admitted at the occupant.
reading: with Thm_APFPaper5_Worlds_turn_world_readings this is one supplied world for the eight declared
 forms, B02's second sentence, the joint-class and held-relation readings, the four record sentences, "told
 apart", the two hold readings, and a hold that moves the occupant. The readings do not clash with one
 another or with a hold that moves.
not_claimed: that any reading is true; that the world is a physical context. A2 and BW hold with one
 admissible configuration. The region has two distinctions, so the continuity clause as re-read (a
 statement about regions of growing size) is not exercised. The other seat's sentence that capacity does
 not shrink along a word is empty with one context.
-/
import Theorems.Thm_APFPaper5_Worlds_turn_world_readings
import Definitions.Def_APFB06_AlignmentHoldsRelation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.TurnWorld

theorem wBoth_serves (S : Finset (APFB06.Task (K ()) (D ()))) :
    (⟨wBoth, Set.mem_univ _⟩ : Proto ()) ∈ J () S :=
  fun _ _ => ⟨maint () ⟨wBoth, Set.mem_univ _⟩, subset_rfl,
    fun r _ => Finset.mem_coe.mpr (mem_kept_wBoth r), trivial⟩

theorem occupant_runs_wBoth : K () occ wBoth :=
  ⟨⟨occ, ⟨occ, ⟨rfl, rfl⟩, (executes_single Fr.rr occ occ).mpr ⟨rfl, rfl⟩⟩⟩, budget _ _⟩

theorem card_need (d : Dist) : (need d).card = 1 := Finset.card_singleton _

theorem eight_hold : EightHold := by
  have hdesc : ∀ f : APFB01.PhysicalState (K ()) → Prop,
      APFB01.Descends (K ()) (fun x : St => f (APFB01.physicalClass (K ()) x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ⟨?_, fun _ => every_combination_held⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ d
    refine ⟨fun x y h => by rw [profile_inj x y h], ?_, ⟨wordOfSet (need d), Set.mem_univ _⟩,
      (↑(need d) : Set Rec), ?_, subset_rfl, trivial⟩
    · obtain ⟨d, hd⟩ := d
      rcases hd with rfl | rfl
      · exact ⟨(true, true), (false, true), by decide⟩
      · exact ⟨(true, true), (true, false), by decide⟩
    · intro r hr
      show r ∈ (↑(kept () (wordOfSet (need d))) : Set Rec)
      rw [kept_wordOfSet]
      exact hr
  · rintro ⟨⟩ d
    show 0 < APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
      {d}
    rw [cost_eq_card, Finset.singleton_biUnion, card_need]
    norm_num
  · intro g
    show (0 : ℝ) ≤ 2
    norm_num
  · rintro ⟨⟩
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    have hnot : ¬ need d ⊆ S.biUnion need := by
      intro hsub
      obtain ⟨eta, heta, h⟩ := hnov
      obtain ⟨p, hk, hp⟩ := available S
      refine h p hp ?_ ⟨maint () p, subset_rfl, ?_⟩
      · rw [cost_eq_card]
        show (((kept () p.val).card : NNReal) : ℝ) ≤ ((S.biUnion need).card : ℝ) + eta
        rw [hk, NNReal.coe_natCast]
        linarith
      · show (↑(need d) : Set Rec) ⊆ (↑(kept () p.val) : Set Rec)
        rw [hk]
        exact Finset.coe_subset.mpr hsub
    have hr : d.val (true, false) ∉ S.biUnion need := fun hmem =>
      hnot (Finset.singleton_subset_iff.mpr hmem)
    have hcard : (need d ∪ S.biUnion need).card = (S.biUnion need).card + 1 := by
      show (({d.val (true, false)} : Finset Rec) ∪ S.biUnion need).card = _
      rw [← Finset.insert_eq, Finset.card_insert_of_notMem hr]
    show (1 : ℝ) ≤
      APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ())
          (insert d S)
        - APFPaper1.Source.familyCost (wholeRes ()) (calibration ()) (maint ()) (suff ()) (uses ()) S
    rw [cost_eq_card, cost_eq_card, Finset.biUnion_insert, hcard]
    push_cast
    linarith
  · refine ⟨⟨(), align⟩, Set.mem_singleton _, ?_, ?_, ⟨wBoth, Set.mem_univ _⟩, wBoth_serves _, occ,
      occupant_runs_wBoth⟩
    · exact Finset.map_nonempty.mpr ⟨dAd, Finset.mem_insert_self _ _⟩
    · refine le_trans (sInf_le ⟨⟨wBoth, Set.mem_univ _⟩, wBoth_serves _, rfl⟩) ?_
      exact ENNReal.coe_le_coe.mpr (budget () wBoth)
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ()) occ, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem dRd_ne_dAd : dRd ≠ dAd := by
  intro e
  have h : dRd.val (true, false) = dAd.val (true, false) := by rw [e]
  exact Bool.noConfusion h

theorem alignment_holds_relation :
    APFB06.AlignmentHoldsRelation (K ()) (Delta ()) (hresp ()) (wholeRes ()) (calibration ())
      (maint ()) (suff ()) (uses ()) (fun _ => True) align := by
  refine ⟨{dAd}, dRd, Finset.singleton_nonempty _, fun h => dRd_ne_dAd (Finset.mem_singleton.mp h),
    ?_, trivial, ?_⟩
  · intro d _
    show d ∈ carriedTasks.map (APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).toEmbedding
    refine Finset.mem_map.mpr ⟨(APFB06.taskEquiv (K ()) (Delta ()) (hresp ())).symm d,
      Finset.mem_map.mpr ⟨d, ?_, rfl⟩, Equiv.apply_symm_apply _ d⟩
    obtain ⟨d, hd⟩ := d
    rcases hd with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine ⟨1 / 2, by norm_num, fun p hp hbill hex => ?_⟩
    obtain ⟨sigma, hsig, hsuf⟩ := hex
    obtain ⟨s1, hs1, hsuf1, _⟩ := hp dAd (Finset.mem_singleton_self _)
    have ht : true ∈ kept () p.val :=
      Finset.mem_coe.mp (hs1 (hsuf1 (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
    have hf : false ∈ kept () p.val :=
      Finset.mem_coe.mp (hsig (hsuf (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
    have huniv : kept () p.val = Finset.univ :=
      Finset.eq_univ_of_forall fun r => by
        cases r
        · exact hf
        · exact ht
    have hcard : (kept () p.val).card = 2 := by
      rw [huniv, Finset.card_univ, Fintype.card_bool]
    rw [cost_eq_card, Finset.singleton_biUnion, card_need] at hbill
    have hb : (((kept () p.val).card : NNReal) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 / 2 := hbill
    rw [NNReal.coe_natCast, hcard] at hb
    norm_num at hb

end APFPaper5.Worlds.TurnWorld
