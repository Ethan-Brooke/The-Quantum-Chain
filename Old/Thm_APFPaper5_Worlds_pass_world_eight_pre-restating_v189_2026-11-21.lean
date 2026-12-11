/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_pass_world_eight
title: The pass world meets the eight declared forms at both contexts, B02 as revised, with the occupant at either context, and each occupant's alignment holds a relation
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: supplied data (Def_APFPaper5_Worlds_PassWorld). The declared forms of FOUNDATION_INPUTS.json B01 to
 B07b, B02 in the revised form (APFB02.B02SourceMeaning_r2). The other Claude seat's definitions, copied
 unchanged from its bundle v6: Def_APFB06_ExtensionalJoint, Def_APFB06_PhysicalDomain,
 Def_APFB06_AlignmentHoldsRelation. The author, 2026-11-14 16:34 HST: "Let's build this world".
consumes_inputs: none as hypotheses. Declared forms and readings are PROVED of supplied data, which certifies
 nothing about the physical inputs.
statement: (eight_hold) for either value of `ret` and either context g: with the one actual alignment taken
 to be the occupant of g (the mark at g, the pool held, both carried), the eight declared forms hold on the
 data of the pass world, B02 in its revised form, B01 to B05 at both contexts, B06 at the extensional
 joint class on the physical domain, A2 and BW with one admissible configuration at each context.
 (alignment_holds_relation) that occupant's alignment holds a relation: the pool is support-novel over the
 mark. (wBoth_serves, occupant_runs_wBoth) the protocol that keeps both records serves every family of
 tasks and is admitted at the occupant.
reading: the eight forms hold with the occupant at A (before a pass) and with the occupant at B (after it),
 and whether or not the way back is admitted.
not_claimed: that the forms say anything about the pass. They hold of each snapshot separately; nothing in
 the declared forms relates the alignment before to the alignment after. A2 and BW hold with one admissible
 configuration at each context.
-/
import Theorems.Thm_APFPaper5_Worlds_pass_world_readings
import Definitions.Def_APFB06_AlignmentHoldsRelation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation

namespace APFPaper5.Worlds.PassWorld

theorem wBoth_serves (ret : Bool) (g : Ctx) (S : Finset (APFB06.Task (K ret g) (D ret g))) :
    (⟨wBoth g, Set.mem_univ _⟩ : Proto g) ∈ J ret g S :=
  fun _ _ => ⟨maint g ⟨wBoth g, Set.mem_univ _⟩, subset_rfl,
    fun r _ => Finset.mem_coe.mpr (mem_kept_wBoth g r), trivial⟩

theorem occupant_runs_wBoth (ret : Bool) (g : Ctx) : K ret g (occ g) (wBoth g) :=
  ⟨⟨occ g, ⟨occ g, ⟨⟨rfl, here_occ g⟩, rfl⟩,
    (executes_single ret g g Fr.rs (occ g) (occ g)).mpr ⟨⟨rfl, dS_occ g⟩, rfl⟩⟩⟩, budget _ _⟩

theorem card_need {g : Ctx} (d : Dist g) : (need d).card = 1 := Finset.card_singleton _

theorem here_markOnly (g : Ctx) : here g (markOnly g) = true := by
  cases g <;> rfl

theorem dS_markOnly (g : Ctx) : dS (markOnly g) = false := by
  cases g <;> rfl

theorem eight_hold (ret : Bool) (g : Ctx) : EightHold ret {⟨g, align ret g⟩} := by
  have hdesc : ∀ (k : Ctx) (f : APFB01.PhysicalState (K ret k) → Prop),
      APFB01.Descends (K ret k) (fun x : G => f (APFB01.physicalClass (K ret k) x)) :=
    fun k f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨fun k => ⟨hdesc k, hdesc k, hdesc k, hdesc k⟩,
    ⟨?_, fun k => every_combination_held k⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k d
    refine ⟨fun x y h => by rw [profile_inj ret k x y h], ?_, ⟨wordOfSet k (need d), Set.mem_univ _⟩,
      (↑(need d) : Set Rec), ?_, subset_rfl, trivial⟩
    · obtain ⟨d, hd⟩ := d
      rcases hd with rfl | rfl
      · exact ⟨(true, true), (false, true), by cases k <;> decide⟩
      · exact ⟨(true, true), (true, false), by show (true : Bool) ≠ false; decide⟩
    · intro r hr
      show r ∈ (↑(kept k (wordOfSet k (need d))) : Set Rec)
      rw [kept_wordOfSet]
      exact hr
  · intro k d
    show 0 < APFPaper1.Source.familyCost (wholeRes k) (calibration k) (maint k) (suff k) (uses k) {d}
    rw [cost_eq_card, Finset.singleton_biUnion, card_need]
    norm_num
  · intro k
    show (0 : ℝ) ≤ 2
    norm_num
  · intro k
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    have hnot : ¬ need d ⊆ S.biUnion need := by
      intro hsub
      obtain ⟨eta, heta, h⟩ := hnov
      obtain ⟨p, hk, hp⟩ := available k S
      refine h p hp ?_ ⟨maint k p, subset_rfl, ?_⟩
      · rw [cost_eq_card]
        show (((kept k p.val).card : NNReal) : ℝ) ≤ ((S.biUnion need).card : ℝ) + eta
        rw [hk, NNReal.coe_natCast]
        linarith
      · show (↑(need d) : Set Rec) ⊆ (↑(kept k p.val) : Set Rec)
        rw [hk]
        exact Finset.coe_subset.mpr hsub
    have hr : d.val (markOnly k) ∉ S.biUnion need := fun hmem =>
      hnot (Finset.singleton_subset_iff.mpr hmem)
    have hcard : (need d ∪ S.biUnion need).card = (S.biUnion need).card + 1 := by
      show (({d.val (markOnly k)} : Finset Rec) ∪ S.biUnion need).card = _
      rw [← Finset.insert_eq, Finset.card_insert_of_notMem hr]
    show (1 : ℝ) ≤
      APFPaper1.Source.familyCost (wholeRes k) (calibration k) (maint k) (suff k) (uses k)
          (insert d S)
        - APFPaper1.Source.familyCost (wholeRes k) (calibration k) (maint k) (suff k) (uses k) S
    rw [cost_eq_card, cost_eq_card, Finset.biUnion_insert, hcard]
    push_cast
    linarith
  · refine ⟨⟨g, align ret g⟩, Set.mem_singleton _, ?_, ?_, ⟨wBoth g, Set.mem_univ _⟩,
      wBoth_serves ret g _, occ g, occupant_runs_wBoth ret g⟩
    · exact Finset.map_nonempty.mpr ⟨dMd g, Finset.mem_insert_self _ _⟩
    · refine le_trans (sInf_le ⟨⟨wBoth g, Set.mem_univ _⟩, wBoth_serves ret g _, rfl⟩) ?_
      exact ENNReal.coe_le_coe.mpr (budget g (wBoth g))
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass (K ret i) (occ i), ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem dSd_ne_dMd (g : Ctx) : dSd g ≠ dMd g := by
  intro e
  have h : (dSd g).val (markOnly g) = (dMd g).val (markOnly g) := by rw [e]
  have h' : dS (markOnly g) = here g (markOnly g) := h
  rw [dS_markOnly, here_markOnly] at h'
  exact Bool.noConfusion h'

theorem alignment_holds_relation (ret : Bool) (g : Ctx) :
    APFB06.AlignmentHoldsRelation (K ret g) (Delta g) (hresp ret g) (wholeRes g) (calibration g)
      (maint g) (suff g) (uses g) (fun _ => True) (align ret g) := by
  refine ⟨{dMd g}, dSd g, Finset.singleton_nonempty _,
    fun h => dSd_ne_dMd g (Finset.mem_singleton.mp h), ?_, trivial, ?_⟩
  · intro d _
    show d ∈ (carriedTasks ret g).map (APFB06.taskEquiv (K ret g) (Delta g) (hresp ret g)).toEmbedding
    refine Finset.mem_map.mpr ⟨(APFB06.taskEquiv (K ret g) (Delta g) (hresp ret g)).symm d,
      Finset.mem_map.mpr ⟨d, ?_, rfl⟩, Equiv.apply_symm_apply _ d⟩
    obtain ⟨d, hd⟩ := d
    rcases hd with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · refine ⟨1 / 2, by norm_num, fun p hp hbill hex => ?_⟩
    obtain ⟨sigma, hsig, hsuf⟩ := hex
    obtain ⟨s1, hs1, hsuf1, _⟩ := hp (dMd g) (Finset.mem_singleton_self _)
    have ht0 : here g (markOnly g) ∈ kept g p.val :=
      Finset.mem_coe.mp (hs1 (hsuf1 (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
    have hf0 : dS (markOnly g) ∈ kept g p.val :=
      Finset.mem_coe.mp (hsig (hsuf (Finset.mem_coe.mpr (Finset.mem_singleton_self _))))
    rw [here_markOnly] at ht0
    rw [dS_markOnly] at hf0
    have huniv : kept g p.val = Finset.univ :=
      Finset.eq_univ_of_forall fun r => by
        cases r
        · exact hf0
        · exact ht0
    have hcard : (kept g p.val).card = 2 := by
      rw [huniv, Finset.card_univ, Fintype.card_bool]
    rw [cost_eq_card, Finset.singleton_biUnion, card_need] at hbill
    have hb : (((kept g p.val).card : NNReal) : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 / 2 := hbill
    rw [NNReal.coe_natCast, hcard] at hb
    norm_num at hb

end APFPaper5.Worlds.PassWorld
