/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_Worlds_tied_pair
title: A supplied world in which all eight declared forms hold, two different distinctions are each charged at the floor, and one combination of their sides is held by no state
inputs_revision: 2026-11-14.1
revision_note: "the eight declared forms" means the Lean forms as they stood at FOUNDATION_INPUTS revision 2026-10-04.1.
 World T does NOT meet B02 as revised at 2026-11-14.1 (world_T_fails_B02_r2, Thm_APFB02_r2_checks). It is the
 record that the sentence added to B02 does not follow from the earlier forms.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-13 23:32 HST ("2 needs to be derivable or something is missing from
 the 8"). Def_APFPaper5_Worlds_ThreeObjects. Def_APFPaper5_K1_RegionSymmetries (AllSidesHeld).
consumes_inputs: none as hypotheses. The eight declared forms are PROVED of supplied data, which certifies
 nothing about the physical inputs. A2's formal fidelity is not certified by this.
statement: (bill3_cases, one_le_cost3, world_T_floor) on the world's data every bill is 1 or 2, every family
 costs at least 1, and adding a support-novel distinction raises the family cost by at least 1.
 (eight_hold_of_three_objects, world_T_eight_hold) the eight declared forms hold together in World T.
 (world_T_tied, world_T_not_all_sides) no raw state reads dLow false and dHigh true, so not every combination
 of sides is held. (world_T_two_things) dLow is neither dHigh nor dHigh read the other way.
 (world_T_second_is_novel, world_T_second_pays_the_floor) dHigh is support-novel over dLow, and holding both
 costs at least 1 more than holding dLow.
reading: "every combination of sides is held by some potential state" does not follow from the eight declared
 forms, even where each distinction is separately charged and B05's floor applies with force.
not_claimed: that World T is a physical context; that the inputs as the author means them allow it; anything
 about holds or motion in this world.
-/
import Definitions.Def_APFPaper5_Worlds_ThreeObjects
import Definitions.Def_APFPaper5_K1_RegionSymmetries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper5.Worlds

open APFPaper1.Source

theorem bill3_cases (p : Proto3) :
    (p.val = [true, true] ∧ ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) = 2) ∨
    (p.val ≠ [true, true] ∧ ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) = 1) := by
  by_cases h : p.val = [true, true]
  · left
    refine ⟨h, ?_⟩
    simp [calib3, wholeRes3, h]
  · right
    refine ⟨h, ?_⟩
    simp [calib3, wholeRes3, h]

theorem mem_maint3_of_serves (p : Proto3) (S : Finset Dist3)
    (h : ∀ d ∈ S, ∃ sigma : Set Bool,
      sigma ⊆ maint3 () p ∧ suff3 () p sigma d ∧ uses3 () p d sigma)
    (d : Dist3) (hd : d ∈ S) : recOf d ∈ maint3 () p := by
  obtain ⟨sigma, hs, hsuff, _⟩ := h d hd
  exact hs hsuff

theorem pBoth_serves (S : Finset Dist3) : ∀ d ∈ S, ∃ sigma : Set Bool,
    sigma ⊆ maint3 () pBoth ∧ suff3 () pBoth sigma d ∧ uses3 () pBoth d sigma :=
  fun _ _ => ⟨maint3 () pBoth, fun _ h => h, Or.inl rfl, trivial⟩

theorem cost3_eq (S : Finset Dist3) : cost3 S = sInf (costSet3 S) := rfl

theorem costSet3_nonempty (S : Finset Dist3) : (costSet3 S).Nonempty :=
  ⟨_, pBoth, pBoth_serves S, rfl⟩

theorem one_le_of_mem_costSet3 (S : Finset Dist3) (c : ℝ) (hc : c ∈ costSet3 S) : 1 ≤ c := by
  obtain ⟨p, _, rfl⟩ := hc
  rcases bill3_cases p with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
    norm_num
  · rw [h]

theorem costSet3_bddBelow (S : Finset Dist3) : BddBelow (costSet3 S) :=
  ⟨1, fun c hc => one_le_of_mem_costSet3 S c hc⟩

theorem one_le_cost3 (S : Finset Dist3) : 1 ≤ cost3 S := by
  rw [cost3_eq]
  exact le_csInf (costSet3_nonempty S) (fun c hc => one_le_of_mem_costSet3 S c hc)

theorem world_T_floor (S : Finset Dist3) (d : Dist3)
    (hnov : supportNovel (wholeRes3 ()) (calib3 ()) (maint3 ()) (suff3 ()) (uses3 ()) S d) :
    (1 : ℝ) ≤ cost3 (insert d S) - cost3 S := by
  obtain ⟨eta, heta, hn⟩ := hnov
  have hn' : ∀ p : Proto3,
      (∀ e ∈ S, ∃ sigma : Set Bool,
        sigma ⊆ maint3 () p ∧ suff3 () p sigma e ∧ uses3 () p e sigma) →
      ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) ≤ cost3 S + eta →
      recOf d ∉ maint3 () p := by
    intro p hp hb hmem
    exact hn p hp hb ⟨maint3 () p, fun _ h => h, hmem⟩
  have h1 : sInf (costSet3 S) < 2 := by
    rw [← cost3_eq]
    by_contra h
    have h' : 2 ≤ cost3 S := not_lt.mp h
    refine hn' pBoth (pBoth_serves S) ?_ (Or.inl rfl)
    rcases bill3_cases pBoth with ⟨_, hb⟩ | ⟨hne, _⟩
    · rw [hb]
      linarith
    · exact absurd rfl hne
  have h2 : cost3 S ≤ 1 := by
    obtain ⟨c, ⟨p, hp, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (costSet3_nonempty S) h1
    rcases bill3_cases p with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [hb] at hc
      exact absurd hc (lt_irrefl _)
    · have hle : sInf (costSet3 S) ≤ ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) :=
        csInf_le (costSet3_bddBelow S) ⟨p, hp, rfl⟩
      rw [hb] at hle
      rw [cost3_eq]
      exact hle
  have h3 : 2 ≤ cost3 (insert d S) := by
    rw [cost3_eq]
    refine le_csInf (costSet3_nonempty _) ?_
    rintro c ⟨q, hq, rfl⟩
    rcases bill3_cases q with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [hb]
    · exfalso
      refine hn' q (fun e he => hq e (Finset.mem_insert_of_mem he)) ?_
        (mem_maint3_of_serves q _ hq d (Finset.mem_insert_self d S))
      rw [hb]
      have := one_le_cost3 S
      linarith
  linarith

theorem eight_hold_of_three_objects (Cont : Fin 3 → List Bool → Prop)
    (hinj : ∀ a b : Fin 3, Cont a = Cont b → a = b) (hstep : Cont 2 [true]) :
    EightHoldOn3 Cont := by
  have hdesc : ∀ f : APFB01.PhysicalState Cont → Prop,
      APFB01.Descends Cont (fun x : Fin 3 => f (APFB01.physicalClass Cont x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, pBoth, fun r => r ∈ maint3 () pBoth, fun _ h => h, Or.inl rfl, trivial⟩
    · intro x y h
      show d x = d y
      rw [hinj x y h]
    · refine ⟨(0 : Fin 3), (2 : Fin 3), ?_⟩
      show d 0 ≠ d 2
      rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    show 0 < cost3 {d}
    have := one_le_cost3 {d}
    linarith
  · intro g
    show (0 : ℝ) ≤ 2
    norm_num
  · rintro ⟨⟩
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    exact world_T_floor S d hnov
  · let dq : APFB01.PhysicalState Cont → Bool :=
      Quot.lift (fun x : Fin 3 => dHigh x) (fun a b h => by rw [hinj a b h])
    refine ⟨fun _ => {dq}, Set.univ, ?_⟩
    refine ⟨⟨(), ⟨APFB01.physicalClass Cont 2, {⟨dq, rfl⟩}, ?_⟩⟩, Set.mem_univ _,
      Finset.singleton_nonempty _, ?_, pLow, Set.mem_univ _, (2 : Fin 3), hstep⟩
    · intro d hd
      rw [Finset.mem_singleton.mp hd]
      rfl
    · refine le_trans (sInf_le ⟨pLow, Set.mem_univ _, rfl⟩) ?_
      have e : calib3 () (wholeRes3 () pLow) = 1 := by simp [calib3, wholeRes3, pLow]
      rw [e]
      exact ENNReal.coe_le_coe.mpr one_le_two
  · intro i
    exact ⟨rfl, fun G _ => le_refl _⟩
  · intro i
    exact ⟨APFB01.physicalClass Cont 2, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem contT_inj : ∀ a b : Fin 3, contT a = contT b → a = b := by
  intro a b h
  have h1 : contT a (List.replicate b.val true) = contT b (List.replicate b.val true) :=
    congrFun h _
  have h2 : contT a (List.replicate a.val true) = contT b (List.replicate a.val true) :=
    congrFun h _
  have e1 : b.val ≤ a.val := by
    have hb : contT b (List.replicate b.val true) := by
      show (List.replicate b.val true).length ≤ b.val
      rw [List.length_replicate]
    have ha : contT a (List.replicate b.val true) := by
      rw [h1]
      exact hb
    have ha' : (List.replicate b.val true).length ≤ a.val := ha
    rw [List.length_replicate] at ha'
    exact ha'
  have e2 : a.val ≤ b.val := by
    have ha : contT a (List.replicate a.val true) := by
      show (List.replicate a.val true).length ≤ a.val
      rw [List.length_replicate]
    have hb : contT b (List.replicate a.val true) := by
      rw [← h2]
      exact ha
    have hb' : (List.replicate a.val true).length ≤ b.val := hb
    rw [List.length_replicate] at hb'
    exact hb'
  exact Fin.ext (le_antisymm e2 e1)

theorem contT_step : contT 2 [true] := by
  show ([true] : List Bool).length ≤ (2 : Fin 3).val
  decide

theorem world_T_eight_hold : EightHoldOn3 contT :=
  eight_hold_of_three_objects contT contT_inj contT_step

theorem world_T_tied : ¬ ∃ x : Fin 3, dLow x = false ∧ dHigh x = true := by
  rintro ⟨x, h1, h2⟩
  have a := of_decide_eq_false h1
  have b := of_decide_eq_true h2
  omega

theorem world_T_two_things : dLow ≠ dHigh ∧ dLow ≠ (fun x => !(dHigh x)) :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 0) (by decide)⟩

theorem world_T_not_all_sides :
    ¬ APFPaper5.K1.AllSidesHeld (fun (b : Bool) (x : Fin 3) => if b then dHigh x else dLow x) := by
  intro h
  obtain ⟨x, hx⟩ := h (fun b => b)
  exact world_T_tied ⟨x, by simpa using hx false, by simpa using hx true⟩

theorem world_T_second_is_novel :
    supportNovel (wholeRes3 ()) (calib3 ()) (maint3 ()) (suff3 ()) (uses3 ())
      {(⟨dLow, Or.inl rfl⟩ : Dist3)} ⟨dHigh, Or.inr rfl⟩ := by
  refine ⟨1 / 2, by norm_num, fun p hp hb => ?_⟩
  rintro ⟨sigma, hs, hsuff⟩
  have hc : cost3 {(⟨dLow, Or.inl rfl⟩ : Dist3)} ≤ 1 := by
    have hle : sInf (costSet3 {(⟨dLow, Or.inl rfl⟩ : Dist3)})
        ≤ ((calib3 () (wholeRes3 () pLow) : NNReal) : ℝ) :=
      csInf_le (costSet3_bddBelow _) ⟨pLow, fun d hd => ⟨maint3 () pLow, fun _ h => h, by
        rw [Finset.mem_singleton.mp hd]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩, rfl⟩
    rcases bill3_cases pLow with ⟨hv, _⟩ | ⟨_, hb1⟩
    · exact absurd hv (by decide)
    · rw [hb1] at hle
      rw [cost3_eq]
      exact hle
  have hb' : ((calib3 () (wholeRes3 () p) : NNReal) : ℝ)
      ≤ cost3 {(⟨dLow, Or.inl rfl⟩ : Dist3)} + 1 / 2 := hb
  rcases bill3_cases p with ⟨_, h2⟩ | ⟨hne, _⟩
  · rw [h2] at hb'
    linarith
  · have m1 : recOf (⟨dLow, Or.inl rfl⟩ : Dist3) ∈ maint3 () p :=
      mem_maint3_of_serves p _ hp _ (Finset.mem_singleton_self _)
    have m2 : recOf (⟨dHigh, Or.inr rfl⟩ : Dist3) ∈ maint3 () p := hs hsuff
    rcases m1 with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact hne h
    · rcases m2 with h' | ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne h'
      · exact absurd h' (by decide)
      · rw [h] at h'
        exact absurd h' (by decide)
    · exact absurd h (by decide)

theorem world_T_second_pays_the_floor :
    (1 : ℝ) ≤ cost3 (insert (⟨dHigh, Or.inr rfl⟩ : Dist3) {(⟨dLow, Or.inl rfl⟩ : Dist3)})
      - cost3 {(⟨dLow, Or.inl rfl⟩ : Dist3)} :=
  world_T_floor _ _ world_T_second_is_novel

end APFPaper5.Worlds
