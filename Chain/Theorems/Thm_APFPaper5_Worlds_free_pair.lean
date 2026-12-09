/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFPaper5_Worlds_free_pair
title: A supplied world in which all eight declared forms and the candidate clause hold together, with two distinctions each charged at the floor and every combination of their sides held
inputs_revision: 2026-11-14.1
revision_note: "the eight declared forms" means the Lean forms as they stood at FOUNDATION_INPUTS revision 2026-10-04.1.
 World C also meets B02 as revised at 2026-11-14.1 (world_C_meets_B02_r2, Thm_APFB02_r2_checks).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's question of 2026-11-14 02:38 HST. Def_APFPaper5_Worlds_FourObjects.
 Def_APFB05_FreeWhereNovel. Thm_APFPaper5_Worlds_tied_pair (the proofs for World T, carried over to four raw
 states).
consumes_inputs: none as hypotheses. The eight declared forms are PROVED of supplied data, which certifies
 nothing about the physical inputs. A2's formal fidelity is not certified by this.
statement: (world_C_floor, eight_hold_of_four_objects, world_C_eight_hold) the eight declared forms hold
 together in World C. (world_C_second_is_novel, world_C_second_pays_the_floor) dB is support-novel over dA and
 holding both costs at least 1 more than holding dA. (world_C_all_sides) every combination of sides of dA and
 dB is held by some raw state. (world_C_free_where_novel) the candidate clause holds in World C with "new"
 read as B05's support novelty.
reading: the eight declared forms together with the candidate clause are met by a world, and not vacuously.
not_claimed: that World C is a physical context; anything about holds or motion in this world.
-/
import Definitions.Def_APFPaper5_Worlds_FourObjects
import Definitions.Def_APFB05_FreeWhereNovel
import Theorems.Thm_APFPaper5_Worlds_tied_pair

set_option autoImplicit false
namespace APFPaper5.Worlds

open APFPaper1.Source

theorem mem_maint4_of_serves (p : Proto3) (S : Finset Dist4)
    (h : ∀ d ∈ S, ∃ sigma : Set Bool,
      sigma ⊆ maint3 () p ∧ suff4 () p sigma d ∧ uses4 () p d sigma)
    (d : Dist4) (hd : d ∈ S) : recOf4 d ∈ maint3 () p := by
  obtain ⟨sigma, hs, hsuff, _⟩ := h d hd
  exact hs hsuff

theorem pBoth_serves4 (S : Finset Dist4) : ∀ d ∈ S, ∃ sigma : Set Bool,
    sigma ⊆ maint3 () pBoth ∧ suff4 () pBoth sigma d ∧ uses4 () pBoth d sigma :=
  fun _ _ => ⟨maint3 () pBoth, fun _ h => h, Or.inl rfl, trivial⟩

theorem cost4_eq (S : Finset Dist4) : cost4 S = sInf (costSet4 S) := rfl

theorem costSet4_nonempty (S : Finset Dist4) : (costSet4 S).Nonempty :=
  ⟨_, pBoth, pBoth_serves4 S, rfl⟩

theorem one_le_of_mem_costSet4 (S : Finset Dist4) (c : ℝ) (hc : c ∈ costSet4 S) : 1 ≤ c := by
  obtain ⟨p, _, rfl⟩ := hc
  rcases bill3_cases p with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]
    norm_num
  · rw [h]

theorem costSet4_bddBelow (S : Finset Dist4) : BddBelow (costSet4 S) :=
  ⟨1, fun c hc => one_le_of_mem_costSet4 S c hc⟩

theorem one_le_cost4 (S : Finset Dist4) : 1 ≤ cost4 S := by
  rw [cost4_eq]
  exact le_csInf (costSet4_nonempty S) (fun c hc => one_le_of_mem_costSet4 S c hc)

theorem world_C_floor (S : Finset Dist4) (d : Dist4)
    (hnov : supportNovel (wholeRes3 ()) (calib3 ()) (maint3 ()) (suff4 ()) (uses4 ()) S d) :
    (1 : ℝ) ≤ cost4 (insert d S) - cost4 S := by
  obtain ⟨eta, heta, hn⟩ := hnov
  have hn' : ∀ p : Proto3,
      (∀ e ∈ S, ∃ sigma : Set Bool,
        sigma ⊆ maint3 () p ∧ suff4 () p sigma e ∧ uses4 () p e sigma) →
      ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) ≤ cost4 S + eta →
      recOf4 d ∉ maint3 () p := by
    intro p hp hb hmem
    exact hn p hp hb ⟨maint3 () p, fun _ h => h, hmem⟩
  have h1 : sInf (costSet4 S) < 2 := by
    rw [← cost4_eq]
    by_contra h
    have h' : 2 ≤ cost4 S := not_lt.mp h
    refine hn' pBoth (pBoth_serves4 S) ?_ (Or.inl rfl)
    rcases bill3_cases pBoth with ⟨_, hb⟩ | ⟨hne, _⟩
    · rw [hb]
      linarith
    · exact absurd rfl hne
  have h2 : cost4 S ≤ 1 := by
    obtain ⟨c, ⟨p, hp, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (costSet4_nonempty S) h1
    rcases bill3_cases p with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [hb] at hc
      exact absurd hc (lt_irrefl _)
    · have hle : sInf (costSet4 S) ≤ ((calib3 () (wholeRes3 () p) : NNReal) : ℝ) :=
        csInf_le (costSet4_bddBelow S) ⟨p, hp, rfl⟩
      rw [hb] at hle
      rw [cost4_eq]
      exact hle
  have h3 : 2 ≤ cost4 (insert d S) := by
    rw [cost4_eq]
    refine le_csInf (costSet4_nonempty _) ?_
    rintro c ⟨q, hq, rfl⟩
    rcases bill3_cases q with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [hb]
    · exfalso
      refine hn' q (fun e he => hq e (Finset.mem_insert_of_mem he)) ?_
        (mem_maint4_of_serves q _ hq d (Finset.mem_insert_self d S))
      rw [hb]
      have := one_le_cost4 S
      linarith
  linarith

theorem eight_hold_of_four_objects (Cont : Fin 4 → List Bool → Prop)
    (hinj : ∀ a b : Fin 4, Cont a = Cont b → a = b) (hstep : Cont 3 [true]) :
    EightHoldOn4 Cont := by
  have hdesc : ∀ f : APFB01.PhysicalState Cont → Prop,
      APFB01.Descends Cont (fun x : Fin 4 => f (APFB01.physicalClass Cont x)) :=
    fun f => ⟨f, fun x => Iff.rfl⟩
  refine ⟨⟨hdesc, hdesc, hdesc, hdesc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ ⟨d, hd⟩
    refine ⟨?_, ?_, pBoth, fun r => r ∈ maint3 () pBoth, fun _ h => h, Or.inl rfl, trivial⟩
    · intro x y h
      show d x = d y
      rw [hinj x y h]
    · refine ⟨(0 : Fin 4), (3 : Fin 4), ?_⟩
      show d 0 ≠ d 3
      rcases hd with rfl | rfl <;> decide
  · rintro ⟨⟩ d
    show 0 < cost4 {d}
    have := one_le_cost4 {d}
    linarith
  · intro g
    show (0 : ℝ) ≤ 2
    norm_num
  · rintro ⟨⟩
    refine ⟨by norm_num, fun S d _ _ _ hnov => ?_⟩
    exact world_C_floor S d hnov
  · let dq : APFB01.PhysicalState Cont → Bool :=
      Quot.lift (fun x : Fin 4 => dB x) (fun a b h => by rw [hinj a b h])
    refine ⟨fun _ => {dq}, Set.univ, ?_⟩
    refine ⟨⟨(), ⟨APFB01.physicalClass Cont 3, {⟨dq, rfl⟩}, ?_⟩⟩, Set.mem_univ _,
      Finset.singleton_nonempty _, ?_, pLow, Set.mem_univ _, (3 : Fin 4), hstep⟩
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
    exact ⟨APFB01.physicalClass Cont 3, ⟨rfl, fun H _ => le_refl _⟩, fun H hH => hH.1⟩

theorem contC_inj : ∀ a b : Fin 4, contC a = contC b → a = b := by
  intro a b h
  have h1 : contC a (List.replicate b.val true) = contC b (List.replicate b.val true) :=
    congrFun h _
  have h2 : contC a (List.replicate a.val true) = contC b (List.replicate a.val true) :=
    congrFun h _
  have e1 : b.val ≤ a.val := by
    have hb : contC b (List.replicate b.val true) := by
      show (List.replicate b.val true).length ≤ b.val
      rw [List.length_replicate]
    have ha : contC a (List.replicate b.val true) := by
      rw [h1]
      exact hb
    have ha' : (List.replicate b.val true).length ≤ a.val := ha
    rw [List.length_replicate] at ha'
    exact ha'
  have e2 : a.val ≤ b.val := by
    have ha : contC a (List.replicate a.val true) := by
      show (List.replicate a.val true).length ≤ a.val
      rw [List.length_replicate]
    have hb : contC b (List.replicate a.val true) := by
      rw [← h2]
      exact ha
    have hb' : (List.replicate a.val true).length ≤ b.val := hb
    rw [List.length_replicate] at hb'
    exact hb'
  exact Fin.ext (le_antisymm e2 e1)

theorem contC_step : contC 3 [true] := by
  show ([true] : List Bool).length ≤ (3 : Fin 4).val
  decide

theorem world_C_eight_hold : EightHoldOn4 contC :=
  eight_hold_of_four_objects contC contC_inj contC_step

theorem world_C_second_is_novel :
    supportNovel (wholeRes3 ()) (calib3 ()) (maint3 ()) (suff4 ()) (uses4 ())
      {(⟨dA, Or.inl rfl⟩ : Dist4)} ⟨dB, Or.inr rfl⟩ := by
  refine ⟨1 / 2, by norm_num, fun p hp hb => ?_⟩
  rintro ⟨sigma, hs, hsuff⟩
  have hc : cost4 {(⟨dA, Or.inl rfl⟩ : Dist4)} ≤ 1 := by
    have hle : sInf (costSet4 {(⟨dA, Or.inl rfl⟩ : Dist4)})
        ≤ ((calib3 () (wholeRes3 () pLow) : NNReal) : ℝ) :=
      csInf_le (costSet4_bddBelow _) ⟨pLow, fun d hd => ⟨maint3 () pLow, fun _ h => h, by
        rw [Finset.mem_singleton.mp hd]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩), trivial⟩, rfl⟩
    rcases bill3_cases pLow with ⟨hv, _⟩ | ⟨_, hb1⟩
    · exact absurd hv (by decide)
    · rw [hb1] at hle
      rw [cost4_eq]
      exact hle
  have hb' : ((calib3 () (wholeRes3 () p) : NNReal) : ℝ)
      ≤ cost4 {(⟨dA, Or.inl rfl⟩ : Dist4)} + 1 / 2 := hb
  rcases bill3_cases p with ⟨_, h2⟩ | ⟨hne, _⟩
  · rw [h2] at hb'
    linarith
  · have m1 : recOf4 (⟨dA, Or.inl rfl⟩ : Dist4) ∈ maint3 () p :=
      mem_maint4_of_serves p _ hp _ (Finset.mem_singleton_self _)
    have m2 : recOf4 (⟨dB, Or.inr rfl⟩ : Dist4) ∈ maint3 () p := hs hsuff
    rcases m1 with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact hne h
    · rcases m2 with h' | ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne h'
      · exact absurd h' (by decide)
      · rw [h] at h'
        exact absurd h' (by decide)
    · exact absurd h (by decide)

theorem world_C_second_pays_the_floor :
    (1 : ℝ) ≤ cost4 (insert (⟨dB, Or.inr rfl⟩ : Dist4) {(⟨dA, Or.inl rfl⟩ : Dist4)})
      - cost4 {(⟨dA, Or.inl rfl⟩ : Dist4)} :=
  world_C_floor _ _ world_C_second_is_novel

theorem world_C_all_sides :
    APFPaper5.K1.AllSidesHeld (fun (b : Bool) (x : Fin 4) => if b then dB x else dA x) := by
  intro v
  cases h0 : v false <;> cases h1 : v true
  · refine ⟨(0 : Fin 4), fun b => ?_⟩
    cases b
    · show dA 0 = v false
      rw [h0]
      decide
    · show dB 0 = v true
      rw [h1]
      decide
  · refine ⟨(2 : Fin 4), fun b => ?_⟩
    cases b
    · show dA 2 = v false
      rw [h0]
      decide
    · show dB 2 = v true
      rw [h1]
      decide
  · refine ⟨(1 : Fin 4), fun b => ?_⟩
    cases b
    · show dA 1 = v false
      rw [h0]
      decide
    · show dB 1 = v true
      rw [h1]
      decide
  · refine ⟨(3 : Fin 4), fun b => ?_⟩
    cases b
    · show dA 3 = v false
      rw [h0]
      decide
    · show dB 3 = v true
      rw [h1]
      decide

theorem world_C_free_where_novel :
    APFB05.FreeWhereNovel
      (supportNovel (wholeRes3 ()) (calib3 ()) (maint3 ()) (suff4 ()) (uses4 ()))
      (fun (d : Dist4) (x : Fin 4) => d.val x) := by
  intro S d hnov x
  have hd : d ∉ S := by
    intro hmem
    obtain ⟨eta, heta, hn⟩ := hnov
    have hlt : sInf (costSet4 S) < cost4 S + eta := by
      rw [← cost4_eq]
      linarith
    obtain ⟨c, ⟨p, hp, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (costSet4_nonempty S) hlt
    exact hn p hp (le_of_lt hc) ⟨maint3 () p, fun _ h => h, mem_maint4_of_serves p S hp d hmem⟩
  have key : ∀ e ∈ S, e.val ≠ d.val := fun e he h => hd (by
    rw [← Subtype.ext h]
    exact he)
  obtain ⟨dv, hdv⟩ := d
  rcases hdv with rfl | rfl
  · have hS : ∀ e ∈ S, e.val = dB := by
      intro e he
      rcases e.2 with h | h
      · exact absurd h (key e he)
      · exact h
    refine ⟨⟨if dB x then (3 : Fin 4) else 1, fun e he => ?_, ?_⟩,
      ⟨if dB x then (2 : Fin 4) else 0, fun e he => ?_, ?_⟩⟩
    · show e.val (if dB x then (3 : Fin 4) else 1) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dA (if dB x then (3 : Fin 4) else 1) = true
      revert x
      decide
    · show e.val (if dB x then (2 : Fin 4) else 0) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dA (if dB x then (2 : Fin 4) else 0) = false
      revert x
      decide
  · have hS : ∀ e ∈ S, e.val = dA := by
      intro e he
      rcases e.2 with h | h
      · exact h
      · exact absurd h (key e he)
    refine ⟨⟨if dA x then (3 : Fin 4) else 2, fun e he => ?_, ?_⟩,
      ⟨if dA x then (1 : Fin 4) else 0, fun e he => ?_, ?_⟩⟩
    · show e.val (if dA x then (3 : Fin 4) else 2) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dB (if dA x then (3 : Fin 4) else 2) = true
      revert x
      decide
    · show e.val (if dA x then (1 : Fin 4) else 0) = e.val x
      rw [hS e he]
      revert x
      decide
    · show dB (if dA x then (1 : Fin 4) else 0) = false
      revert x
      decide

end APFPaper5.Worlds
