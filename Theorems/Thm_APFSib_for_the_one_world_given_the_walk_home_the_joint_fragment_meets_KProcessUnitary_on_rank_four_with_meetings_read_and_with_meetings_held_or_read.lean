/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_on_rank_four_with_meetings_read_and_with_meetings_held_or_read
title: For the one world, given the walk home, the joint fragment meets KProcessUnitary on rank four, with meetings
 read and with meetings held or read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 16:53 Pacific: "proceed as advised" (RULING of 16:54); 17:30: "OK, good proceed. Let's
 get after it goes as far as you can."; 18:12: "Try harder". This seat's row 204 (APFSib.PhaseTryCarThm), its making
 (rows 205 and 206), its held world, and this pass's files (APFSib.HeldOfThm, APFSib.ProgThm, APFSib.DeliverThm,
 APFSib.PrepThm). The builder's run to every place of its parity with a frame of one size (pass 310,
 APFOne.FrameThm), cited and left as filed. The walk home is the builder's (his plan of 15:57, passes 315 and 316);
 it is a hypothesis here.
status: THEOREM, conditional on the walk home alone.
statement:
 1. run_exists: for every two situations of one parity, a run of the quarter word from the first to the second's
    place and context, with a monomial map of one size.
 2. prep_final: two walks, each helper to beside the first carrier, then a program final from every situation, are
    final from every s with a weight at least q of the carriers' situations where they share a parity; q is above
    nought and at most one.
 3. for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_
    meetings_held_or_read: for the one world's four instruments and the meeting rule of one place and one context.
    Suppose that for each helper, each context and each place, some program told good or not has, from every
    situation, a form whose paths told good end with that helper at that context and place, whose other numbers stay
    where they were, and whose paths told good weigh at least some η above nought of every start. Then at every s0
    whose carriers share a parity, the joint fragment of the world whose meetings are read, and that of the world
    whose meetings are held or read, each have a sound representation of rank four with item (vi), the state clause
    and KProcessUnitary.
note: The hypothesis is not proved here; it is weaker than the builder's statement (R), which asks weight 1 - ε for
 every ε. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_runs_after_the_making_are_final_the_making_then_the_runs_weighs_above_nought_where_the_helpers_stand_together_beside_the_carriers_and_a_walk_binds_with_what_follows

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm APFSib.CZResource APFSib.ResRetry
  APFSib.HelperProg APFSib.HelperProgThm APFSib.PrepProg APFSib.ProgThm APFSib.MakeProg APFSib.DeliverThm
  APFSib.PrepThm APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw APFOne.Reach APFOne.Parity
  APFPaper6.MarkGrid APFPaper6.TurnRule3

namespace APFSib.WalkHomeThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Ph" => Option ((Fin 2 → ℂ) × (Fin 2 → ℂ))

/-- For every two situations of one parity, a run of the quarter word from the first to the second's place and
context, with a monomial map of one size (the builder's pass 310). -/
theorem run_exists : ∃ run : Sit → Sit → List (Fin 32), ∀ x y : Sit, par y.2.2 = par x.2.2 →
    (qRun x (run x y)).2.2 = y.2.2 ∧ (qRun x (run x y)).2.1 = y.2.1 ∧ Monomial (qMap x (run x y)) ∧
    (∃ r : ℝ, 0 < r ∧ (qMap x (run x y))ᴴ * qMap x (run x y) = (r : ℂ) • (1 : M2)) ∧
    ((qMap x (run x y) 0 1 = 0 ∧ qMap x (run x y) 1 0 = 0 ∧
        Complex.normSq (qMap x (run x y) 0 0) = Complex.normSq (qMap x (run x y) 1 1)) ∨
      (qMap x (run x y) 0 0 = 0 ∧ qMap x (run x y) 1 1 = 0 ∧
        Complex.normSq (qMap x (run x y) 0 1) = Complex.normSq (qMap x (run x y) 1 0))) := by
  have key : ∀ x y : Sit, ∃ js : List (Fin 32), par y.2.2 = par x.2.2 →
      (qRun x js).2.2 = y.2.2 ∧ (qRun x js).2.1 = y.2.1 ∧ Monomial (qMap x js) ∧
      (∃ r : ℝ, 0 < r ∧ (qMap x js)ᴴ * qMap x js = (r : ℂ) • (1 : M2)) ∧
      ((qMap x js 0 1 = 0 ∧ qMap x js 1 0 = 0 ∧ Complex.normSq (qMap x js 0 0) = Complex.normSq (qMap x js 1 1)) ∨
        (qMap x js 0 0 = 0 ∧ qMap x js 1 1 = 0 ∧
          Complex.normSq (qMap x js 0 1) = Complex.normSq (qMap x js 1 0))) := fun x y => by
    by_cases h : par y.2.2 = par x.2.2
    · obtain ⟨js, e1, e2, e3, e4, e5⟩ :=
        APFOne.FrameThm.a_run_to_every_place_of_its_parity_at_every_context_with_a_frame_of_one_size x y.2.2 h y.2.1
      exact ⟨js, fun _ => ⟨e1, e2, e3, e4, e5⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose run hrun using key
  exact ⟨run, hrun⟩

/-- **The prep from two walks and what follows.** Let each helper have, for every context and place, a program whose
paths told good end with that helper there, the other numbers where they were, weighing at least η of every start,
from every situation. Let `MD` be final from every situation, with weight above nought where the helpers stand at one
place and context, of the other parity from each carrier's place. Then the first helper's walk to beside the first
carrier, the second's to the same, then `MD`, is final from every `s`, with a weight that is at least q of the
carriers' situations where they share a parity; and q is above nought. -/
theorem prep_final (sem : (s : Sit) → Fin 4 → Inst Sit)
    (Wa Wb : Fin 3 → V3 → HProg sem oneWorldMeets Bool) (ηa ηb : Fin 3 → V3 → ℝ)
    (hA : ∀ (c : Fin 3) (P : V3), 0 < ηa c P ∧ ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool)
      (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt (Wa c P) s ι tag endS K ∧
      (∀ p j, j ≠ (2 : Fin 4) → endS p j = s j) ∧ (∀ p, tag p = true → (endS p 2).2 = (c, P)) ∧
      ∀ v, ηa c P * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (hB : ∀ (c : Fin 3) (P : V3), 0 < ηb c P ∧ ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool)
      (endS : ι → Fin 4 → Sit) (K : ι → M4), PFormAt (Wb c P) s ι tag endS K ∧
      (∀ p j, j ≠ (3 : Fin 4) → endS p j = s j) ∧ (∀ p, tag p = true → (endS p 3).2 = (c, P)) ∧
      ∀ v, ηb c P * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0)
    (MD : HProg sem oneWorldMeets Ph) (wM : (Fin 4 → Sit) → ℝ) (hwM0 : ∀ s', 0 ≤ wM s')
    (hwMF : ∀ s', FinalOn MD s' (wM s') (fun _ => True))
    (hwMpos : ∀ s' : Fin 4 → Sit, oneWorldMeets (s' 2) (s' 3) = true → par (s' 2).2.2 + 1 = par (s' 0).2.2 →
      par (s' 3).2.2 + 1 = par (s' 1).2.2 → 0 < wM s') :
    ∃ q : Sit → Sit → ℝ, (∀ c t, 0 < q c t) ∧ (∀ c t, q c t ≤ 1) ∧
      ∀ s : Fin 4 → Sit, ∃ w : ℝ,
        FinalOn (fun k s => hbind (Wa (beside (s 0)).1 (beside (s 0)).2) (fun oka => if oka = true then
            hbind (Wb (beside (s 0)).1 (beside (s 0)).2) (fun okb => if okb = true then MD else hret none)
          else hret none) k s) s w (fun _ => True) ∧
        (par (s 0).2.2 = par (s 1).2.2 → q (s 0) (s 1) ≤ w) := by
  obtain ⟨tup, htup⟩ : ∃ tup : Sit → Sit → Bool → Bool → Fin 4 → Sit, ∀ c t a b,
      tup c t a b = ![c, t, (a, beside c), (b, beside c)] := ⟨_, fun _ _ _ _ => rfl⟩
  obtain ⟨mM, hmM⟩ : ∃ mM : Sit → Sit → ℝ, ∀ c t, mM c t =
      min (min (wM (tup c t true true)) (wM (tup c t true false)))
        (min (wM (tup c t false true)) (wM (tup c t false false))) := ⟨_, fun _ _ => rfl⟩
  have hmM0 : ∀ c t, 0 ≤ mM c t := by
    intro c t
    rw [hmM]
    exact le_min (le_min (hwM0 _) (hwM0 _)) (le_min (hwM0 _) (hwM0 _))
  have hmMle : ∀ c t a b, mM c t ≤ wM (tup c t a b) := by
    intro c t a b
    rw [hmM]
    cases a <;> cases b
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_left _ _).trans (min_le_left _ _)
  have htg : ∀ c t a b, par c.2.2 = par t.2.2 → 0 < wM (tup c t a b) := by
    intro c t a b h
    apply hwMpos
    · rw [htup]
      exact APFSib.MakeWeightThm.meets_of_snd _ _ rfl
    · rw [htup]
      exact par_beside c
    · rw [htup]
      show par (beside c).2 + 1 = par t.2.2
      rw [par_beside, h]
  have hmMpos : ∀ c t, par c.2.2 = par t.2.2 → 0 < mM c t := by
    intro c t h
    rw [hmM]
    exact lt_min (lt_min (htg c t _ _ h) (htg c t _ _ h)) (lt_min (htg c t _ _ h) (htg c t _ _ h))
  obtain ⟨q, hq⟩ : ∃ q : Sit → Sit → ℝ, ∀ c t, q c t = if par c.2.2 = par t.2.2 then
      min (ηa (beside c).1 (beside c).2 * (ηb (beside c).1 (beside c).2 * mM c t)) 1 else 1 := ⟨_, fun _ _ => rfl⟩
  refine ⟨q, fun c t => ?_, fun c t => ?_, fun s => ?_⟩
  · rw [hq]
    split_ifs with h
    · exact lt_min (mul_pos (hA _ _).1 (mul_pos (hB _ _).1 (hmMpos c t h))) one_pos
    · exact one_pos
  · rw [hq]
    split_ifs
    · exact min_le_right _ _
    · exact le_refl 1
  · obtain ⟨ιa, insta, taga, enda, Ka, hFa, hEa, hTa, hWa⟩ := (hA (beside (s 0)).1 (beside (s 0)).2).2 s
    have hL1 : ∀ s1 : Fin 4 → Sit, FinalOn (hbind (Wb (beside (s 0)).1 (beside (s 0)).2)
        (fun okb => if okb = true then MD else hret none)) s1
        (ηb (beside (s 0)).1 (beside (s 0)).2 *
          (if s1 0 = s 0 ∧ s1 1 = s 1 ∧ (s1 2).2 = beside (s 0) then mM (s 0) (s 1) else 0)) (fun _ => True) := by
      intro s1
      obtain ⟨ιb, instb, tagb, endb, Kb, hFb, hEb, hTb, hWb⟩ := (hB (beside (s 0)).1 (beside (s 0)).2).2 s1
      refine walk_level _ _ s1 ιb tagb endb Kb hFb (fun p => ⟨hEb p 0 (by decide), hEb p 1 (by decide)⟩) _ hWb
        wM hwM0 hwMF _ ?_ (fun p hp => ?_)
      · split_ifs
        · exact hmM0 _ _
        · exact le_refl 0
      · split_ifs with hc
        · have he : endb p = tup (s 0) (s 1) (endb p 2).1 (endb p 3).1 := by
            rw [htup]
            funext i
            fin_cases i
            · exact (hEb p 0 (by decide)).trans hc.1
            · exact (hEb p 1 (by decide)).trans hc.2.1
            · show endb p 2 = ((endb p 2).1, beside (s 0))
              exact Prod.ext rfl ((congrArg Prod.snd (hEb p 2 (by decide))).trans hc.2.2)
            · show endb p 3 = ((endb p 3).1, beside (s 0))
              exact Prod.ext rfl (hTb p hp)
          rw [he]
          exact hmMle _ _ _ _
        · exact hwM0 _
    have hL0 := walk_level (Wa (beside (s 0)).1 (beside (s 0)).2)
      (hbind (Wb (beside (s 0)).1 (beside (s 0)).2) (fun okb => if okb = true then MD else hret none)) s ιa taga
      enda Ka hFa (fun p => ⟨hEa p 0 (by decide), hEa p 1 (by decide)⟩) _ hWa
      (fun s1 => ηb (beside (s 0)).1 (beside (s 0)).2 *
        (if s1 0 = s 0 ∧ s1 1 = s 1 ∧ (s1 2).2 = beside (s 0) then mM (s 0) (s 1) else 0))
      (fun s1 => mul_nonneg (le_of_lt (hB _ _).1) (by
        split_ifs
        · exact hmM0 _ _
        · exact le_refl 0)) hL1
      (ηb (beside (s 0)).1 (beside (s 0)).2 * mM (s 0) (s 1))
      (mul_nonneg (le_of_lt (hB _ _).1) (hmM0 _ _))
      (fun p hp => by rw [if_pos ⟨hEa p 0 (by decide), hEa p 1 (by decide), hTa p hp⟩])
    refine ⟨_, final_congr _ _ s _ _ (fun _ => rfl) hL0, fun hs => ?_⟩
    rw [hq, if_pos hs]
    exact min_le_left _ _

/-- **For the one world, given the walk home, the joint fragment meets KProcessUnitary on rank four, with meetings
read and with meetings held or read.** For the one world's four instruments and the meeting rule of one place and
one context: suppose that for each helper, each context and each place, some program on the four numbers, told good
or not, has from every situation a form whose paths told good end with that helper at that context and place, whose
other numbers stay where they were, and whose paths told good weigh at least some η above nought of every start.
Then at every `s0` whose two carriers share a parity, the joint fragment of the world whose meetings are read, and
the joint fragment of the world whose meetings are held or read, each have a sound representation of rank four with
item (vi), the state clause and KProcessUnitary. -/
theorem for_the_one_world_given_the_walk_home_the_joint_fragment_meets_KProcessUnitary_with_meetings_read_and_with_meetings_held_or_read :
    ∃ sem : (s : Sit) → Fin 4 → Inst Sit,
      (∀ s, (⟨(sem s 0).n, (sem s 0).K, (sem s 0).next⟩ : RawInst Sit) = worldGadget s) ∧
      (∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s) ∧
      (∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s) ∧
      (∀ s, (⟨(sem s 3).n, (sem s 3).K, (sem s 3).next⟩ : RawInst Sit) = APFSib.WeakGadget.worldWeak s) ∧
      ((∀ i : Fin 4, i = 2 ∨ i = 3 → ∀ (c : Fin 3) (P : V3), ∃ (η : ℝ) (W : HProg sem oneWorldMeets Bool),
          0 < η ∧ ∀ s : Fin 4 → Sit, ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (endS : ι → Fin 4 → Sit)
            (K : ι → M4), PFormAt W s ι tag endS K ∧ (∀ p j, j ≠ i → endS p j = s j) ∧
            (∀ p, tag p = true → (endS p i).2 = (c, P)) ∧
            ∀ v, η * startWeight v ≤ ∑ p, if tag p = true then startWeight (K p *ᵥ v) else 0) →
        ∀ s0 : Fin 4 → Sit, par (s0 0).2.2 = par (s0 1).2.2 →
          (∃ R : APFTarget.SoundRep (APFSib.JointFrag.jointFragment sem oneWorldMeets s0), R.n = 4 ∧
            APFTarget.ProcessRep R (APFSib.JointFrag.jointProcs sem oneWorldMeets s0) ∧
            (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
              ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
            APFTarget.KProcessUnitary R (APFSib.JointFrag.jointProcs sem oneWorldMeets s0)) ∧
          (∃ R : APFTarget.SoundRep (APFSib.JointFragH.jointFragmentH sem oneWorldMeets s0), R.n = 4 ∧
            APFTarget.ProcessRep R (APFSib.JointFragH.jointProcsH sem oneWorldMeets s0) ∧
            (∀ ρ : Matrix (Fin R.n) (Fin R.n) ℂ, APFTarget.Density ρ → ∀ ε : ℝ, 0 < ε →
              ∃ s, APFTarget.Near ε (R.ρ s) ρ) ∧
            APFTarget.KProcessUnitary R (APFSib.JointFragH.jointProcsH sem oneWorldMeets s0))) := by
  obtain ⟨sem, h0, h1, h2, h3, H⟩ :=
    APFSib.PhaseTryCarThm.for_the_one_world_given_a_prep_with_a_chance_set_by_the_carriers_the_joint_fragment_meets_KProcessUnitary
  refine ⟨sem, h0, h1, h2, h3, fun hR s0 hs0 => ?_⟩
  choose ηa Wa hA using hR 2 (Or.inl rfl)
  choose ηb Wb hB using hR 3 (Or.inr rfl)
  obtain ⟨run, hrun⟩ := run_exists
  choose wM hwM0 hwMF hwMpos using fun s' => make_level sem h1 h2 run hrun s'
  obtain ⟨q, hq0, hq1, hfin⟩ := prep_final sem Wa Wb ηa ηb hA hB _ wM hwM0 hwMF hwMpos
  have hprep : ∀ s : Fin 4 → Sit, ∃ w : ℝ,
      FinalOn (prepP sem (fun s => Wa (beside (s 0)).1 (beside (s 0)).2) (fun s => Wb (beside (s 0)).1 (beside (s 0)).2)
        (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1))) s w (fun _ => True) ∧
      (par (s 0).2.2 = par (s 1).2.2 → q (s 0) (s 1) ≤ w) := hfin
  choose w hFw hqw using hprep
  unfold FinalOn at hFw
  choose ι inst tag endS K hF hE hS hWt using hFw
  let _ : ∀ s, Fintype (ι s) := inst
  obtain ⟨hsum, hleaf⟩ := form_fin (prepP sem (fun s => Wa (beside (s 0)).1 (beside (s 0)).2)
    (fun s => Wb (beside (s 0)).1 (beside (s 0)).2) (fun s' => run (s' 2) (s' 0)) (fun s' => run (s' 3) (s' 1)))
    ι tag endS K hF
  have hsucc : ∀ (s : Fin 4 → Sit) (p : Fin (Fintype.card (ι s))) (h : (Fin 2 → ℂ) × (Fin 2 → ℂ)),
      tag s ((Fintype.equivFin (ι s)).symm p) = some h → (∀ x, ‖h.1 x‖ = 1) ∧ (∀ y, ‖h.2 y‖ = 1) ∧
        ∀ v : Fin 2 × Fin 2 → ℂ, ∃ c : ℂ, K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v = c • flatRes h.1 h.2 :=
    fun s p h hh => by
      obtain ⟨a, b, c⟩ := hS s _ h hh
      exact ⟨a, b, fun v => c v trivial⟩
  have hkeep : ∀ (s : Fin 4 → Sit) (p : Fin (Fintype.card (ι s))),
      endS s ((Fintype.equivFin (ι s)).symm p) 0 = s 0 ∧ endS s ((Fintype.equivFin (ι s)).symm p) 1 = s 1 :=
    fun s p => hE s _
  have hq : ∀ s : Fin 4 → Sit, par (s 0).2.2 = par (s 1).2.2 → ∀ v : Fin 2 × Fin 2 → ℂ,
      ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then 0 else startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v)) ≤
        (1 - q (s 0) (s 1)) * startWeight v := by
    intro s hs v
    have hcomp : ∑ p : Fin (Fintype.card (ι s)), (K s ((Fintype.equivFin (ι s)).symm p))ᴴ *
        K s ((Fintype.equivFin (ι s)).symm p) = 1 := by
      rw [← the_maps_of_a_forms_paths_have_squares_summing_to_one _ s (ι s) (tag s) (endS s) (K s) (hF s)]
      exact Fintype.sum_equiv (Fintype.equivFin (ι s)).symm _ _ (fun _ => rfl)
    have htot := APFSib.MakeWeightThm.sw_complete (fun p : Fin (Fintype.card (ι s)) =>
      K s ((Fintype.equivFin (ι s)).symm p)) hcomp v
    have hgood : q (s 0) (s 1) * startWeight v ≤
        ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) else 0) := by
      refine le_trans (mul_le_mul_of_nonneg_right (hqw s hs) (APFOne.ChainThm.sw_nonneg v)) ?_
      refine le_of_le_of_eq (hWt s v trivial) ?_
      exact (Fintype.sum_equiv (Fintype.equivFin (ι s)).symm _ _ (fun _ => rfl)).symm
    have hsplit : ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then 0 else startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v)) =
        ∑ p : Fin (Fintype.card (ι s)), startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) -
        ∑ p : Fin (Fintype.card (ι s)), (if (tag s ((Fintype.equivFin (ι s)).symm p)).isSome = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 0) (endS s ((Fintype.equivFin (ι s)).symm p) 2) = true ∧
          oneWorldMeets (endS s ((Fintype.equivFin (ι s)).symm p) 1) (endS s ((Fintype.equivFin (ι s)).symm p) 3) = true
        then startWeight (K s ((Fintype.equivFin (ι s)).symm p) *ᵥ v) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs <;> ring
    rw [hsplit, htot]
    linarith
  exact ⟨H oneWorldMeets _ (fun s => Fintype.card (ι s)) (fun s p => tag s ((Fintype.equivFin (ι s)).symm p))
      (fun s p => endS s ((Fintype.equivFin (ι s)).symm p)) (fun s p => K s ((Fintype.equivFin (ι s)).symm p))
      hsum hleaf hsucc q hq0 hq1 hq hkeep
      (fun s hs p => by
        show par (endS s ((Fintype.equivFin (ι s)).symm p) 0).2.2 = par (endS s ((Fintype.equivFin (ι s)).symm p) 1).2.2
        rw [(hkeep s p).1, (hkeep s p).2]
        exact hs) s0 hs0,
    APFSib.HeldOfThm.for_the_one_world_given_the_prep_the_held_worlds_joint_fragment_meets_KProcessUnitary sem h0 h1
      h2 h3 oneWorldMeets _ (fun s => Fintype.card (ι s)) (fun s p => tag s ((Fintype.equivFin (ι s)).symm p))
      (fun s p => endS s ((Fintype.equivFin (ι s)).symm p)) (fun s p => K s ((Fintype.equivFin (ι s)).symm p))
      hsum hleaf hsucc q hq0 hq1 hq hkeep s0 hs0⟩

end APFSib.WalkHomeThm
