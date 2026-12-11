/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_the_making_as_a_helper_program_has_a_form_at_every_situation_its_paths_told_a_resource_are_rank_one_onto_it_and_for_the_one_world_the_resource_is_flat
title: The making as a helper program has a form at every situation; its paths told a resource are rank one onto it;
 and for the one world the resource is flat
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:20 Pacific: "OK, good proceed". This seat's making (Def of this pass: tailP,
 innerP, makeP, resVec, cornerOf), helper programs and their forms (APFSib.HelperProgThm), and the making's algebra
 (row 202: making_on_corners, quarter_success_flat). The builder's pass 314
 (the_x_reading_leaves_a_corner_read_on_a_unit_axis) and his MSG_307's point: that meet_flat's meeting is jsem4's
 meeting branch, here by meetK4_23 through form_meet_yes.
status: THEOREMS. Items 1 to 4 on any world of two carriers and two helpers and any rule of meeting; item 5 for the
 one world.
statement:
 1. tail_apply, tail_form: where the helpers meet, the meeting then the quarter word on b; every path told a resource
    ψ has ok, a success G, ψ = resVec Fa Fb G ea eb r, and its map (1 ⊗ G) times the meeting takes Fa ea ⊗ Fb eb
    to ψ; where they do not meet, one path told nothing. The carriers stay.
 2. kron_mulVec_prod, inner_form: the quarter word on a, then on b, then the tail: every path told ψ had three
    successes, ψ = resVec for their maps, and its map takes ea ⊗ eb to ψ. The carriers stay.
 3. kron_vecMulVec, mul_vecMulVec', make_form: with every branch of instrument 1 a multiple of its corner beside a
    row, the making: every path told ψ has a rank-one map with left vector ψ, ψ = resVec for three successes and
    the corners the x-readings left. The carriers stay.
 4. mulVec_cornerOf, resVec_flat: where the three maps are flat, not nought, and the last has orthogonal columns,
    the resource from two corners is a multiple, not nought, of a flat resource with unit phases.
 5. quarter_success_flat_sem, for_the_one_world_the_making_has_a_form_at_every_situation_and_tells_flat_resources:
    for every sem whose instrument 1 is the one world's x-reading and instrument 2 its quarter word, and every rule
    of meeting: from every situation the making has a form whose every path told a resource ψ has a rank-one map
    onto ψ, ψ a multiple, not nought, of a flat resource with unit phases, and the carriers stay.
note: This is the making's part of prep's hsucc and its keeping the carriers. Its weights, the walks home and the
 walks out are not here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMakingAsAHelperProgramXReadingsOnBothHelpersQuarterWordsOnBothTheirMeetingAndAQuarterWordOnTheSecondItsEndToldTheResource
import Theorems.Thm_APFSib_helper_programs_have_a_form_at_each_situation_through_their_acts_meetings_and_binds_and_forms_at_every_situation_give_prep_its_decomposition
import Theorems.Thm_APFSib_two_flat_numbers_met_then_a_quarter_word_success_on_the_second_make_a_flat_resource_and_every_quarter_word_success_is_flat_with_orthogonal_columns
import Theorems.Thm_APFOne_each_branch_of_the_x_reading_is_a_multiple_of_a_row_on_a_unit_axis_so_for_the_one_world_only_prep_is_left_for_KProcessUnitary_on_the_joint

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.CZResourceThm APFSib.Fragment APFSib.ResWorld APFSib.ResWorldThm
  APFSib.HelperProg APFSib.HelperProgThm APFSib.MakeProg

namespace APFSib.MakeProgThm

local notation "M4" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
local notation "M2" => Matrix (Fin 2) (Fin 2) ℂ

variable {S : Type}

/-- On the helpers' corners: (1 ⊗ G) after the meeting on record r, from u ⊗ v, is the sum in `resVec`. -/
theorem tail_apply (G : M2) (u v : Fin 2 → ℂ) (r : Fin 2) :
    (APFTarget.kron (1 : M2) G * Matrix.diagonal fun ab : Fin 2 × Fin 2 =>
        if decide (ab.1 = ab.2) = decide (r = 0) then 1 else 0) *ᵥ (fun ab : Fin 2 × Fin 2 => u ab.1 * v ab.2) =
      fun ab => ∑ y' : Fin 2, G ab.2 y' * ((if decide (ab.1 = y') = decide (r = 0) then 1 else 0) *
        (u ab.1 * v y')) := by
  funext ab
  obtain ⟨a, b⟩ := ab
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, APFTarget.kron, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

/-- The tail's form: where the helpers do not meet, one path told nothing; where they meet, a path for each record
and branch of the last quarter word, with map (1 ⊗ G) times the meeting. Every path told a resource ψ has ok, a
success G, ψ = resVec Fa Fb G ea eb r, and its map takes Fa ea ⊗ Fb eb to ψ; and the carriers stay. -/
theorem tail_form (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool) (Fa Fb : M2) (ea eb : Fin 2 → ℂ)
    (ok : Bool) (s : Fin 4 → S) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → S) (K : ι → M4),
      PFormAt (tailP sem meets Fa Fb ea eb ok) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → ok = true ∧ ∃ (x : S) (j5 : Fin (sem x 2).n) (r : Fin 2), j5.val < 16 ∧
        ψ = resVec Fa Fb ((sem x 2).K j5) ea eb r ∧
        K p *ᵥ (fun ab : Fin 2 × Fin 2 => (Fa *ᵥ ea) ab.1 * (Fb *ᵥ eb) ab.2) = ψ) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) := by
  by_cases h : meets (s 2) (s 3) = true
  · have hc : ∀ r : Fin 2, PFormAt
        (hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none)) s
        (Σ _j5 : Fin (sem (s 3) 2).n, Unit)
        (fun x => if ok = true ∧ x.1.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K x.1) ea eb r) else none)
        (fun x => Function.update s 3 ((sem (s 3) 2).next x.1))
        (fun x => 1 * APFTarget.kron (1 : M2) ((sem (s 3) 2).K x.1)) := fun r =>
      form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) (fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none)) s
        (fun j5 => APFTarget.kron (1 : M2) ((sem (s 3) 2).K j5)) (fun j5 => onWay4_three _) (fun _ => Unit)
        (fun j5 _ => if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K j5) ea eb r) else none)
        (fun j5 _ => Function.update s 3 ((sem (s 3) 2).next j5)) (fun _ _ => 1)
        (fun j5 => form_ret _ _)
    have hm := form_meet_yes (A := fun _ => Fin 4) (sem := sem) (meets := meets) (fun _ r => hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s6 j5 =>
          hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none))
      none s h (fun _ => Σ _j5 : Fin (sem (s 3) 2).n, Unit)
      (fun r x => if ok = true ∧ x.1.val < 16 then some (resVec Fa Fb ((sem (s 3) 2).K x.1) ea eb r) else none)
      (fun _ x => Function.update s 3 ((sem (s 3) 2).next x.1))
      (fun _ x => 1 * APFTarget.kron (1 : M2) ((sem (s 3) 2).K x.1)) hc
    refine ⟨_, inferInstance, _, _, _, hm, ?_, ?_⟩
    · rintro ⟨r, j5, u⟩ ψ hψ
      simp only at hψ
      split_ifs at hψ with hcnd
      · obtain ⟨hok, h16⟩ := hcnd
        refine ⟨hok, s 3, j5, r, h16, (Option.some_inj.mp hψ).symm, ?_⟩
        rw [← Option.some_inj.mp hψ, Matrix.one_mul, tail_apply]
        rfl
    · rintro ⟨r, j5, u⟩
      exact ⟨Function.update_of_ne (by decide) _ _, Function.update_of_ne (by decide) _ _⟩
  · refine ⟨Unit, inferInstance, fun _ => none, fun _ => s, fun _ => 1, form_meet_no (A := fun _ => Fin 4) (sem := sem) (meets := meets) _ none s h, ?_, ?_⟩
    · intro p ψ hψ; exact absurd hψ (by simp)
    · intro p; exact ⟨rfl, rfl⟩

/-- A product of two maps, one on each helper, takes u ⊗ v to (A u) ⊗ (B v). -/
theorem kron_mulVec_prod (A B : M2) (u v : Fin 2 → ℂ) :
    APFTarget.kron A B *ᵥ (fun ab : Fin 2 × Fin 2 => u ab.1 * v ab.2) =
      fun ab => (A *ᵥ u) ab.1 * (B *ᵥ v) ab.2 := by
  funext ab
  simp only [Matrix.mulVec, dotProduct, APFTarget.kron, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The middle's form, from corners ea and eb: the quarter word on a, on b, then the tail. Every path told a
resource ψ had three successes, ψ = resVec Fa Fb G ea eb r for their maps, and its map takes ea ⊗ eb to ψ; and the
carriers stay. -/
theorem inner_form (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool) (ea eb : Fin 2 → ℂ) (s : Fin 4 → S) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → S) (K : ι → M4),
      PFormAt (innerP sem meets ea eb) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → ∃ (x3 : S) (j3 : Fin (sem x3 2).n) (x4 : S) (j4 : Fin (sem x4 2).n) (x5 : S)
        (j5 : Fin (sem x5 2).n) (r : Fin 2), j3.val < 16 ∧ j4.val < 16 ∧ j5.val < 16 ∧
        ψ = resVec ((sem x3 2).K j3) ((sem x4 2).K j4) ((sem x5 2).K j5) ea eb r ∧
        K p *ᵥ (fun ab : Fin 2 × Fin 2 => ea ab.1 * eb ab.2) = ψ) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) := by
  choose ι inst tag endS K hF hP hE using fun (Fa Fb : M2) (ok : Bool) (s4 : Fin 4 → S) =>
    tail_form sem meets Fa Fb ea eb ok s4
  -- the quarter word on b, at s', after a's branch j3
  have hb : ∀ (s' : Fin 4 → S) (Fa : M2) (j3ok : Prop) [Decidable j3ok], PFormAt
      (hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s4 j4 =>
        tailP sem meets Fa ((sem (s4 3) 2).K j4) ea eb (decide (j3ok ∧ j4.val < 16))) s'
      (Σ j4 : Fin (sem (s' 3) 2).n, ι Fa ((sem (s' 3) 2).K j4) (decide (j3ok ∧ j4.val < 16))
        (Function.update s' 3 ((sem (s' 3) 2).next j4)))
      (fun x => tag _ _ _ _ x.2) (fun x => endS _ _ _ _ x.2)
      (fun x => K _ _ _ _ x.2 * APFTarget.kron (1 : M2) ((sem (s' 3) 2).K x.1)) := by
    intro s' Fa j3ok _
    exact form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) _ s'
      (fun j4 => APFTarget.kron (1 : M2) ((sem (s' 3) 2).K j4)) (fun j4 => onWay4_three _) _
      (fun j4 => tag _ _ _ _) (fun j4 => endS _ _ _ _) (fun j4 => K _ _ _ _) (fun j4 => hF _ _ _ _)
  have ha := form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 2 (fun _ => 2)
    (fun s3 j3 => hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 2) fun s4 j4 =>
      tailP sem meets ((sem (s3 2) 2).K j3) ((sem (s4 3) 2).K j4) ea eb (decide (j3.val < 16 ∧ j4.val < 16))) s
    (fun j3 => APFTarget.kron ((sem (s 2) 2).K j3) (1 : M2)) (fun j3 => onWay4_two _) _ _ _ _
    (fun j3 => hb (Function.update s 2 ((sem (s 2) 2).next j3)) ((sem (s 2) 2).K j3) (j3.val < 16))
  refine ⟨_, inferInstance, _, _, _, ha, ?_, ?_⟩
  · rintro ⟨j3, j4, p⟩ ψ hψ
    obtain ⟨hok, x5, j5, r, h5, hψe, hK⟩ := hP _ _ _ _ p ψ hψ
    have hok' := of_decide_eq_true hok
    refine ⟨s 2, j3, _, j4, x5, j5, r, hok'.1, hok'.2, h5, hψe, ?_⟩
    rw [← hK]
    simp only
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prod, kron_mulVec_prod, Matrix.one_mulVec,
      Matrix.one_mulVec]
  · rintro ⟨j3, j4, p⟩
    obtain ⟨e0, e1⟩ := hE _ _ _ _ p
    refine ⟨e0.trans ?_, e1.trans ?_⟩
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]

/-- Two rank-one maps, one on each helper, side by side: a rank-one map on the pair. -/
theorem kron_vecMulVec (a b ρa ρb : Fin 2 → ℂ) :
    APFTarget.kron (Matrix.vecMulVec a ρa) (Matrix.vecMulVec b ρb) =
      Matrix.vecMulVec (fun ab : Fin 2 × Fin 2 => a ab.1 * b ab.2) (fun xy : Fin 2 × Fin 2 => ρa xy.1 * ρb xy.2) := by
  ext p q
  simp only [APFTarget.kron, Matrix.vecMulVec_apply]
  ring

/-- A map after a rank-one map is rank one, with left vector the map applied to the first's. -/
theorem mul_vecMulVec' (M : M4) (w ρ : Fin 2 × Fin 2 → ℂ) :
    M * Matrix.vecMulVec w ρ = Matrix.vecMulVec (M *ᵥ w) ρ := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- **The making's form.** With every branch of instrument 1 a multiple of its corner beside a row (the x-reading,
pass 314): from every situation, the making has a form whose every path told a resource ψ had three quarter-word
successes, ψ = resVec Fa Fb G for their maps and the corners the x-readings left, and the path's map is rank one
with left vector ψ; and the carriers stay. -/
theorem make_form (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool)
    (hx : ∀ (x : S) (j : Fin (sem x 1).n), ∃ (κ : ℂ) (ρ : Fin 2 → ℂ),
      (sem x 1).K j = κ • Matrix.vecMulVec (cornerOf j) ρ) (s : Fin 4 → S) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → S) (K : ι → M4),
      PFormAt (makeP sem meets) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → (∃ ρ : Fin 2 × Fin 2 → ℂ, K p = Matrix.vecMulVec ψ ρ) ∧
        ∃ (x1 : S) (j1 : Fin (sem x1 1).n) (x2 : S) (j2 : Fin (sem x2 1).n) (x3 : S) (j3 : Fin (sem x3 2).n)
          (x4 : S) (j4 : Fin (sem x4 2).n) (x5 : S) (j5 : Fin (sem x5 2).n) (r : Fin 2),
          j3.val < 16 ∧ j4.val < 16 ∧ j5.val < 16 ∧
          ψ = resVec ((sem x3 2).K j3) ((sem x4 2).K j4) ((sem x5 2).K j5) (cornerOf j1) (cornerOf j2) r) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) := by
  choose ι inst tag endS K hF hP hE using fun (ea eb : Fin 2 → ℂ) (s' : Fin 4 → S) => inner_form sem meets ea eb s'
  have hb : ∀ (s' : Fin 4 → S) (ea : Fin 2 → ℂ), PFormAt
      (hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 1) fun _ j2 =>
        innerP sem meets ea (cornerOf j2)) s'
      (Σ j2 : Fin (sem (s' 3) 1).n, ι ea (cornerOf j2) (Function.update s' 3 ((sem (s' 3) 1).next j2)))
      (fun x => tag _ _ _ x.2) (fun x => endS _ _ _ x.2)
      (fun x => K _ _ _ x.2 * APFTarget.kron (1 : M2) ((sem (s' 3) 1).K x.1)) := fun s' ea =>
    form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 1) _ s'
      (fun j2 => APFTarget.kron (1 : M2) ((sem (s' 3) 1).K j2)) (fun j2 => onWay4_three _) _
      (fun j2 => tag _ _ _) (fun j2 => endS _ _ _) (fun j2 => K _ _ _) (fun j2 => hF _ _ _)
  have ha := form_act (A := fun _ => Fin 4) (sem := sem) (meets := meets) 2 (fun _ => 1)
    (fun _ j1 => hact (A := fun _ => Fin 4) (sem := sem) (meets := meets) 3 (fun _ => 1) fun _ j2 =>
      innerP sem meets (cornerOf j1) (cornerOf j2)) s
    (fun j1 => APFTarget.kron ((sem (s 2) 1).K j1) (1 : M2)) (fun j1 => onWay4_two _) _ _ _ _
    (fun j1 => hb (Function.update s 2 ((sem (s 2) 1).next j1)) (cornerOf j1))
  refine ⟨_, inferInstance, _, _, _, ha, ?_, ?_⟩
  · rintro ⟨j1, j2, p⟩ ψ hψ
    obtain ⟨x3, j3, x4, j4, x5, j5, r, h3, h4, h5, hψe, hK⟩ := hP _ _ _ p ψ hψ
    obtain ⟨κ1, ρ1, e1⟩ := hx (s 2) j1
    obtain ⟨κ2, ρ2, e2⟩ := hx (Function.update s 2 ((sem (s 2) 1).next j1) 3) j2
    refine ⟨⟨(κ1 * κ2) • fun xy : Fin 2 × Fin 2 => ρ1 xy.1 * ρ2 xy.2, ?_⟩,
      s 2, j1, _, j2, x3, j3, x4, j4, x5, j5, r, h3, h4, h5, hψe⟩
    simp only
    have hk : APFTarget.kron (κ1 • Matrix.vecMulVec (cornerOf j1) ρ1) (κ2 • Matrix.vecMulVec (cornerOf j2) ρ2) =
        (κ1 * κ2) • APFTarget.kron (Matrix.vecMulVec (cornerOf j1) ρ1) (Matrix.vecMulVec (cornerOf j2) ρ2) := by
      ext p q
      simp only [APFTarget.kron, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e1, e2, Matrix.mul_assoc, kron_mulG, Matrix.one_mul, Matrix.mul_one, hk, kron_vecMulVec, Matrix.mul_smul,
      mul_vecMulVec', hK]
    ext p q
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨j1, j2, p⟩
    obtain ⟨e0, e1⟩ := hE _ _ _ p
    refine ⟨e0.trans ?_, e1.trans ?_⟩
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]

/-- The corner an x-reading's branch leaves, taken by a map: that map's column. -/
theorem mulVec_cornerOf {n : ℕ} (F : M2) (j : Fin n) :
    ∃ c : Fin 2, F *ᵥ cornerOf j = fun x => F x c := by
  unfold cornerOf
  split_ifs
  · exact ⟨0, by funext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨1, by funext x; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- **A path's resource is flat.** Where Fa, Fb and G are each flat, not nought, and G has orthogonal columns, the
resource a path makes from the corners two x-readings leave is a multiple, not nought, of a flat resource with unit
phases. -/
theorem resVec_flat (Fa Fb G : M2) {n1 n2 : ℕ} (j1 : Fin n1) (j2 : Fin n2) (r : Fin 2)
    (hFa : ∀ i j, ‖Fa i j‖ = ‖Fa 0 0‖) (hFa0 : Fa 0 0 ≠ 0)
    (hFb : ∀ i j, ‖Fb i j‖ = ‖Fb 0 0‖) (hFb0 : Fb 0 0 ≠ 0)
    (hG : ∀ i j, ‖G i j‖ = ‖G 0 0‖) (hG0 : G 0 0 ≠ 0)
    (hGo : star (G 0 0) * G 0 1 + star (G 1 0) * G 1 1 = 0) :
    ∃ (c : ℂ) (h1 h2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖h1 x‖ = 1) ∧ (∀ y, ‖h2 y‖ = 1) ∧
      resVec Fa Fb G (cornerOf j1) (cornerOf j2) r = c • flatRes h1 h2 := by
  obtain ⟨c1, e1⟩ := mulVec_cornerOf Fa j1
  obtain ⟨c2, e2⟩ := mulVec_cornerOf Fb j2
  obtain ⟨c, h1, h2, hc, hh1, hh2, hψ⟩ :=
    APFSib.MakeResThm.making_on_corners Fa Fb G c1 c2 hFa hFa0 hFb hFb0 hG hG0 hGo (decide (r = 0))
  refine ⟨c, h1, h2, hc, hh1, hh2, ?_⟩
  rw [← hψ]
  unfold resVec
  rw [e1, e2]

section TheOneWorld

open APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterRaw

/-- For a sem whose instrument 2 is the one world's quarter word, every success is flat with orthogonal columns. -/
theorem quarter_success_flat_sem (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (x : Sit) (j : Fin (sem x 2).n) (hj : j.val < 16) :
    (∀ a b, ‖(sem x 2).K j a b‖ = ‖(sem x 2).K j 0 0‖) ∧ (sem x 2).K j 0 0 ≠ 0 ∧
      star ((sem x 2).K j 0 0) * (sem x 2).K j 0 1 + star ((sem x 2).K j 1 0) * (sem x 2).K j 1 1 = 0 := by
  have key : ∀ R : RawInst Sit, R = quarterRaw x → ∀ j : Fin R.n, j.val < 16 →
      (∀ a b, ‖R.K j a b‖ = ‖R.K j 0 0‖) ∧ R.K j 0 0 ≠ 0 ∧
        star (R.K j 0 0) * R.K j 0 1 + star (R.K j 1 0) * R.K j 1 1 = 0 := by
    intro R hR
    subst hR
    intro j hj
    have e : j = Fin.castAdd 16 (⟨j.val, hj⟩ : Fin 16) := Fin.ext rfl
    rw [e]
    exact APFSib.MakeResThm.quarter_success_flat x ⟨j.val, hj⟩
  exact key _ (h2 x) j hj

/-- **For the one world, the making has a form at every situation, and tells flat resources.** For every sem whose
instrument 1 is the one world's x-reading and instrument 2 its quarter word, and every rule of meeting: from every
situation the making has a form in which every path told a resource ψ has a rank-one map with left vector ψ, ψ is
a multiple, not nought, of a flat resource with unit phases, and the carriers stay where they are. -/
theorem for_the_one_world_the_making_has_a_form_at_every_situation_and_tells_flat_resources
    (sem : (s : Sit) → Fin 4 → Inst Sit)
    (h1 : ∀ s, (⟨(sem s 1).n, (sem s 1).K, (sem s 1).next⟩ : RawInst Sit) = worldXread s)
    (h2 : ∀ s, (⟨(sem s 2).n, (sem s 2).K, (sem s 2).next⟩ : RawInst Sit) = quarterRaw s)
    (meets : Sit → Sit → Bool) (s : Fin 4 → Sit) :
    ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Option (Fin 2 × Fin 2 → ℂ)) (endS : ι → Fin 4 → Sit) (K : ι → M4),
      PFormAt (makeP sem meets) s ι tag endS K ∧
      (∀ p ψ, tag p = some ψ → (∃ ρ : Fin 2 × Fin 2 → ℂ, K p = Matrix.vecMulVec ψ ρ) ∧
        ∃ (c : ℂ) (u1 u2 : Fin 2 → ℂ), c ≠ 0 ∧ (∀ x, ‖u1 x‖ = 1) ∧ (∀ y, ‖u2 y‖ = 1) ∧ ψ = c • flatRes u1 u2) ∧
      (∀ p, endS p 0 = s 0 ∧ endS p 1 = s 1) := by
  obtain ⟨rdSide, axis, hc, -⟩ := APFOne.ReadAxisThm.the_x_reading_leaves_a_corner_read_on_a_unit_axis sem h1
  have hx : ∀ (x : Sit) (j : Fin (sem x 1).n), ∃ (κ : ℂ) (ρ : Fin 2 → ℂ),
      (sem x 1).K j = κ • Matrix.vecMulVec (cornerOf j) ρ := fun x j => by
    obtain ⟨κ, h⟩ := hc x j
    exact ⟨κ, _, h⟩
  obtain ⟨ι, inst, tag, endS, K, hF, hP, hE⟩ := make_form sem meets hx s
  refine ⟨ι, inst, tag, endS, K, hF, fun p ψ hψ => ?_, hE⟩
  obtain ⟨hK, x1, j1, x2, j2, x3, j3, x4, j4, x5, j5, r, h3, h4, h5, hψe⟩ := hP p ψ hψ
  obtain ⟨a3, b3, c3⟩ := quarter_success_flat_sem sem h2 x3 j3 h3
  obtain ⟨a4, b4, -⟩ := quarter_success_flat_sem sem h2 x4 j4 h4
  obtain ⟨a5, b5, c5⟩ := quarter_success_flat_sem sem h2 x5 j5 h5
  refine ⟨hK, ?_⟩
  rw [hψe]
  exact resVec_flat _ _ _ j1 j2 r a3 b3 a4 b4 a5 b5 c5

end TheOneWorld

end APFSib.MakeProgThm
