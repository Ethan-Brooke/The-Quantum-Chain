/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_a_program_with_trees_set_after_its_paths_has_for_its_channel_the_sum_over_its_paths_of_the_trees_channels_and_product_leaves_and_ends_from_theirs
title: A program with trees set after its paths has, for its channel, the sum over its paths of the trees'
 channels; and product leaves and ends from theirs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 10:54 Pacific: "proceed", to this seat's line on the repeated round and on the
 channel of a program with trees set after its paths. It is point 3 of this seat's reading of 09:03 of the
 builder's row 232. The builder's row 232 (kronS, resInS, readOutS, chanS, ProductLeavesS, kronS_mul, kronS_resIn,
 chanS_of_form, whose proof the first theorem follows) and row 193 (EndsIn); row 221 (WFormAt); row 223
 (HasPaths).
status: PROVED, for any split of the four numbers into held and helpers, all instruments and every rule of
 meeting. It asks nothing of any world.
statement: in words. P is a program with a form at s; k sets a tree after each end, by what the end is told and
 where it is; σ splits the four numbers into held and helpers.
 1. (chanS_iter) A tree's channel on the held, as a sum over its leaves and the helpers' corners.
 2. (chanS_of_form_then) Where each path's map is a map fa on the held beside a map fb on the helpers, the
    channel of P with k set after it, from the helpers' start w on ρ, is the sum over the paths of the channel
    of the tree set after that path, from the start fb w, on fa ρ faᴴ.
 3. (product_of_form_then, ends_of_form_then) If each path's map and each such tree's leaves are maps on the held
    beside maps on the helpers, so are the leaves of P with k set after it; and if each such tree ends where Inv
    holds, so does it.
 4. (chanS_of_paths_then, product_of_paths_then, ends_of_paths_then) The same, said of the program's paths.
note: The trees set after a path may turn on what the path's end is told. Nothing here says they undo anything.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_for_any_split_of_the_four_numbers_trees_near_each_gate_with_product_leaves_chain_and_for_three_held_and_one_helper_every_product_of_gates_is_approached_on_rank_eight
import Theorems.Thm_APFSib_a_form_on_the_helpers_corners_is_a_form_on_the_sixteen_with_its_paths_and_its_weight_and_one_program_then_another_has_the_firsts_paths_each_followed_by_the_seconds

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.ResWorld APFSib.ResRetry APFOne.Chain APFOne.Split
  APFOne.SplitThm APFSib.Fragment APFSib.HelperProg APFSib.OneTry APFSib.TryPaths

namespace APFSib.AfterProgThm

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- A tree's channel on the held, as a sum over its leaves and the helpers' corners. -/
theorem chanS_iter {J : Type} {Bt : J → Type} {isem : ∀ s, Bt s → InstM W4 J} (σ : W4 ≃ X × Y) {s : J}
    (t : TreeM Bt isem s) (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    chanS σ t w ρ = ∑ l, ∑ y, (readOutS σ y * leafKM t l * resInS σ w) * ρ *
      (readOutS σ y * leafKM t l * resInS σ w)ᴴ := by
  unfold chanS
  rw [Fintype.sum_prod_type]

variable {S : Type} {A : S → Type} {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type}

/-- **The channel of a program with trees set after its paths.** -/
theorem chanS_of_form_then (σ : W4 ≃ X × Y) (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι]
    (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (fa : ι → Matrix X X ℂ) (fb : ι → Matrix Y Y ℂ)
    (hK : ∀ p, K p = kronS σ (fa p) (fb p)) (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    chanS σ (P k s) w ρ = ∑ p, chanS σ (k (tag p) (endS p)) (fb p *ᵥ w) (fa p * ρ * (fa p)ᴴ) := by
  rw [chanS_iter, h.1 k (Matrix X X ℂ)
    (fun L => ∑ y, (readOutS σ y * L * resInS σ w) * ρ * (readOutS σ y * L * resInS σ w)ᴴ)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [chanS_iter]
  refine Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun y _ => ?_))
  have e : readOutS σ y * (leafKM (k (tag p) (endS p)) l' * K p) * resInS σ w =
      readOutS σ y * leafKM (k (tag p) (endS p)) l' * resInS σ (fb p *ᵥ w) * fa p := by
    rw [hK p]
    simp only [Matrix.mul_assoc]
    rw [kronS_resIn]
  rw [e, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq X] [DecidableEq Y] in
/-- The leaves of a program with trees set after its paths are products where the paths' maps and the trees'
leaves are. -/
theorem product_of_form_then (σ : W4 ≃ X × Y) (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι]
    (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hK : ∀ p, ∃ (A' : Matrix X X ℂ) (B : Matrix Y Y ℂ), K p = kronS σ A' B)
    (hk : ∀ p, ProductLeavesS σ (k (tag p) (endS p))) : ProductLeavesS σ (P k s) := by
  intro l
  obtain ⟨p, l', hl, -⟩ := h.2 k l
  obtain ⟨A1, B1, h1⟩ := hK p
  obtain ⟨A2, B2, h2⟩ := hk p l'
  exact ⟨A2 * A1, B2 * B1, by rw [hl, h1, h2, kronS_mul]⟩

/-- A program with trees set after its paths ends where the trees do. -/
theorem ends_of_form_then (P : HProg sem meets T) (s : Fin 4 → S) (ι : Type) [Fintype ι]
    (tag : ι → T) (endS : ι → Fin 4 → S) (K : ι → Matrix W4 W4 ℂ) (h : WFormAt P s ι tag endS K)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (Inv : (Fin 4 → S) → Prop)
    (hk : ∀ p, EndsIn Inv (k (tag p) (endS p))) : EndsIn Inv (P k s) := by
  intro l
  obtain ⟨p, l', -, he⟩ := h.2 k l
  rw [he]
  exact hk p l'

/-! ## The same, said of the program's paths -/

/-- **The channel of a program with trees set after its paths,** as a sum over the paths. -/
theorem chanS_of_paths_then (σ : W4 ≃ X × Y) (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hP : HasPaths P s m)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (fa : T × (Fin 4 → S) × Matrix W4 W4 ℂ → Matrix X X ℂ)
    (fb : T × (Fin 4 → S) × Matrix W4 W4 ℂ → Matrix Y Y ℂ)
    (hK : ∀ x ∈ m, x.2.2 = kronS σ (fa x) (fb x)) (w : Y → ℂ) (ρ : Matrix X X ℂ) :
    chanS σ (P k s) w ρ =
      (m.map fun x => chanS σ (k x.1 x.2.1) (fb x *ᵥ w) (fa x * ρ * (fa x)ᴴ)).sum := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := hP
  rw [chanS_of_form_then σ P s ι tag endS K hW k (fun p => fa (tag p, endS p, K p))
    (fun p => fb (tag p, endS p, K p))
    (fun p => hK (tag p, endS p, K p) (Multiset.mem_map.mpr ⟨p, Finset.mem_univ_val p, rfl⟩)) w ρ,
    Multiset.map_map]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem product_of_paths_then (σ : W4 ≃ X × Y) (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hP : HasPaths P s m)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s)
    (hK : ∀ x ∈ m, ∃ (A' : Matrix X X ℂ) (B : Matrix Y Y ℂ), x.2.2 = kronS σ A' B)
    (hk : ∀ x ∈ m, ProductLeavesS σ (k x.1 x.2.1)) : ProductLeavesS σ (P k s) := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := hP
  exact product_of_form_then σ P s ι tag endS K hW k
    (fun p => hK (tag p, endS p, K p) (Multiset.mem_map.mpr ⟨p, Finset.mem_univ_val p, rfl⟩))
    (fun p => hk (tag p, endS p, K p) (Multiset.mem_map.mpr ⟨p, Finset.mem_univ_val p, rfl⟩))

theorem ends_of_paths_then (P : HProg sem meets T) (s : Fin 4 → S)
    (m : Multiset (T × (Fin 4 → S) × Matrix W4 W4 ℂ)) (hP : HasPaths P s m)
    (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (Inv : (Fin 4 → S) → Prop)
    (hk : ∀ x ∈ m, EndsIn Inv (k x.1 x.2.1)) : EndsIn Inv (P k s) := by
  obtain ⟨ι, inst, tag, endS, K, hW, rfl⟩ := hP
  exact ends_of_form_then P s ι tag endS K hW k Inv
    (fun p => hk (tag p, endS p, K p) (Multiset.mem_map.mpr ⟨p, Finset.mem_univ_val p, rfl⟩))

end APFSib.AfterProgThm
