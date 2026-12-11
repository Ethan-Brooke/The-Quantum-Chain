/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_eight_kinds_and_the_count_of_held_states
title: At the place with three marks a kind is one of eight, each of the eight is the kind of some number, and the held states of a context correspond one to one with 512 keys
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind and
 NOTE_derivation_pass_86, section 5, where these counts were by hand.
status: PROVED of a SUPPLIED world. No declared input is consumed.
consumes_inputs: none.
statement:
 - (nothing_held_is_shut_on_every_side, a_kind_is_one_of_eight,
   every_one_of_the_eight_is_the_kind_of_some_number, there_are_eight_kinds)
 - (one_side_shut_tells_the_side, the_keys_number_512,
   the_key_of_a_raw_state_has_one_of_the_eight_kinds, every_key_is_the_key_of_a_raw_state)
 - (the_held_states_of_a_context_are_512) there is a map from keys to continuation classes that is one
   to one on the keys whose kind is one of the eight and takes them onto the continuation classes of
   the context's raw states; those keys are sixty-four times eight, 512.
not claimed: anything about how often. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights
import Theorems.Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- Where nothing is held every side is shut. -/
theorem nothing_held_is_shut_on_every_side : kindOf ⟨0, 0, 0, 0⟩ = fun _ => true := by
  funext i
  obtain ⟨j, s⟩ := i
  rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide

/-- A kind is one of eight. -/
theorem a_kind_is_one_of_eight (q : Num4) : kindOf q ∈ eightKinds := by
  by_cases h : ∃ i, kindOf q i = true
  · obtain ⟨i, hi⟩ := h
    by_cases h2 : ∃ i', i' ≠ i ∧ kindOf q i' = true
    · obtain ⟨i', hne, hi'⟩ := h2
      have hq := two_sides_are_shut_only_where_nothing_is_held q i i' (Ne.symm hne) hi hi'
      rw [hq, nothing_held_is_shut_on_every_side]
      exact Finset.mem_insert_self _ _
    · have e : kindOf q = fun j => decide (j = i) := by
        funext j
        by_cases hj : j = i
        · rw [hj, hi]
          simp
        · have hf : kindOf q j = false := by
            rw [← Bool.not_eq_true]
            intro hc
            exact h2 ⟨j, hj, hc⟩
          rw [hf]
          simp [hj]
      rw [e]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · have e : kindOf q = fun _ => false := by
      funext j
      rw [← Bool.not_eq_true]
      intro hc
      exact h ⟨j, hc⟩
    rw [e]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- Each of the eight is the kind of some number. -/
theorem every_one_of_the_eight_is_the_kind_of_some_number (k : Fin 3 × Bool → Bool)
    (hk : k ∈ eightKinds) : ∃ q : Num4, kindOf q = k := by
  rcases Finset.mem_insert.mp hk with rfl | hk
  · exact ⟨⟨0, 0, 0, 0⟩, nothing_held_is_shut_on_every_side⟩
  rcases Finset.mem_insert.mp hk with rfl | hk
  · refine ⟨⟨1, 0, 2, 0⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  obtain ⟨⟨j, t⟩, _, rfl⟩ := Finset.mem_image.mp hk
  rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases t
  · refine ⟨⟨1, 0, 0, 0⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  · refine ⟨⟨0, 0, 1, 0⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  · refine ⟨⟨1, 0, 0, -1⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  · refine ⟨⟨1, 0, 0, 1⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  · refine ⟨⟨1, 0, 1, 0⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide
  · refine ⟨⟨1, 0, -1, 0⟩, ?_⟩
    funext i
    obtain ⟨j, s⟩ := i
    rcases every_mark_counted_from_here j with rfl | rfl | rfl <;> cases s <;> decide

/-- Different sides give different kinds with that one side shut. -/
theorem one_side_shut_tells_the_side :
    Function.Injective (fun i : Fin 3 × Bool => fun j : Fin 3 × Bool => decide (j = i)) := by
  intro i i' e
  have h := congrFun e i
  simp at h
  exact h

/-- There are eight kinds. -/
theorem there_are_eight_kinds : eightKinds.card = 8 := by
  unfold eightKinds
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ one_side_shut_tells_the_side]
  · rfl
  · intro h
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
    have h1 := congrFun e i
    simp at h1
  · intro h
    rcases Finset.mem_insert.mp h with e | h
    · have h1 := congrFun e (0, true)
      simp at h1
    · obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
      have h1 := congrFun e (0, true)
      have h2 := congrFun e (0, false)
      simp at h1 h2
      rw [← h1] at h2
      simp at h2

/-- The keys are 512: sixty-four ways the six records can read, times eight kinds. -/
theorem the_keys_number_512 : Fintype.card (Rc → Bool) * eightKinds.card = 512 := by
  rw [there_are_eight_kinds, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- The kind in the key of a raw state is one of the eight. -/
theorem the_key_of_a_raw_state_has_one_of_the_eight_kinds (x : St) : (keyOf x).2 ∈ eightKinds :=
  a_kind_is_one_of_eight x.2

/-- Every way the records can read, with any one of the eight kinds, is the key of some raw state. -/
theorem every_key_is_the_key_of_a_raw_state (k : (Rc → Bool) × (Fin 3 × Bool → Bool))
    (hk : k.2 ∈ eightKinds) : ∃ x : St, keyOf x = k := by
  obtain ⟨q, hq⟩ := every_one_of_the_eight_is_the_kind_of_some_number k.2 hk
  exact ⟨(k.1, q), Prod.ext rfl hq⟩

/-- The held states of a context are 512: some map from keys to continuation classes is one to one on
the keys whose kind is one of the eight, and takes them onto the continuation classes of the context's
raw states; and those keys are sixty-four times eight. -/
theorem the_held_states_of_a_context_are_512 (g : Fin 3) :
    ∃ f : (Rc → Bool) × (Fin 3 × Bool → Bool) → (WordFrom Fr g → Prop),
      Set.InjOn f {k | k.2 ∈ eightKinds} ∧
      f '' {k | k.2 ∈ eightKinds} = Set.range (InClass g) ∧
      Fintype.card (Rc → Bool) * eightKinds.card = 512 := by
  classical
  let f : (Rc → Bool) × (Fin 3 × Bool → Bool) → (WordFrom Fr g → Prop) := fun k =>
    if h : ∃ x : St, keyOf x = k then InClass g h.choose else fun _ => False
  have hf : ∀ x : St, f (keyOf x) = InClass g x := by
    intro x
    have hex : ∃ x0 : St, keyOf x0 = keyOf x := ⟨x, rfl⟩
    show (if h : ∃ x0 : St, keyOf x0 = keyOf x then InClass g h.choose else fun _ => False) =
      InClass g x
    rw [dif_pos hex]
    have e : (hex.choose.1, kindOf hex.choose.2) = (x.1, kindOf x.2) := hex.choose_spec
    exact states_alike_in_records_and_kind_are_one_held_state g _ _ (Prod.mk.inj e).1
      (Prod.mk.inj e).2
  refine ⟨f, ?_, ?_, the_keys_number_512⟩
  · intro k1 h1 k2 h2 e
    obtain ⟨x1, rfl⟩ := every_key_is_the_key_of_a_raw_state k1 h1
    obtain ⟨x2, rfl⟩ := every_key_is_the_key_of_a_raw_state k2 h2
    rw [hf, hf] at e
    obtain ⟨a, b⟩ := (what_is_held_at_a_mark_is_the_records_and_the_kind g x1 x2).mp e
    exact Prod.ext a b
  · ext c
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨x, rfl⟩ := every_key_is_the_key_of_a_raw_state k hk
      exact ⟨x, (hf x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨keyOf x, the_key_of_a_raw_state_has_one_of_the_eight_kinds x, hf x⟩

end APFPaper6.MarkWorld
