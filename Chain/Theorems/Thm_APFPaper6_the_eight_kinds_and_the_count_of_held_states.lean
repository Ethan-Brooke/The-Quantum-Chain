/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_eight_kinds_and_the_count_of_held_states
title: At the place with three marks a kind is one of eight, each of the eight is the kind of some number, and the held states of a context correspond one to one with 512 keys
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 e7202cdaeb96d69a46714f84c27afaa355898f1852fe9e68d6030b6454f75e77), kept in Old/ as
 Thm_APFPaper6_the_eight_kinds_and_the_count_of_held_states_pre-restating_v189_2026-11-21.lean. No
 declaration is changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed,
 not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 24 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 3 of the
 24 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
 reading or a supplied world. This entry does not say that any of them is the form of an input.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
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
