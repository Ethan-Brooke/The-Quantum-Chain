/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_far_takes_records
title: Where records are joint between neighbouring contexts and one record follows another only through a context they share, a record k contexts away is not reached in fewer than k records; and in the regular pattern the order so generated is the order of two ways, its cone is the relay handed on one way only, and a context's own records lie in one line
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 9f6cddac045b6a520046bf23c783d02c92d9814930f98722bb654fb553a8c502), kept in Old/ as
 Thm_APFPaper6_far_takes_records_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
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
source: Def_APFPaper6_JointRecordOrder; Def_APFPaper6_OrderCone; Thm_APFPaper6_two_way_cone (pass 55).
 Paper 3 v3.23:1622-1650, 1456-1470, 1693. Paper 6 Supplement v2.26:994-1008 (the signature theorem: the
 timelike direction is the direction of unrecoverable accumulation; spacelike directions are those of
 reversible variation), 1076-1080, 1111-1115 ("the partial order derived from L_irr"). Paper 0
 v6.3.2:3492-3510. The author, 2026-11-18 21:14 HST: "its an artifact of the refresh rate of distinction".
consumes_inputs: none. The first three results are about any pattern of joint records on a line. The rest
 are about the supplied regular pattern.
statement: (sharesContext_iff_partyTo) two records share a context exactly when some context is party to
 both. (far_takes_records) if every step goes to a record sharing a context with the one before, n steps
 move the bond by at most n either way. (chainOf_iff_reflTransGen) being reached in some number of steps is
 the order generated by the steps. In the regular pattern: (next_sharesContext, next_one_layer_later) the
 next record of a context of e shares that context and is one layer later. (before_iff_le) the order
 generated by "next" is the order of the two ways. (every_route_has_layers_later_records) every route from
 e to f has exactly as many records as f is layers later. (le_iff_no_further_than_later) f is after e
 exactly when it is at most as many contexts away, either way, as it is layers later. (brick_onCone_iff) f
 is on the cone of e exactly when it is after e and exactly as many contexts away as layers later.
 (a_relay_is_on_the_cone) records handed on one way only are on the cone. (the_same_pair_again_is_inside)
 the next joint record of the same two contexts is inside it. (a_contexts_records_are_in_one_line,
 one_record_of_a_context_at_a_layer, every_context_has_a_record_at_every_layer) each context is party to
 exactly one record at each layer, and its records are ordered. (interval_is_four_times_the_cells) layers
 later squared less contexts away squared is four times the cells of the two ways.
reading: pass 55 put the rate in by hand. Here it is not put in. It follows from two things the papers
 say of a record (it is one fact at two interfaces; each interface's commitments come in an order) and one
 thing this seat supplies (the two are neighbours on a line). No speed is named anywhere; "one context a
 record" is a count of how many joint records it takes to pass something on. In the regular pattern
 everything between is held, so the order alone reads the true cone with no exception at one record.
not_claimed: that the contexts of the framework stand on a line or pair only with neighbours; that the
 regular pattern is forced (its source in the papers would be the monogamy lemma, NOT read in its own
 paper); three dimensions of space; that the order of records is the order of cause; any clock.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_JointRecordOrder
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace APFPaper6.JointRecords

open APFPaper6.OrderCone

theorem sharesContext_iff_partyTo {E : Type*} (bond : E → ℤ) (e f : E) :
    SharesContext bond e f ↔ ∃ c : ℤ, PartyTo bond c e ∧ PartyTo bond c f := by
  unfold SharesContext PartyTo
  constructor
  · rintro (h | h | h)
    · exact ⟨bond e, Or.inl rfl, Or.inl h.symm⟩
    · exact ⟨bond e + 1, Or.inr rfl, Or.inl h.symm⟩
    · exact ⟨bond e, Or.inl rfl, Or.inr h.symm⟩
  · rintro ⟨c, hc1, hc2⟩
    omega

/-- A record `k` contexts away is not reached in fewer than `k` records. -/
theorem far_takes_records {E : Type*} (bond : E → ℤ) (step : E → E → Prop)
    (hshare : ∀ e f : E, step e f → SharesContext bond e f) (n : ℕ) (e f : E)
    (h : ChainOf step n e f) :
    bond f - bond e ≤ (n : ℤ) ∧ bond e - bond f ≤ (n : ℤ) := by
  induction h with
  | refl e =>
    constructor <;> simp
  | tail _ hstep ih =>
    have hs := hshare _ _ hstep
    unfold SharesContext at hs
    push_cast
    omega

theorem chainOf_iff_reflTransGen {E : Type*} (step : E → E → Prop) (e f : E) :
    (∃ n : ℕ, ChainOf step n e f) ↔ Relation.ReflTransGen step e f := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | refl e => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep
  · intro h
    induction h with
    | refl => exact ⟨0, ChainOf.refl e⟩
    | tail _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, ChainOf.tail hn hstep⟩

theorem next_sharesContext (e f : ℤ × ℤ) (h : next e f) : SharesContext bond e f := by
  unfold SharesContext bond
  rcases h with h | h <;>
    · rw [h]
      dsimp only
      omega

theorem next_one_layer_later (e f : ℤ × ℤ) (h : next e f) : layer f = layer e + 1 := by
  unfold layer
  rcases h with h | h <;>
    · rw [h]
      dsimp only
      omega

theorem next_le (e f : ℤ × ℤ) (h : next e f) : e ≤ f := by
  rcases h with h | h
  · rw [h]
    exact Prod.le_def.mpr ⟨by dsimp only; omega, le_rfl⟩
  · rw [h]
    exact Prod.le_def.mpr ⟨le_rfl, by dsimp only; omega⟩

theorem reaches_along_the_first_way (u v : ℤ) (n : ℕ) :
    Relation.ReflTransGen next (u, v) (u + (n : ℤ), v) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail ih (Or.inl ?_)
    dsimp only
    push_cast
    rw [add_assoc]

theorem reaches_along_the_second_way (u v : ℤ) (m : ℕ) :
    Relation.ReflTransGen next (u, v) (u, v + (m : ℤ)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail ih (Or.inr ?_)
    dsimp only
    push_cast
    rw [add_assoc]

/-- The order generated by "the next record of a shared context" is the order of the two ways. -/
theorem before_iff_le (e f : ℤ × ℤ) : Relation.ReflTransGen next e f ↔ e ≤ f := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans ih (next_le _ _ hstep)
  · intro h
    obtain ⟨u, v⟩ := e
    obtain ⟨u', v'⟩ := f
    have h1 : u ≤ u' := (Prod.le_def.mp h).1
    have h2 : v ≤ v' := (Prod.le_def.mp h).2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h2)
    have hu : u' = u + (n : ℤ) := by omega
    have hv : v' = v + (m : ℤ) := by omega
    rw [hu, hv]
    exact Relation.ReflTransGen.trans (reaches_along_the_first_way u v n)
      (reaches_along_the_second_way (u + (n : ℤ)) v m)

/-- Every route from `e` to `f` has exactly as many records as `f` is layers later. -/
theorem every_route_has_layers_later_records (n : ℕ) (e f : ℤ × ℤ) (h : ChainOf next n e f) :
    layer f = layer e + (n : ℤ) := by
  induction h with
  | refl e => simp
  | tail _ hstep ih =>
    rw [next_one_layer_later _ _ hstep, ih]
    push_cast
    ring

/-- After means: at most as many contexts away, either way, as layers later. -/
theorem le_iff_no_further_than_later (e f : ℤ × ℤ) :
    e ≤ f ↔ bond f - bond e ≤ layer f - layer e ∧ bond e - bond f ≤ layer f - layer e := by
  rw [Prod.le_def]
  unfold bond layer
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- On the cone means: after, and exactly as many contexts away as layers later. -/
theorem brick_onCone_iff (e f : ℤ × ℤ) :
    OnCone e f ↔ e ≤ f ∧ (bond f - bond e = layer f - layer e ∨
      bond e - bond f = layer f - layer e) := by
  rw [APFPaper6.TwoWayWorld.onCone_iff_one_way]
  unfold bond layer
  constructor
  · rintro ⟨hle, h | h⟩
    · exact ⟨hle, Or.inr (by omega)⟩
    · exact ⟨hle, Or.inl (by omega)⟩
  · rintro ⟨hle, h | h⟩
    · exact ⟨hle, Or.inr (by omega)⟩
    · exact ⟨hle, Or.inl (by omega)⟩

/-- Records handed on one way only are on the cone. -/
theorem a_relay_is_on_the_cone (e : ℤ × ℤ) (n : ℕ) :
    OnCone e (e.1 + (n : ℤ), e.2) ∧ OnCone e (e.1, e.2 + (n : ℤ)) := by
  constructor
  · rw [APFPaper6.TwoWayWorld.onCone_iff_one_way]
    exact ⟨Prod.le_def.mpr ⟨by dsimp only; omega, le_rfl⟩, Or.inr rfl⟩
  · rw [APFPaper6.TwoWayWorld.onCone_iff_one_way]
    exact ⟨Prod.le_def.mpr ⟨le_rfl, by dsimp only; omega⟩, Or.inl rfl⟩

/-- The next joint record of the same two contexts is inside the cone. -/
theorem the_same_pair_again_is_inside (e : ℤ × ℤ) :
    InsideCone e (e.1 + 1, e.2 + 1) ∧ bond (e.1 + 1, e.2 + 1) = bond e ∧
      layer (e.1 + 1, e.2 + 1) = layer e + 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [APFPaper6.TwoWayWorld.insideCone_iff_both_ways]
    constructor <;>
      · dsimp only
        omega
  · unfold bond
    dsimp only
    omega
  · unfold layer
    dsimp only
    omega

/-- A context's own records lie in one line. -/
theorem a_contexts_records_are_in_one_line (c : ℤ) (e f : ℤ × ℤ) (he : PartyTo bond c e)
    (hf : PartyTo bond c f) : e ≤ f ∨ f ≤ e := by
  unfold PartyTo bond at he hf
  rw [Prod.le_def, Prod.le_def]
  omega

theorem one_record_of_a_context_at_a_layer (c : ℤ) (e f : ℤ × ℤ) (he : PartyTo bond c e)
    (hf : PartyTo bond c f) (hl : layer e = layer f) : e = f := by
  unfold PartyTo bond at he hf
  unfold layer at hl
  apply Prod.ext <;> omega

theorem every_context_has_a_record_at_every_layer (c t : ℤ) :
    ∃ e : ℤ × ℤ, PartyTo bond c e ∧ layer e = t := by
  rcases Int.emod_two_eq_zero_or_one (t + c) with h | h
  · refine ⟨((t + c) / 2, (t - c) / 2), ?_, ?_⟩
    · unfold PartyTo bond
      dsimp only
      omega
    · unfold layer
      dsimp only
      omega
  · refine ⟨((t + c - 1) / 2, (t - c + 1) / 2), ?_, ?_⟩
    · unfold PartyTo bond
      dsimp only
      omega
    · unfold layer
      dsimp only
      omega

/-- Layers later squared less contexts away squared is four times the cells of the two ways. -/
theorem interval_is_four_times_the_cells (e f : ℤ × ℤ) :
    (layer f - layer e) ^ 2 - (bond f - bond e) ^ 2 = 4 * ((f.1 - e.1) * (f.2 - e.2)) := by
  unfold layer bond
  ring

end APFPaper6.JointRecords
