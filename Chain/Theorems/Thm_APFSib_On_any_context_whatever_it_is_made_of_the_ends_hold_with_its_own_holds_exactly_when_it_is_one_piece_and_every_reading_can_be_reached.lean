/-
name: APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
title: On any context whatever it is made of the ends hold with its own holds exactly when it is one piece and every reading can be reached
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A context is anything with states, rings that are read, and steps. A hold is a run of its steps that neither joins nor parts families that read alike and goes with the common knock. The way back is on the readings (Auditor 325). one_output_before and net_of_a_hold are proofs of the builder, unchanged.
 Proved here: sgn_cases, sgn_inj, one_output_before, net_of_a_hold, net_one, alike_one, every_hold_rearranges_the_outputs, what_rearranges_is_a_hold, holds_after_holds, every_hold_is_among_them, doing_nothing_is_a_hold, one_after_another, every_hold_has_a_way_back, back_again, reached_when_nothing_of_a_reading_rests, each_is_turned, finitely_many, added_up_over_all, one_piece_is_enough, enough_makes_one_piece, times_a_run, holds_span, times_a_family, every_event_has_an_allowed_twin, the_twin_returns_the_same, every_question_has_an_allowed_twin, every_measurement_has_an_allowed_twin, every_change_has_an_allowed_twin, complex_sound_with_fewer_moves, the_far_end_with_fewer_moves, every_channel_is_approached_with_fewer_moves, effects_of_allowed_runs_span, every_loop_has_an_allowed_twin, readings_that_agree_on_allowed_runs_agree, strong_equivalence_needs_no_more, the_null_sums_of_allowed_runs, allowed_questions_tell_all, the_two_members_holds_generate, a_question_of_both_is_there, spanning_makes_one_piece, holds_prepare_every_class, the_ends_hold_exactly_when_it_is_one_piece.
note: That a context in the world is one piece is a meaning for the example and a charge if said of the world (Auditor 325). Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Theorems.Thm_APFSib_The_results_on_held_rings_need_no_two_rings_swapped_alone_but_only_that_no_ring_is_stuck_and_at_two_rings_that_asks_for_the_swap_itself
import Theorems.Thm_APFSib_The_two_members_of_one_context_compose_as_the_tree_has_it_with_allowed_runs_alone_when_no_ring_of_either_is_stuck
import Definitions.Def_APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck
import Definitions.Def_APFSib_TwoMembersOfOneContextTogetherWithAllowedRunsAlone

set_option autoImplicit false

namespace APFSib.EveryContext

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open APFSib.FewerMoves (run_form near_eq runNum_app runNum_flat whole_number_matrices)

open scoped ComplexOrder

variable {n : ℕ}

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

theorem sgn_inj {a b : Bool} (h : sgn a = sgn b) : a = b := by cases a <;> cases b <;> simp [sgn] at h ⊢

/-- **1. Each output after goes by one output before.** Let a step keep nets. Then each output after it reads what one output before
read, turned over or not. No way back is asked, and no common knock. -/
theorem one_output_before (f : Outs n → Outs n) (h : KeepsNets f) (q : Fin n × Bool) :
    ∃ (p : Fin n × Bool) (s : Bool), ∀ x, f x q = xor (x p) s := by
  classical
  let g : Outs n → ℤ := fun x => sgn (f x q)
  let off : Outs n → Finset (Fin n × Bool) := fun x => Finset.univ.filter fun p => x p = false
  -- any reading is had from the full one, a mark taken off at a time
  have key : ∀ x, g x = g allOn + ∑ p ∈ off x, (g (offAt p) - g allOn) := by
    intro x
    have e := h ([x] ++ List.replicate (off x).card allOn) ([allOn] ++ (off x).toList.map offAt) (fun i => by
      have r : ((off x).toList.map fun p => sgn (offAt p i)).sum = (off x).card - 2 * (if i ∈ off x then 1 else 0) := by
        rw [Finset.sum_map_toList]
        have t : ∀ p, sgn (offAt p i) = 1 - 2 * (if i = p then 1 else 0) := fun p => by
          by_cases c : i = p <;> simp [offAt, sgn, c]
        simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp only [net, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate,
        List.sum_replicate, List.map_map, Function.comp_def, r]
      cases c : x i
      · simp [off, c, sgn, allOn]; ring
      · simp [off, c, sgn, allOn]) q
    simp only [net, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_replicate,
      List.sum_replicate, List.map_map, Function.comp_def, Finset.sum_map_toList] at e
    have e' : g x + (off x).card * g allOn = g allOn + ∑ p ∈ off x, g (offAt p) := by simpa [g] using e
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- a reading and its reverse leave nothing
  have rev : g (fun _ => false) = - g allOn := by
    have e := h [allOn, fun _ => false] [] (fun i => by simp [net, allOn, sgn]) q
    simp only [net, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
    have : g allOn + g (fun _ => false) = 0 := by simpa [g] using e
    linarith
  let A : Finset (Fin n × Bool) := Finset.univ.filter fun p => g (offAt p) ≠ g allOn
  have two : ∀ p, g (offAt p) - g allOn = if p ∈ A then -2 * g allOn else 0 := by
    intro p
    by_cases c : g (offAt p) = g allOn
    · simp [A, c]
    · have a1 := sgn_cases (f (offAt p) q)
      have a2 := sgn_cases (f allOn q)
      have m : p ∈ A := by simp [A, c]
      rw [if_pos m]
      change g (offAt p) = 1 ∨ g (offAt p) = -1 at a1
      change g allOn = 1 ∨ g allOn = -1 at a2
      rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> simp [a1, a2] at c ⊢
  have key' : ∀ x, g x = g allOn * (1 - 2 * ((off x ∩ A).card : ℤ)) := by
    intro x
    rw [key x, Finset.sum_congr rfl fun p _ => two p, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    ring
  have one : A.card = 1 := by
    have k := key' fun _ => false
    have o : off (fun _ => false) ∩ A = A := by ext p; simp [off]
    rw [rev, o] at k
    have a2 := sgn_cases (f allOn q)
    change g allOn = 1 ∨ g allOn = -1 at a2
    rcases a2 with a2 | a2 <;> rw [a2] at k <;> omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp one
  refine ⟨p, !(f allOn q), fun x => sgn_inj ?_⟩
  change g x = _
  rw [key' x, hp]
  have a2 : g allOn = sgn (f allOn q) := rfl
  cases c : x p
  · have m : off x ∩ {p} = {p} := by ext r; simp only [off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; constructor; exact fun t => t.2; rintro rfl; exact ⟨c, rfl⟩
    rw [m, a2]; cases f allOn q <;> simp [sgn]
  · have m : off x ∩ {p} = ∅ := by
      ext r
      simp only [off, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨t, rfl⟩
      rw [c] at t; exact absurd t (by decide)
    rw [m, a2]; cases f allOn q <;> simp [sgn]

theorem net_of_a_hold (H : Hold n) (P : List (Outs n)) (i : Fin n × Bool) :
    net (P.map H.act) i = sgn (!(xor (H.c i.1) (i.2 && H.b i.1))) * net P (H.σ i.1, xor i.2 (H.b i.1)) := by
  have t : ∀ o : Outs n, sgn (H.act o i) = sgn (!(xor (H.c i.1) (i.2 && H.b i.1))) * sgn (o (H.σ i.1, xor i.2 (H.b i.1))) := fun o => by
    simp only [Hold.act, mono]
    cases o (H.σ i.1, xor i.2 (H.b i.1)) <;> cases xor (H.c i.1) (i.2 && H.b i.1) <;> simp [sgn]
  simp only [net, List.map_map, Function.comp_def, t]
  rw [List.sum_map_mul_left]

variable (F : Context n)

theorem net_one (o : Outs n) (i : Fin n × Bool) : net [o] i = sgn (o i) := by simp [net]

theorem alike_one (x y : F.X) : Alike F [x] [y] ↔ F.reads x = F.reads y := by
  refine ⟨fun h => funext fun i => sgn_inj (by simpa [net_one] using h i), fun h i => by simp [h]⟩

/-- **1. Every hold of every context is one of record 193's:** the listed outputs rearranged, each turned over or not. Nothing about how is supposed. -/
theorem every_hold_rearranges_the_outputs {f : F.X → F.X} (hf : IsHold F f) : ∃ H : Hold n, ∀ x, F.reads (f x) = H.act (F.reads x) := by
  choose s hs using F.every
  let g : Outs n → Outs n := fun o => F.reads (f (s o))
  have gr : ∀ x, g (F.reads x) = F.reads (f x) := fun x =>
    (alike_one F _ _).1 ((hf.neither [s (F.reads x)] [x]).1 ((alike_one F _ _).2 (hs _)))
  have keep : KeepsNets g := fun P P' e => by
    have := (hf.neither (P.map s) (P'.map s)).1 fun i => by simpa [List.map_map, Function.comp_def, hs] using e i
    intro i; simpa [List.map_map, Function.comp_def, g] using this i
  have inj : Function.Injective g := fun o o' e => by
    have := (hf.neither [s o] [s o']).2 ((alike_one F _ _).2 e)
    simpa [hs] using (alike_one F _ _).1 this
  have kn : ∀ o, g (cknock o) = cknock (g o) := fun o => hf.knock (s o) (s (cknock o)) (by rw [hs, hs])
  choose p t hp using fun i : Fin n => one_output_before g keep (i, true)
  have low : ∀ z i, g z (i, false) = xor (cknock z (p i)) (t i) := fun z i => by rw [← hp i (cknock z), kn z]; simp [cknock]
  have sinj : Function.Surjective fun i => (p i).1 := by
    by_contra ns
    obtain ⟨r, hr⟩ : ∃ r, ∀ i, (p i).1 ≠ r := by simpa [Function.Surjective] using ns
    have : g (fun _ => true) = g (fun q => decide (q.1 ≠ r)) := by
      funext ⟨i, b⟩
      cases b
      · rw [low, low]; simp [cknock, hr i]
      · rw [hp, hp]; simp [hr i]
    have := congrFun (inj this) (r, true); simp at this
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 sinj, sinj⟩
  have hσ : ∀ i, σ i = (p i).1 := fun _ => rfl
  refine ⟨⟨σ, fun i => !(p i).2, fun i => xor (t i) (!(p i).2)⟩, fun x => ?_⟩
  rw [← gr]
  funext ⟨i, b⟩
  have e : p i = (σ i, (p i).2) := rfl
  cases b
  · rw [low, e]; simp only [cknock, Hold.act, mono]; cases (p i).2 <;> cases t i <;> simp
  · rw [hp, e]; simp only [Hold.act, mono]; cases (p i).2 <;> cases t i <;> simp

/-- and whatever does that is a hold -/
theorem what_rearranges_is_a_hold {f : F.X → F.X} (H : Hold n) (h : ∀ x, F.reads (f x) = H.act (F.reads x)) : IsHold F f := by
  have nm : ∀ P : List F.X, (P.map f).map F.reads = (P.map F.reads).map H.act := fun P => by simp [h]
  refine ⟨fun P P' => ⟨fun e i => by rw [nm, nm, net_of_a_hold, net_of_a_hold, e], fun e => ?_⟩, fun x y e => by rw [h, h, e, holds_respect_the_common_knock]⟩
  intro ⟨r, b⟩
  have := e (H.σ.symm r, xor b (H.b (H.σ.symm r)))
  rw [nm, nm, net_of_a_hold, net_of_a_hold] at this
  simp only [Equiv.apply_symm_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at this
  refine mul_left_cancel₀ ?_ this
  rcases sgn_cases (!(xor (H.c (H.σ.symm r)) ((xor b (H.b (H.σ.symm r))) && H.b (H.σ.symm r)))) with c | c <;> rw [c] <;> decide

theorem holds_after_holds {f g : F.X → F.X} (hf : IsHold F f) (hg : IsHold F g) : IsHold F (g ∘ f) :=
  ⟨fun P P' => by rw [hf.neither, hg.neither, List.map_map, List.map_map], fun x y e => hg.knock _ _ (hf.knock x y e)⟩

/-- every hold of the context is among them -/
theorem every_hold_is_among_them (u : List F.Step) (h : IsHold F (F.run u)) : ∃ w ∈ holdsIn F, ∀ x, F.reads (F.run u x) = doneTo (holdsOf w) (F.reads x) := by
  obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs F h
  obtain ⟨w, hw⟩ := every_hold_is_a_run H
  exact ⟨w, ⟨u, h, fun x => by rw [hH, hw]⟩, fun x => by rw [hH, hw]⟩

theorem doing_nothing_is_a_hold : ([] : List (RMove n)) ∈ holdsIn F :=
  ⟨[], ⟨fun P P' => by rw [show F.run [] = id from rfl, List.map_id, List.map_id], fun _ _ e => e⟩, fun _ => rfl⟩

theorem one_after_another {w w' : List (RMove n)} (h : w ∈ holdsIn F) (h' : w' ∈ holdsIn F) : w ++ w' ∈ holdsIn F := by
  obtain ⟨u, hu, e⟩ := h; obtain ⟨u', hu', e'⟩ := h'
  have r : F.run (u' ++ u) = F.run u ∘ F.run u' := funext fun x => List.foldl_append ..
  refine ⟨u' ++ u, r ▸ holds_after_holds F hu' hu, fun x => ?_⟩
  rw [r, Function.comp_apply, e, e']
  apply phases_tell_all
  rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, mulVec_mulVec]

/-- **Every hold has a way back on the readings, and it is itself a hold,** made of the same steps: do them again until the readings come round. Something the context does not
list may still differ (Auditor 325) -/
theorem every_hold_has_a_way_back (u : List F.Step) (h : IsHold F (F.run u)) : ∃ u', IsHold F (F.run u') ∧ ∀ x, F.reads (F.run u' (F.run u x)) = F.reads x := by
  obtain ⟨H, hH⟩ := every_hold_rearranges_the_outputs F h
  have inj : Function.Injective H.act := fun a b e => by
    obtain ⟨x, rfl⟩ := F.every a; obtain ⟨y, rfl⟩ := F.every b
    rw [← hH, ← hH] at e
    exact (alike_one F x y).1 ((h.neither [x] [y]).2 ((alike_one F _ _).2 e))
  let p : Equiv.Perm (Outs n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite p)
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have many : ∀ k : ℕ, ∃ u', IsHold F (F.run u') ∧ ∀ x, F.reads (F.run u' x) = (p ^ k) (F.reads x) := fun k => by
    induction k with
    | zero => exact ⟨[], ⟨fun P P' => by rw [show F.run [] = id from rfl, List.map_id, List.map_id], fun _ _ e => e⟩, fun _ => rfl⟩
    | succ k ih =>
      obtain ⟨v, hv, e⟩ := ih
      have r : F.run (u ++ v) = F.run v ∘ F.run u := funext fun x => List.foldl_append ..
      refine ⟨u ++ v, r ▸ holds_after_holds F h hv, fun x => ?_⟩
      rw [r, Function.comp_apply, e, hH, pow_succ]; rfl
  obtain ⟨u', hu', e'⟩ := many m
  refine ⟨u', hu', fun x => ?_⟩
  rw [e', hH]
  show (p ^ m * p) (F.reads x) = _
  rw [← pow_succ, e]; rfl

/-- the same, among the runs -/
theorem back_again {w : List (RMove n)} (hw : w ∈ holdsIn F) : ∃ w' ∈ holdsIn F, ∀ o, doneTo (holdsOf w') (doneTo (holdsOf w) o) = o := by
  obtain ⟨u, hu, e⟩ := hw
  obtain ⟨u', hu', e'⟩ := every_hold_has_a_way_back F u hu
  obtain ⟨w', hw', h'⟩ := every_hold_is_among_them F u' hu'
  exact ⟨w', hw', fun o => by obtain ⟨x, rfl⟩ := F.every o; rw [← e, ← h', e']⟩

/-- **The same said another way:** any reading can be reached exactly when nothing that can be said of a reading is left as it is by every hold, but what is so of all of them
or of none -/
theorem reached_when_nothing_of_a_reading_rests : Reached (holdsIn F) ↔ ∀ g : Outs n → Prop, (∀ w ∈ holdsIn F, ∀ o, g (doneTo (holdsOf w) o) ↔ g o) → (∀ o, g o) ∨ ∀ o, ¬ g o := by
  have app : ∀ (w w' : List (RMove n)) o, doneTo (holdsOf (w ++ w')) o = doneTo (holdsOf w) (doneTo (holdsOf w') o) := fun w w' o => by
    apply phases_tell_all
    rw [a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, a_run_does_what_its_matrix_does, ract_app, mulVec_mulVec]
  constructor
  · intro h g hg
    have all : ∀ o, g o ↔ g fun _ => true := fun o => by obtain ⟨w, hw, rfl⟩ := h o; exact hg w hw _
    by_cases t : g fun _ => true
    · exact Or.inl fun o => (all o).2 t
    · exact Or.inr fun o => mt (all o).1 t
  · intro h
    refine (h (fun o => ∃ w ∈ holdsIn F, doneTo (holdsOf w) (fun _ => true) = o) fun w hw o => ⟨fun ⟨v, hv, e⟩ => ?_, fun ⟨v, hv, e⟩ => ?_⟩).resolve_right fun no =>
      no (fun _ => true) ⟨[], doing_nothing_is_a_hold F, rfl⟩
    · obtain ⟨w', hw', b⟩ := back_again F hw
      exact ⟨w' ++ v, one_after_another F hw' hv, by rw [app, e, b]⟩
    · exact ⟨w ++ v, one_after_another F hw hv, by rw [app, e]⟩

theorem each_is_turned (w : List (RMove n)) : ract w ∈ Set.range (turned (n := n)) := by
  obtain ⟨σ, m, e⟩ := run_form w
  refine ⟨(σ, fun a => Fin.ofNat 4 (m a)), ?_⟩
  have f : (fun a => Complex.I ^ ((Fin.ofNat 4 (m a) : Fin 4) : ℕ)) = fun a => Complex.I ^ m a := funext fun a => by
    rw [Fin.val_ofNat]; exact (Complex.I_pow_eq_pow_mod _).symm
  rw [e, turned, f]

theorem finitely_many (A : Set (List (RMove n))) : (ract '' A).Finite :=
  Set.Finite.subset (Set.finite_range (turned (n := n))) (by rintro _ ⟨w, _, rfl⟩; exact each_is_turned w)

section averaging

variable {A : Set (List (RMove n))}

/-- added up over all the holds there are, each weighted by what it has alike with `Z`, a one-piece context gives `Z` back -/
theorem added_up_over_all (hn : 0 < n) (app : ∀ w ∈ A, ∀ w' ∈ A, w ++ w' ∈ A) (op : OnePiece A) (Z : Matrix (Fin n) (Fin n) ℂ) :
    (n : ℂ) • ∑ g ∈ (finitely_many A).toFinset, (gᴴ * Z).trace • g = ((finitely_many A).toFinset.card : ℂ) • Z := by
  classical
  set G := (finitely_many A).toFinset with hG
  have mem : ∀ g, g ∈ G ↔ ∃ w ∈ A, ract w = g := fun g => by simp [hG]
  have uni : ∀ g ∈ G, gᴴ * g = 1 := fun g hg => by obtain ⟨w, _, rfl⟩ := (mem g).1 hg; exact ract_unitary w
  have mul : ∀ h ∈ G, ∀ g ∈ G, h * g ∈ G := fun h hh g hg => by
    obtain ⟨w, hw, rfl⟩ := (mem h).1 hh; obtain ⟨w', hw', rfl⟩ := (mem g).1 hg
    exact (mem _).2 ⟨_, app _ hw _ hw', ract_app _ _⟩
  -- the sum of g B g* goes with every hold, so it is a number
  have avg : ∀ b d : Fin n, ∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ = ((G.card : ℂ) * (if b = d then 1 else 0) / n) • 1 := fun b d => by
    set C := ∑ g ∈ G, g * Matrix.single b d (1 : ℂ) * gᴴ with hC
    have go : ∀ h ∈ G, h * C * hᴴ = C := fun h hh => by
      have inj : Set.InjOn (fun g => h * g) G := fun x _ y _ e => by
        have := congrArg (fun z => hᴴ * z) e; simpa [← Matrix.mul_assoc, uni h hh] using this
      have im : G.image (fun g => h * g) = G := Finset.eq_of_subset_of_card_le (fun x hx => by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx; exact mul h hh g hg) (by rw [Finset.card_image_of_injOn inj])
      conv_rhs => rw [hC, ← im, Finset.sum_image inj]
      rw [hC, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    obtain ⟨c, hc⟩ := op C fun w hw => by
      have := go _ ((mem _).2 ⟨w, hw, rfl⟩)
      calc ract w * C = ract w * C * ((ract w)ᴴ * ract w) := by rw [ract_unitary, Matrix.mul_one]
        _ = ract w * C * (ract w)ᴴ * ract w := by simp only [Matrix.mul_assoc]
        _ = C * ract w := by rw [this]
    have tr : C.trace = (G.card : ℂ) * (if b = d then 1 else 0) := by
      rw [hC, Matrix.trace_sum, Finset.sum_congr rfl fun g hg => by rw [Matrix.trace_mul_cycle, uni g hg, Matrix.one_mul]]
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases e : b = d
      · subst e; simp
      · simp [e]
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hc]; congr 1
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at tr
    rw [← tr]; field_simp
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext a b
  have entry : ∀ c d : Fin n, ∑ g ∈ G, g a b * star (g c d) = (G.card : ℂ) * (if b = d then 1 else 0) / n * (if a = c then 1 else 0) := fun c d => by
    have := congrFun (congrFun (avg b d) a) c
    rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single d (fun x _ hx => by simp [Matrix.mul_apply, Ne.symm hx]) (by simp)]
    simp [Matrix.mul_apply, Matrix.single_apply]
  rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have ex : ∀ g : Matrix (Fin n) (Fin n) ℂ, ((gᴴ * Z).trace • g) a b = ∑ d, ∑ c, Z c d * (g a b * star (g c d)) := fun g => by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [conjTranspose_apply]; ring
  simp only [ex]
  rw [Finset.sum_comm]
  have inner : ∀ d, ∑ g ∈ G, ∑ c, Z c d * (g a b * star (g c d)) = ∑ c, Z c d * ((G.card : ℂ) * (if b = d then 1 else 0) / n * (if a = c then 1 else 0)) := fun d => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [← Finset.mul_sum, entry]
  simp only [inner]
  rw [Finset.sum_eq_single b (fun d _ hd => by simp [Ne.symm hd]) (by simp), Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp; field_simp

/-- **2. One piece is enough.** Where the common knock is a hold and the context is one piece, some number of times over any run at all is a merge of holds that are there. -/
theorem one_piece_is_enough (hn : 0 < n) (one : [] ∈ A) (app : ∀ w ∈ A, ∀ w' ∈ A, w ++ w' ∈ A) (knock : ∃ w ∈ A, ract w = Complex.I • 1) (op : OnePiece A) :
    ∃ k, Enough A k := by
  classical
  refine ⟨(finitely_many A).toFinset.card, Finset.card_pos.2 ⟨ract [], by simp only [Set.Finite.mem_toFinset]; exact ⟨[], one, rfl⟩⟩, fun Z => ?_⟩
  let M : AddSubmonoid (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {B | ∃ S : List (List (RMove n)), (∀ w ∈ S, w ∈ A) ∧ runNum S = B}
      add_mem' := by
        rintro _ _ ⟨S, h, rfl⟩ ⟨S', h', rfl⟩
        exact ⟨S ++ S', fun w hw => (List.mem_append.1 hw).elim (h w) (h' w), runNum_app S S'⟩
      zero_mem' := ⟨[], fun w hw => by simp at hw, by simp [runNum]⟩ }
  obtain ⟨v, hv, ev⟩ := knock
  have turn : ∀ B ∈ M, Complex.I • B ∈ M := by
    rintro _ ⟨S, h, rfl⟩
    refine ⟨S.map (v ++ ·), fun w hw => ?_, ?_⟩
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw; exact app _ hv _ (h w' hw')
    · induction S with
      | nil => simp [runNum]
      | cons w S ih =>
        have c : ∀ (v : List (RMove n)) V, runNum (v :: V) = ract v + runNum V := fun v V => by simp [runNum]
        rw [List.map_cons, c, c, ih fun w' h' => h w' (List.mem_cons_of_mem _ h'), ract_app, ev, Matrix.smul_mul, Matrix.one_mul, smul_add]
  have neg : ∀ B ∈ M, -B ∈ M := fun B hB => by
    have := turn _ (turn _ hB); rwa [smul_smul, Complex.I_mul_I, neg_one_smul] at this
  have whole : ∀ (z : ℤ) (B), B ∈ M → (z : ℂ) • B ∈ M := fun z B hB => by
    obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
    · have := M.nsmul_mem hB m; rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
    · have := neg _ (M.nsmul_mem hB m); rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at this; simpa using this
  have gauss : ∀ (z : GaussianInt) (B), B ∈ M → GaussianInt.toComplex z • B ∈ M := fun z B hB => by
    rw [GaussianInt.toComplex_def, add_smul, mul_comm, mul_smul]
    exact M.add_mem (whole _ _ hB) (turn _ (whole _ _ hB))
  rw [← added_up_over_all hn app op (Z.map GaussianInt.toComplex)]
  have := M.nsmul_mem (M.sum_mem (t := (finitely_many A).toFinset) (f := fun g => (gᴴ * Z.map GaussianInt.toComplex).trace • g) fun g hg => ?_) n
  · rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
  · obtain ⟨w, hw, rfl⟩ := (Set.Finite.mem_toFinset _).1 hg
    have tr : ((ract w)ᴴ * Z.map GaussianInt.toComplex).trace = GaussianInt.toComplex (((APFSib.K2OnTallies.ractZ (rwalkBack w)) * Z).trace) := by
      rw [← ract_back, ← APFSib.K2OnTallies.ractZ_map]
      simp [Matrix.trace, Matrix.mul_apply, map_sum]
    rw [tr]
    exact gauss _ _ ⟨[w], fun v hv => by simp at hv; exact hv ▸ hw, by simp [runNum]⟩

/-- **3. And it is needed.** If some number of times over every run is such a merge, the context is one piece. -/
theorem enough_makes_one_piece {k : ℕ} (h : Enough A k) : OnePiece A := fun M hM => by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 h.1)
  have fam : ∀ S : List (List (RMove n)), (∀ w ∈ S, w ∈ A) → runNum S * M = M * runNum S := fun S hS => by
    induction S with
    | nil => simp [runNum]
    | cons w S ih =>
      have c : runNum (w :: S) = ract w + runNum S := by simp [runNum]
      rw [c, Matrix.add_mul, Matrix.mul_add, hM w (hS w (by simp)), ih fun w' h' => hS w' (List.mem_cons_of_mem _ h')]
  have sing : ∀ a b : Fin n, a ≠ b → Commute (Matrix.single a b (1 : ℂ)) M := fun a b _ => by
    obtain ⟨S, hS, e⟩ := h.2 (Matrix.single a b 1)
    have m : (Matrix.single a b (1 : GaussianInt)).map GaussianInt.toComplex = Matrix.single a b (1 : ℂ) := by
      ext x y; simp [Matrix.single_apply]
    have := fam S hS
    rw [e, m, Matrix.smul_mul, Matrix.mul_smul] at this
    exact smul_right_injective _ k0 this
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single fun a b ab => sing a b ab
  exact ⟨c, by rw [← hc]; ext x y; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]⟩

end averaging

variable {A : Set (List (RMove n))} {k : ℕ}

theorem times_a_run (en : Enough A k) (w : List (RMove n)) : ∃ S, There A S ∧ runNum S = (k : ℂ) • ract w := by
  obtain ⟨S, h, e⟩ := en.2 (APFSib.K2OnTallies.ractZ w)
  exact ⟨S, h, by rw [e, APFSib.K2OnTallies.ractZ_map]⟩

/-- the holds that are there span every matrix -/
theorem holds_span (en : Enough A k) : Submodule.span ℝ (ract '' A) = ⊤ := by
  have all := (APFSib.FewerMoves.all_the_matrices_exactly_when_none_is_stuck (n := n) (G := ⊤)).2 fun i j => ⟨Equiv.swap i j, trivial, Equiv.swap_apply_left i j⟩
  rw [eq_top_iff, ← all]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, _, rfl⟩
  obtain ⟨S, hS, e⟩ := times_a_run en w
  have mem : ∀ S : List (List (RMove n)), There A S → runNum S ∈ Submodule.span ℝ (ract '' A) := fun S hS => by
    induction S with
    | nil => simp [runNum]
    | cons v S ih =>
      rw [show runNum (v :: S) = ract v + runNum S by simp [runNum]]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨v, hS v (by simp), rfl⟩) (ih fun x hx => hS x (List.mem_cons_of_mem _ hx))
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)
  have : ract w = (k : ℝ)⁻¹ • runNum S := by
    rw [e]; ext a b; simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; push_cast
    have : (k : ℂ) ≠ 0 := by exact_mod_cast k0
    field_simp
  rw [this]; exact Submodule.smul_mem _ _ (mem S hS)

/-- and so many times any merged family is a merge of holds that are there -/
theorem times_a_family (en : Enough A k) (S : List (List (RMove n))) : ∃ S', There A S' ∧ runNum S' = (k : ℂ) • runNum S := by
  choose f hf hn using times_a_run en
  refine ⟨S.flatMap f, fun w hw => ?_, ?_⟩
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hw; exact hf a w h
  · rw [runNum_flat]; simp only [hn]
    induction S with
    | nil => simp [runNum]
    | cons a S ih => rw [List.map_cons, List.sum_cons, ih, ← smul_add]; simp [runNum]

/-- **The twin.** Every event has an allowed event with the same map and the same effect, against twice as many runs that do nothing. -/
theorem every_event_has_an_allowed_twin (en : Enough A k) (E : Event n) :
    ∃ E' : Event n, ThereEv A E' ∧ ∀ N L : ℕ, actOf N (k * L) E' = actOf N L E ∧ backOf N (k * L) E' = backOf N L E := by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)
  choose f hf hn using times_a_family en
  refine ⟨E.map f, fun S hS => ?_, fun N L => ⟨?_, ?_⟩⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hS; exact hf a
  · have c : ∀ S, conjBy (runNum (f S)) = ((k : ℂ) * k) • conjBy (runNum S) := fun S => by
      rw [hn]; ext Z : 1
      simp [conjBy, Matrix.conjTranspose_smul, smul_smul]
    rw [actOf, actOf, List.map_map]
    have : (E.map ((fun S => conjBy (runNum S)) ∘ f)).sum = ((k : ℂ) * k) • (E.map fun S => conjBy (runNum S)).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S _ => c S
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp
  · have c : ∀ S, (runNum (f S))ᴴ * runNum (f S) = ((k : ℂ) * k) • ((runNum S)ᴴ * runNum S) := fun S => by
      rw [hn]; simp [Matrix.conjTranspose_smul, smul_smul]
    rw [backOf, backOf, List.map_map]
    have : (E.map ((fun S => (runNum S)ᴴ * runNum S) ∘ f)).sum = ((k : ℂ) * k) • (E.map fun S => (runNum S)ᴴ * runNum S).sum := by
      rw [List.smul_sum, List.map_map]; congr 1; exact List.map_congr_left fun S _ => c S
    rw [this, smul_smul]; congr 1; push_cast
    by_cases hL : (L : ℂ) = 0
    · simp [hL]
    by_cases hN : (N : ℂ) = 0
    · simp [hN]
    field_simp

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include heps hT in
theorem the_twin_returns_the_same (hk : 1 ≤ k) {E E' : Event n} (h : ∀ N L : ℕ, actOf N (k * L) E' = actOf N L E ∧ backOf N (k * L) E' = backOf N L E)
    (N L : ℕ) (hN : 1 ≤ N) (hL : 1 ≤ L) (F : Kept n) : share eps T N (k * L) E' F.1 = share eps T N L E F.1 := by
  rw [(the_share_is_a_trace eps heps T hT N (k * L) hN (Nat.mul_pos hk hL) E' F).1, (the_share_is_a_trace eps heps T hT N L hN hL E F).1, (h N L).2]

include heps hT in
/-- **Every question has an allowed twin:** the same share of whole bills on every state. -/
theorem every_question_has_an_allowed_twin (en : Enough A k) (q : Question eps T) :
    ∃ q' : Question eps T, ThereEv A q'.E ∧ q'.N = q.N ∧ q'.L = k * q.L ∧ (∀ F : Kept n, share eps T q'.N q'.L q'.E F.1 = share eps T q.N q.L q.E F.1) ∧
      backOf q'.N q'.L q'.E = backOf q.N q.L q.E ∧ actOf q'.N q'.L q'.E = actOf q.N q.L q.E := by
  obtain ⟨E', ok, h⟩ := every_event_has_an_allowed_twin en q.E
  have s := the_twin_returns_the_same eps heps T hT en.1 h q.N q.L q.hN q.hL
  exact ⟨⟨q.N, k * q.L, E', q.hN, Nat.mul_pos en.1 q.hL, fun F => (s F).trans_le (q.most F)⟩, ok, rfl, rfl, s, (h _ _).2, (h _ _).1⟩

include heps hT in
/-- So has every measurement, answer by answer. -/
theorem every_measurement_has_an_allowed_twin (en : Enough A k) (M : Asked eps T) :
    ∃ (M' : Asked eps T) (c : M'.k = M.k), (∀ o, ThereEv A (M'.E o)) ∧ M'.N = M.N ∧ M'.L = k * M.L ∧
      ∀ o, backOf M'.N M'.L (M'.E o) = backOf M.N M.L (M.E (Fin.cast c o)) := by
  choose f ok h using fun o => every_event_has_an_allowed_twin en (M.E o)
  exact ⟨⟨M.k, M.N, k * M.L, f, M.hN, Nat.mul_pos en.1 M.hL, fun F =>
    (Finset.sum_congr rfl fun o _ => the_twin_returns_the_same eps heps T hT en.1 (h o) M.N M.L M.hN M.hL F).trans (M.all F)⟩, rfl, ok, rfl, rfl, fun o => (h o _ _).2⟩

include heps hT in
/-- And every change: the same change of every state. -/
theorem every_change_has_an_allowed_twin (en : Enough A k) (p : Change eps T) :
    ∃ p' : Change eps T, ThereEv A p'.E ∧ (∀ F : Kept n, rho (endsKept p'.E F.1) = rho (endsKept p.E F.1)) ∧ actOf p'.N p'.L p'.E = actOf p.N p.L p.E := by
  obtain ⟨E', ok, h⟩ := every_event_has_an_allowed_twin en p.E
  have s := the_twin_returns_the_same eps heps T hT en.1 h p.N p.L p.hN p.hL
  have hL' : 1 ≤ k * p.L := Nat.mul_pos en.1 p.hL
  let p' : Change eps T := ⟨p.N, k * p.L, E', p.hN, hL', fun F => (s F).trans (p.all F)⟩
  refine ⟨p', ok, fun F => ?_, (h _ _).1⟩
  have a := (a_change_carries_states_on p'.N p'.L p'.hN p'.hL p'.E ((the_bills_say eps heps T hT p'.N p'.L p'.hN p'.hL p'.E).2.1 p'.all) F).2
  have b := (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((the_bills_say eps heps T hT p.N p.L p.hN p.hL p.E).2.1 p.all) F).2
  rw [a, b]; exact congrFun (congrArg _ (h _ _).1) _

/-- the complex sound form, for any `G` at all -/
theorem complex_sound_with_fewer_moves : APFTarget.ComplexSoundTarget (fragmentA A eps heps T hT) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨soundA A eps heps T hT, AlgHom.id ℝ _, fun _ _ h => h, fun _ => ⟨_, rfl⟩, fun a => ⟨Complex.I • a, rfl⟩⟩⟩

/-- **The far end as ruled,** with allowed runs only, once no ring is stuck. -/
theorem the_far_end_with_fewer_moves (en : Enough A k) : APFTarget.StrongTargetAsRuled (fragmentA A eps heps T hT) (changesA A eps heps T hT) := by
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : (fragmentA A eps heps T hT).Ms) (σ : Fin M.1.k ≃ Fin k), ∀ o, APFTarget.Near ε (backOf M.1.N M.1.L (M.1.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := every_measurement_is_approached eps heps T hT k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    obtain ⟨M', c, ok, _, _, b⟩ := every_measurement_has_an_allowed_twin eps heps T hT en ⟨k, N, L, E, hN, hL, all⟩
    exact ⟨⟨M', ok⟩, finCongr c, fun o => APFSib.FewerMoves.near_eq (b o) (near_of (h (Fin.cast c o)))⟩
  refine ⟨soundA A eps heps T hT, fun p => every_change_is_a_channel eps heps T hT p.1, ⟨?_, ?_, meas⟩, ?_⟩
  · intro B hB ε hε
    change Matrix (Fin n) (Fin n) ℂ at B
    obtain ⟨M, σ, h⟩ := meas 2 ![B, 1 - B] (fun i => by
      fin_cases i
      · exact hB
      · refine ⟨hB.2, ?_⟩
        have : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - B) = B := by abel
        exact this.symm ▸ hB.1) (by simp) ε hε
    refine ⟨(fragmentA A eps heps T hT).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rw [σ.apply_symm_apply] at this
    exact this
  · intro ρ hρ ε hε
    obtain ⟨F, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    exact ⟨F, near_of h⟩
  · intro Q hQ ε hε
    change Matrix (Fin n) (Fin n) ℂ at Q
    obtain ⟨p, hp⟩ := every_channel_is_approached (r := 1) eps heps T hT (fun _ => Q)
      (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    obtain ⟨p', ok, st, _⟩ := every_change_has_an_allowed_twin eps heps T hT en p
    refine ⟨⟨p', ok⟩, fun F => APFSib.FewerMoves.near_eq (st F) (near_of fun a b => ?_)⟩
    have := hp F a b
    rw [Fin.sum_univ_one] at this
    exact this

include heps hT in
/-- and every channel is approached by allowed changes -/
theorem every_channel_is_approached_with_fewer_moves (en : Enough A k) {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ p : Change eps T, ThereEv A p.E ∧ ∀ F : Kept n, ∀ a b, ‖rho (endsKept p.E F.1) a b - (∑ i, K i * rho F.1 * (K i)ᴴ) a b‖ < ε := by
  obtain ⟨p, hp⟩ := every_channel_is_approached eps heps T hT K hK ε hε
  obtain ⟨p', ok, st, _⟩ := every_change_has_an_allowed_twin eps heps T hT en p
  exact ⟨p', ok, fun F a b => by rw [st F]; exact hp F a b⟩

/-- every self-adjoint matrix is made of the effects of single allowed runs: K2's clause -/
theorem effects_of_allowed_runs_span (one : [] ∈ A) (en : Enough A k) (B : Matrix (Fin n) (Fin n) ℂ) (hB : Bᴴ = B) :
    B ∈ Submodule.span ℝ ((fun w : List (RMove n) => effectAt 1 [w]) '' A) := by
  set Uo := Submodule.span ℝ ((fun w : List (RMove n) => effectAt 1 [w]) '' A)
  have eff : ∀ w : List (RMove n), effectAt 1 [w] = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (1 / 4 : ℝ) • (ract w + (ract w)ᴴ) := fun w => by
    simp [effectAt, runNum]
  have o1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Uo := by
    have : effectAt 1 [([] : List (RMove n))] = 1 := by
      rw [eff]; simp only [ract, conjTranspose_one, ← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℂ), smul_smul, ← add_smul]; norm_num
    exact this ▸ Submodule.subset_span ⟨[], one, rfl⟩
  have re : ∀ M ∈ Submodule.span ℝ (ract '' A), M + Mᴴ ∈ Uo := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have a : effectAt 1 [w] ∈ Uo := Submodule.subset_span ⟨w, hw, rfl⟩
      have := Submodule.smul_mem Uo (4 : ℝ) (Submodule.sub_mem Uo a (Submodule.smul_mem Uo (1 / 2 : ℝ) o1))
      rw [eff, add_sub_cancel_left, smul_smul] at this
      norm_num at this; exact this
    | zero => simp
    | add x y _ _ hx hy =>
      have : x + y + (x + y)ᴴ = (x + xᴴ) + (y + yᴴ) := by rw [conjTranspose_add]; abel
      rw [this]; exact Uo.add_mem hx hy
    | smul c x _ hx =>
      have : c • x + (c • x)ᴴ = c • (x + xᴴ) := by rw [conjTranspose_smul, smul_add]; simp
      rw [this]; exact Uo.smul_mem c hx
  have top := holds_span en
  have := Uo.smul_mem (1 / 2 : ℝ) (re B (top ▸ Submodule.mem_top))
  rw [hB, ← two_smul ℝ B, smul_smul] at this
  norm_num at this; exact this

/-- **Every loop has an allowed loop that turns alike,** so the turns that loops make are the same turns. -/
theorem every_loop_has_an_allowed_twin (en : Enough A k) (L : ℕ) (S : List (List (RMove n))) (h : LoopNum L S) :
    ∃ S', There A S' ∧ LoopNum (k * L) S' ∧ turnOf (k * L) S' = turnOf L S := by
  have k0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)
  obtain ⟨S', ok, e⟩ := times_a_family en S
  refine ⟨S', ok, ⟨Nat.mul_pos en.1 h.1, ?_⟩, ?_⟩
  · rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h.2, smul_smul]
    ext a b; simp; field_simp
  · rw [turnOf, turnOf, e]
    ext a b; simp; field_simp

/-- two readings of what a run does, each adding up over merged runs, are one reading once they agree on the allowed runs -/
theorem readings_that_agree_on_allowed_runs_agree (en : Enough A k) {W : Type*} [AddCommGroup W] [Module ℝ W] (f g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] W)
    (h : ∀ w : List (RMove n), w ∈ A → f (ract w) = g (ract w)) : f = g :=
  LinearMap.ext_on (holds_span en) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

include heps hT in
/-- strong equivalence asked in allowed contexts only is strong equivalence -/
theorem strong_equivalence_needs_no_more (one : [] ∈ A) (S S' : List (List (RMove n))) :
    (∀ V Un, There A V → There A Un → ∀ E P : List (Outs n), runScore eps T E (through V S Un) P = runScore eps T E (through V S' Un) P) ↔ StrongEq eps T S S' := by
  refine ⟨fun h => ((strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').1).2 fun e p => ?_, fun h V Un _ _ => h V Un⟩
  have ok : There A ([[]] : List (List (RMove n))) := fun w hw => by simp at hw; exact hw ▸ one
  have := h [[]] [[]] ok ok [e] [p]
  simpa [through] using this

include heps hT in
/-- **K2's merged classes, with allowed runs only.** A formal sum of allowed runs is nought as a matrix exactly when it is made of differences of strongly
equivalent families of allowed runs. -/
theorem the_null_sums_of_allowed_runs (en : Enough A k) (X : Formal n) (hX : X ∈ Submodule.span ℝ (run '' A)) :
    mat n X = 0 ↔ X ∈ Submodule.span ℝ {Y | ∃ S S' : List (List (RMove n)), There A S ∧ There A S' ∧ StrongEq eps T S S' ∧ Y = fam S - fam S'} := by
  set N := Submodule.span ℝ {Y | ∃ S S' : List (List (RMove n)), There A S ∧ There A S' ∧ StrongEq eps T S S' ∧ Y = fam S - fam S'} with hN
  have eqv : ∀ S S' : List (List (RMove n)), StrongEq eps T S S' ↔ runNum S = runNum S' := fun S S' => (strongly_equivalent_exactly_when_scored_alike eps heps T hT S S').2
  constructor
  · intro h0
    choose f hf hn using times_a_run en
    have num : ∀ S : List (List (RMove n)), runNum (S.flatMap f) = (k : ℂ) • runNum S := fun S => by
      rw [runNum_flat]; simp only [hn]
      induction S with
      | nil => simp [runNum]
      | cons a S ih => rw [List.map_cons, List.sum_cons, ih, ← smul_add]; simp [runNum]
    have okf : ∀ S : List (List (RMove n)), There A (S.flatMap f) := fun S w hw => by
      obtain ⟨a, _, h⟩ := List.mem_flatMap.1 hw; exact hf a w h
    -- every formal sum, carried to allowed runs
    let R : Formal n →ₗ[ℝ] Formal n := (Finsupp.linearCombination ℝ fun w : FreeMonoid (RMove n) => (k : ℝ)⁻¹ • fam (f w.toList)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
    have Rrun : ∀ w, R (run w) = (k : ℝ)⁻¹ • fam (f w) := fun w => by simp [R, run]
    have famapp : ∀ S S' : List (List (RMove n)), fam (S ++ S') = fam S + fam S' := fun S S' => by simp [fam]
    have Rfam : ∀ S, R (fam S) = (k : ℝ)⁻¹ • fam (S.flatMap f) := fun S => by
      induction S with
      | nil => simp [fam]
      | cons w S ih => rw [show fam (w :: S) = run w + fam S from rfl, map_add, Rrun, ih, List.flatMap_cons, famapp, smul_add]
    have kr : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 from Nat.one_le_iff_ne_zero.1 en.1)
    have frep : ∀ w : List (RMove n), fam (List.replicate k w) = (k : ℝ) • run w := fun w => by
      simp [fam, Nat.cast_smul_eq_nsmul]
    have nrep : ∀ w : List (RMove n), runNum (List.replicate k w) = (k : ℂ) • ract w := fun w => by
      simp [runNum, Nat.cast_smul_eq_nsmul]
    have c1 : X - R X ∈ N := by
      have le : Submodule.span ℝ (run '' A) ≤ N.comap (LinearMap.id - R) := Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        show run w - R (run w) ∈ N
        have : run w - R (run w) = (k : ℝ)⁻¹ • (fam (List.replicate k w) - fam (f w)) := by
          rw [Rrun, frep, smul_sub, smul_smul, inv_mul_cancel₀ kr, one_smul]
        rw [this]
        refine N.smul_mem _ (Submodule.subset_span ⟨List.replicate k w, f w, fun v hv => List.eq_of_mem_replicate hv ▸ hw, hf w, (eqv _ _).2 ?_, rfl⟩)
        rw [hn, nrep])
      exact le hX
    have c2 : R X ∈ N := by
      have := ((the_closed_readout_quotient eps heps T hT).2.1 X).1 h0
      have le : nullCont eps T ≤ N.comap R := Submodule.span_le.2 (by
        rintro _ ⟨S, S', e, rfl⟩
        show R (fam S - fam S') ∈ N
        rw [map_sub, Rfam, Rfam, ← smul_sub]
        exact N.smul_mem _ (Submodule.subset_span ⟨_, _, okf S, okf S', (eqv _ _).2 (by rw [num, num, (eqv _ _).1 e]), rfl⟩))
      exact le this
    have := N.add_mem c1 c2
    rwa [sub_add_cancel] at this
  · intro h
    have le : N ≤ LinearMap.ker (mat n).toLinearMap := Submodule.span_le.2 (by
      rintro _ ⟨S, S', _, _, e, rfl⟩
      show mat n (fam S - fam S') = 0
      rw [map_sub, mat_fam, mat_fam, (eqv S S').1 e, sub_self])
    exact le h

include heps hT in
/-- **What two families are paid tells them apart by allowed questions alone.** If each single allowed run, asked against one run that does nothing, is paid alike
on both, then so is every question there is, after any runs at all. -/
theorem allowed_questions_tell_all (nil : [] ∈ A) (en : Enough A k) (P P' : List (Outs n))
    (h : ∀ w : List (RMove n), w ∈ A → paidAt eps T 1 P [w] = paidAt eps T 1 P' [w]) (B : List (List (RMove n))) (L : ℕ) (S : List (List (RMove n))) :
    paidAt eps T L (endsAfter B P) S = paidAt eps T L (endsAfter B P') S := by
  have one : ∀ w : List (RMove n), runNum [w] = ract w := fun w => by simp [runNum]
  have e1 : ∀ w : List (RMove n), w ∈ A → twoEnded (famNum P) (famNum P) 1 + twoEnded (famNum P) (famNum P) (ract w) =
      twoEnded (famNum P') (famNum P') 1 + twoEnded (famNum P') (famNum P') (ract w) := fun w hw => by
    have := h w hw
    rw [paidAt_eq eps T hT, paidAt_eq eps T hT, one] at this
    simpa using mul_left_cancel₀ heps.ne' this
  have e0 := e1 [] nil
  simp only [ract] at e0
  have e2 : ∀ M, twoEnded (famNum P) (famNum P) M = twoEnded (famNum P') (famNum P') M := fun M => by
    have le : Submodule.span ℝ (ract '' A) ≤ LinearMap.ker (twoEnded (famNum P) (famNum P) - twoEnded (famNum P') (famNum P')) :=
      Submodule.span_le.2 (by
        rintro _ ⟨w, hw, rfl⟩
        show twoEnded (famNum P) (famNum P) (ract w) - twoEnded (famNum P') (famNum P') (ract w) = 0
        have := e1 w hw; linarith)
    have := le (holds_span en ▸ Submodule.mem_top : M ∈ _)
    exact sub_eq_zero.1 this
  have ctx : ∀ (Q : List (Outs n)) (X : Matrix (Fin n) (Fin n) ℂ), twoEnded (famNum (endsAfter B Q)) (famNum (endsAfter B Q)) X =
      twoEnded (famNum Q) (famNum Q) ((runNum B)ᴴ * X * runNum B) := fun Q X => by
    rw [endsAfter_num, twoEnded_context, conjTranspose_conjTranspose]
  rw [paidAt_eq eps T hT, paidAt_eq eps T hT, ctx, ctx, ctx, ctx, e2, e2]

/-- **K4's generating clause:** with enough holds of each member, some number of times over any whole-number matrix on the two together is a merge of runs, each a hold of the one
and a hold of the other -/
theorem the_two_members_holds_generate {m : ℕ} {A : Set (List (RMove m))} {B : Set (List (RMove n))} {k l : ℕ} (en : Enough A k) (el : Enough B l)
    (Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt) :
    ∃ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w ∈ A, ∃ w' ∈ B, s = firstRun n w ++ secondRun m w') ∧ runNum S = ((k : ℂ) * l) • Z.map GaussianInt.toComplex := by
  let M : AddSubmonoid (Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :=
    { carrier := {X | ∃ S : List (List (RMove (m * n))), (∀ s ∈ S, ∃ w ∈ A, ∃ w' ∈ B, s = firstRun n w ++ secondRun m w') ∧ runNum S = X}
      add_mem' := by
        rintro _ _ ⟨S, h, rfl⟩ ⟨S', h', rfl⟩
        exact ⟨S ++ S', fun w hw => (List.mem_append.1 hw).elim (h w) (h' w), runNum_app S S'⟩
      zero_mem' := ⟨[], fun w hw => by simp at hw, by simp [runNum]⟩ }
  have prod : ∀ (S : List (List (RMove m))) (S' : List (List (RMove n))), runNum (S.flatMap fun w => S'.map fun w' => firstRun n w ++ secondRun m w') =
      inFirst n (runNum S) * inSecond m (runNum S') := fun S S' => by
    have c : ∀ {N : ℕ} (v : List (RMove N)) V, runNum (v :: V) = ract v + runNum V := fun v V => by simp [runNum]
    have one : ∀ (w : List (RMove m)) (S' : List (List (RMove n))), runNum (S'.map fun w' => firstRun n w ++ secondRun m w') = inFirst n (ract w) * inSecond m (runNum S') := fun w S' => by
      induction S' with
      | nil => simp [runNum]
      | cons w' S' ih =>
        rw [List.map_cons, c, c, ih, map_add, Matrix.mul_add, ract_app, (a_members_run_in_the_context w w').1, (a_members_run_in_the_context w w').2]
    rw [runNum_flat]
    simp only [one]
    induction S with
    | nil => simp [runNum]
    | cons w S ih => rw [List.map_cons, List.sum_cons, ih, ← Matrix.add_mul, ← map_add, c]
  refine whole_number_matrices M _ (fun a b t => ?_) Z
  obtain ⟨S, hS, e⟩ := en.2 (Matrix.single (ringAt.symm a).1 (ringAt.symm b).1 (⟨0, 1⟩ ^ t))
  obtain ⟨S', hS', e'⟩ := el.2 (Matrix.single (ringAt.symm a).2 (ringAt.symm b).2 1)
  refine ⟨S.flatMap fun w => S'.map fun w' => firstRun n w ++ secondRun m w', fun s hs => ?_, ?_⟩
  · obtain ⟨w, hw, hs⟩ := List.mem_flatMap.1 hs
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hs
    exact ⟨w, hS w hw, w', hS' w' hw', rfl⟩
  · have it : GaussianInt.toComplex (⟨0, 1⟩ ^ t) = Complex.I ^ t := by rw [map_pow]; congr 1; simp [GaussianInt.toComplex_def]
    rw [prod, e, e', both_together]
    ext x y
    obtain ⟨x, rfl⟩ := ringAt.surjective x
    obtain ⟨y, rfl⟩ := ringAt.surjective y
    obtain ⟨a, rfl⟩ := ringAt.surjective a
    obtain ⟨b, rfl⟩ := ringAt.surjective b
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, Equiv.symm_apply_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
    split_ifs <;> (simp_all; try ring)

theorem a_question_of_both_is_there {m : ℕ} {A : Set (List (RMove m))} {B : Set (List (RMove n))} {C : Set (List (RMove (m * n)))} (b : Beside A B C) {E : Event m} {E' : Event n}
    (h : ThereEv A E) (h' : ThereEv B E') : ThereEv C (eventOfBoth E E') := by
  intro D hD w hw
  obtain ⟨S, hS, hD⟩ := List.mem_flatMap.1 hD
  obtain ⟨S', hS', rfl⟩ := List.mem_map.1 hD
  obtain ⟨x, hx, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
  obtain ⟨x, kx, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, ky, rfl⟩ := List.mem_map.1 hy
  rw [List.mem_singleton] at hc; subst hc
  rw [List.append_nil]
  exact b.app _ (b.first _ (h S hS x kx)) _ (b.second _ (h' S' hS' y ky))

/-- if the holds that are there span every matrix, the context is one piece -/
theorem spanning_makes_one_piece (h : Submodule.span ℝ (ract '' A) = ⊤) : OnePiece A := fun M hM => by
  have all : ∀ X : Matrix (Fin n) (Fin n) ℂ, X * M = M * X := fun X => by
    have : X ∈ Submodule.span ℝ (ract '' A) := h ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨w, hw, rfl⟩ := hx; exact hM w hw
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single fun a b _ => (all (Matrix.single a b 1) : Commute _ _)
  exact ⟨c, by rw [← hc]; ext x y; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]⟩

theorem holds_prepare_every_class (en : Enough A k) (r : Fin n) : Submodule.span ℝ (APFSib.K1OnTallies.classT r '' A) = ⊤ := by
  let at_ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ) := { toFun := fun M i => M i r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have cls : ∀ w : List (RMove n), APFSib.K1OnTallies.classT r w = at_ (ract w) := fun w => by
    funext i
    show GaussianInt.toComplex ((APFSib.K2OnTallies.ractZ w *ᵥ Pi.single r 1) i) = ract w i r
    rw [← APFSib.K2OnTallies.ractZ_map]; simp
  have im : APFSib.K1OnTallies.classT r '' A = at_ '' (ract '' A) := by rw [Set.image_image]; exact Set.image_congr fun w _ => cls w
  rw [im, Submodule.span_image, holds_span en, Submodule.map_top, LinearMap.range_eq_top]
  exact fun x => ⟨Matrix.of fun i _ => x i, rfl⟩

/-- **4. The strong form.** Take any context at all, whatever it is made of and whatever its steps are, whose common knock is one of its holds. The ends hold on it, with its own
holds and no others, exactly when it is one piece and any reading can be reached. -/
theorem the_ends_hold_exactly_when_it_is_one_piece (F : Context n) (hn : 0 < n) (knock : ∃ w ∈ holdsIn F, ract w = Complex.I • 1)
    (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o) :
    TheEnds (holdsIn F) eps heps T hT ↔ OnePiece (holdsIn F) ∧ Reached (holdsIn F) := by
  refine ⟨fun h => ⟨spanning_makes_one_piece h.every_matrix, h.every_reading⟩, fun ⟨op, re⟩ => ?_⟩
  have nil := doing_nothing_is_a_hold F
  obtain ⟨k, en⟩ := one_piece_is_enough hn nil (fun w h w' h' => one_after_another F h h') knock op
  exact
    { every_matrix := holds_span en
      every_reading := re
      every_class := holds_prepare_every_class en
      every_number := ⟨k, en⟩
      nothing_more := fun X hX => the_null_sums_of_allowed_runs eps heps T hT en X hX
      every_effect := effects_of_allowed_runs_span nil en
      the_same := strong_equivalence_needs_no_more eps heps T hT nil
      told_apart := fun P P' h => allowed_questions_tell_all eps heps T hT nil en P P' h
      every_turn := fun L S h => by obtain ⟨S', a, b, c⟩ := every_loop_has_an_allowed_twin en L S h; exact ⟨_, S', a, b, c⟩
      every_question := fun q => by obtain ⟨q', a, _, _, b, _, c⟩ := every_question_has_an_allowed_twin eps heps T hT en q; exact ⟨q', a, b, c⟩
      every_change := fun p => by obtain ⟨p', a, b, _⟩ := every_change_has_an_allowed_twin eps heps T hT en p; exact ⟨p', a, b⟩
      sound_form := complex_sound_with_fewer_moves eps heps T hT
      far_end := the_far_end_with_fewer_moves eps heps T hT en
      every_channel := fun K hK ε hε => every_channel_is_approached_with_fewer_moves eps heps T hT en K hK ε hε }

end APFSib.EveryContext
