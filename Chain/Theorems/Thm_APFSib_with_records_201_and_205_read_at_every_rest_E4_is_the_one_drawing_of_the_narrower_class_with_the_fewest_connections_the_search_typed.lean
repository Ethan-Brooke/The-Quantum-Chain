/-
APF Foundation Ledger — theorem node (Sib, 2026-12-15; not gated, not reviewed)
name: APFSib_with_records_201_and_205_read_at_every_rest_E4_is_the_one_drawing_of_the_narrower_class_with_the_fewest_connections_the_search_typed
title: With records 201 and 205 read at every rest, E4 is the one drawing of the narrower class with the fewest
 connections: the search typed
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 05:02 Pacific: "Yes", to "Do records 201 and 205 apply at every rest the ring
 keeps, or only at the four held states the knock goes round?" Read as: at every rest. Relayed to the builder; to
 be confirmed to him before numbering. With record 215 (fewest connections). Seeker 195, section 4, for the
 narrower class. Used: this packet's definitions and its first theorem file; the eight-marks rows 1527 to 1536
 (Net, step, run, Halves, HalfTurn, code, fullOf, maskOf, mapMask, cross_eq_mask, mapMask_maskOf, maskOf_injective,
 testBit_maskOf, srcIdx_le, srcIdx_injective, getD_ofFn, testBit_code, e4Masks_eq). Basis line: built against
 master 0945ba8, BASIS 58; bears on records 201, 205 and 215 (the receiver's wiring, S5); no counted end imports
 it.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. The narrower class is Seeker 195's: eight labelled marks, each a cross over any set of the
 input and the marks; E4's four held states held, each at its input, and each knock arriving at the next (A, with
 e4HeldStates); a renaming that keeps the wiring and takes each held state to the one two knocks on (S). E4's
 intermediate vectors are not asked.
 1. (opts_eq, survivors_eq) The kernel runs the search: each mark's options, and the survivors, which are the rival
    and E4.
 2. (iterate_card_of_reach) A step that reaches a resting point reaches it in no more steps than there are points.
 3. (maskOf_lt, card_eq_popc) A mark's set of things as a number is below 512, and its count is the number's bits.
 4. (halfTurn_is_S) In the class the renaming is S: the four held states read every mark differently.
 5. (fixedOk_of_held, code_step, code_run, arrB_sound, arrivesAll_of_halves) What A says of a drawing, the search
    says of its masks.
 6. (the_narrower_class_at_sixteen) **Every drawing of the class with at most sixteen connections is E4 or the
    rival.**
 7. (E4_alone_under_record_205_at_every_rest, E4_alone_under_record_201_at_every_rest) With record 205 read at every
    rest (for some two reading marks), or record 201 read at every rest (for some renaming), it is E4.
 8. (e4_meets_the_narrower_class) E4 is in the class, meets both readings at every rest, and has sixteen
    connections.
 9. (of_the_drawings_meeting_the_other_conditions_E4_has_the_fewest_connections) So, of the drawings of the class
    meeting record 205 at every rest, E4 has sixteen connections and every other has more: record 215 picks E4.
    The same holds with record 201 at every rest.
note: A selection, not a derivation: the class fixes eight labelled marks and E4's four held states. Other held
 encodings, larger networks and other grammars are outside it. C (one mark at a time) is not used. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheNarrowerSearchOnMasksTheFourHeldVectorsEachMarksOptionsTheHalfTurnArrivalAndTheSurvivors
import Theorems.Thm_APFSib_the_fifth_rest_the_rival_ties_E4_at_sixteen_connections_its_fifth_rest_is_reached_only_through_sign_turns_and_there_records_201_and_205_fail_E4_meets_both_at_every_rest
import Theorems.Thm_APFSib_if_the_E4_search_passes_every_eight_mark_network_of_crosses_over_at_most_two_things_that_meets_all_is_E4_renamed
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace APFSib.FifthRest

open APFSib.EightMarks

/-- 1. The kernel's run of the search: each mark's options. -/
theorem opts_eq : optsAt 0 = opts0 ∧ optsAt 1 = opts1 ∧ optsAt 2 = opts2 ∧ optsAt 6 = opts6 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 1. The kernel's run of the search: the survivors are the rival and E4. -/
theorem survivors_eq : survivors = [rivalMasks, e4Masks] := by
  decide +kernel

/-- 2. A step that reaches a resting point reaches it in no more steps than there are points. -/
theorem iterate_card_of_reach {α : Type*} [Fintype α] (f : α → α) (x y : α) (hy : f y = y)
    (h : ∃ T, f^[T] x = y) : f^[Fintype.card α] x = y := by
  classical
  have hT : f^[Nat.find h] x = y := Nat.find_spec h
  have hmin : ∀ k, k < Nat.find h → f^[k] x ≠ y := fun k hk => Nat.find_min h hk
  have key : ∀ i j : ℕ, i < j → j ≤ Nat.find h → f^[i] x = f^[j] x → False := by
    intro i j hij hj he
    have e1 : f^[Nat.find h] x = f^[Nat.find h - (j - i)] x := by
      have a1 : Nat.find h = (Nat.find h - j) + j := by omega
      have a2 : Nat.find h - (j - i) = (Nat.find h - j) + i := by omega
      rw [a2, Function.iterate_add_apply, he, ← Function.iterate_add_apply, ← a1]
    exact hmin (Nat.find h - (j - i)) (by omega) (by rw [← e1]; exact hT)
  have hinj : Function.Injective (fun k : Fin (Nat.find h + 1) => f^[k] x) := by
    intro i j he
    simp only at he
    rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
    · exact (key i j hlt (by omega) he).elim
    · exact Fin.ext heq
    · exact (key j i hgt (by omega) he.symm).elim
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hle
  have e : Fintype.card α = (Fintype.card α - Nat.find h) + Nat.find h := by omega
  rw [e, Function.iterate_add_apply, hT, Function.iterate_fixed hy]

/-- 3. A mark's set of things as a number is below 512. -/
theorem maskOf_lt (S : Finset (Option (Fin 8))) : maskOf S < 512 := by
  have h : maskOf S < 2 ^ 9 := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    rw [testBit_maskOf]
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro s _ hs
    have := srcIdx_le s
    omega
  simpa using h

/-- 3. Its count is the number's bits. -/
theorem card_eq_popc (S : Finset (Option (Fin 8))) : S.card = popc (maskOf S) := by
  classical
  rw [← Finset.card_image_of_injective S (srcIdx_injective (n := 8))]
  unfold popc
  congr 1
  ext j
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, testBit_maskOf, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by have := srcIdx_le s; omega, s, hs, rfl⟩
  · rintro ⟨_, s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- 4. In the class the renaming is S. -/
theorem halfTurn_is_S : ∀ i j : Fin 8, (∀ c : Fin 4, e4HeldStates (c + 2) j = e4HeldStates c i) →
    j = halfTurnPerm i := by
  decide +kernel

/-- 5. The held states and their inputs as numbers. -/
theorem held_codes : ∀ c : Fin 4, heldCodes.getD c 0 = code (e4HeldStates c) ∧
    heldCodes.getD ((c.val + 1) % 4) 0 = code (e4HeldStates (c + 1)) ∧
    decide (c.val % 2 = 1) = inputAt c ∧ decide ((c.val + 1) % 2 = 1) = inputAt (c + 1) := by
  decide +kernel

/-- 5. A drawing holding the four held states has each mark's mask among the options. -/
theorem fixedOk_of_held (w : Net 8) (hheld : ∀ c : Fin 4, step w (inputAt c) (e4HeldStates c) = e4HeldStates c)
    (i : Fin 8) : fixedOk i (maskOf (w i)) = true := by
  unfold fixedOk
  rw [List.all_eq_true]
  intro c hc
  have hc4 := List.mem_range.1 hc
  obtain ⟨e1, -, e3, -⟩ := held_codes ⟨c, hc4⟩
  simp only at e1 e3
  rw [e1, e3]
  have h1 := congrFun (hheld ⟨c, hc4⟩) i
  have h2 := cross_eq_mask w (inputAt ⟨c, hc4⟩) (e4HeldStates ⟨c, hc4⟩) none i
  unfold step at h1
  rw [h1] at h2
  rw [← h2, testBit_code]
  simp

/-- 5. The step on numbers, for any list of the drawing's masks. -/
theorem code_step (w : Net 8) (L : List ℕ) (hL : ∀ i : Fin 8, L.getD i 0 = maskOf (w i)) (a : Bool)
    (z : Fin 8 → Bool) : code (step w a z) = maskStep L a (code z) := by
  unfold maskStep
  congr 1
  funext i
  rw [hL i]
  exact cross_eq_mask w a z none i

/-- 5. And the run. -/
theorem code_run (w : Net 8) (L : List ℕ) (hL : ∀ i : Fin 8, L.getD i 0 = maskOf (w i)) (a : Bool)
    (z : Fin 8 → Bool) (T : ℕ) : code (run w a z T) = (maskStep L a)^[T] (code z) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    simp only [run] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', code_step w L hL, ih]

/-- 5. Where the search says no arrival before its fuel runs out, there is none. -/
theorem arrB_sound (M : List ℕ) (a : Bool) : ∀ (fuel s t : ℕ), arrB M a fuel s t = false →
    ∀ T, T ≤ fuel → (maskStep M a)^[T] s ≠ t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s t h T hT
    have hT0 : T = 0 := by omega
    subst hT0
    simpa [arrB] using h
  | succ f ih =>
    intro s t h T hT
    simp only [arrB] at h
    by_cases h1 : s = t
    · simp [h1] at h
    by_cases h2 : maskStep M a s = t
    · simp [h1, h2] at h
    by_cases h3 : maskStep M a s = s
    · have hall : ∀ k, (maskStep M a)^[k] s = s := fun k => Function.iterate_fixed h3 k
      rw [hall]
      exact h1
    by_cases h4 : maskStep M a (maskStep M a s) = s
    · have hall : ∀ k, (maskStep M a)^[k] s = s ∨ (maskStep M a)^[k] s = maskStep M a s := by
        intro k
        induction k with
        | zero => exact Or.inl rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply']
          rcases ihk with e | e <;> rw [e]
          · exact Or.inr rfl
          · exact Or.inl h4
      rcases hall T with e | e <;> rw [e]
      · exact h1
      · exact h2
    simp [h1, h2, h3, h4] at h
    cases T with
    | zero => exact h1
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact ih (maskStep M a s) t h k (by omega)

/-- 5. A drawing meeting A arrives, as the search reckons it. -/
theorem arrivesAll_of_halves (w : Net 8) (L : List ℕ) (hL : ∀ i : Fin 8, L.getD i 0 = maskOf (w i))
    (hA : Halves w e4HeldStates) : arrivesAll L = true := by
  obtain ⟨hheld, harr, -⟩ := hA
  unfold arrivesAll
  rw [List.all_eq_true]
  intro c hc
  have hc4 := List.mem_range.1 hc
  obtain ⟨e1, e2, -, e4⟩ := held_codes ⟨c, hc4⟩
  simp only at e1 e2 e4
  rw [e1, e2, e4]
  cases hb : arrB L (inputAt (⟨c, hc4⟩ + 1)) 256 (code (e4HeldStates ⟨c, hc4⟩))
      (code (e4HeldStates (⟨c, hc4⟩ + 1)))
  · exfalso
    have hex : ∃ T, (step w (inputAt (⟨c, hc4⟩ + 1)))^[T] (e4HeldStates ⟨c, hc4⟩) =
        e4HeldStates (⟨c, hc4⟩ + 1) := harr ⟨c, hc4⟩
    have hreach := iterate_card_of_reach (step w (inputAt (⟨c, hc4⟩ + 1))) (e4HeldStates ⟨c, hc4⟩)
      (e4HeldStates (⟨c, hc4⟩ + 1)) (hheld (⟨c, hc4⟩ + 1)) hex
    have hcard : Fintype.card (Fin 8 → Bool) = 256 := by simp
    rw [hcard] at hreach
    have hr2 : run w (inputAt (⟨c, hc4⟩ + 1)) (e4HeldStates ⟨c, hc4⟩) 256 = e4HeldStates (⟨c, hc4⟩ + 1) :=
      hreach
    have hrun := code_run w L hL (inputAt (⟨c, hc4⟩ + 1)) (e4HeldStates ⟨c, hc4⟩) 256
    rw [hr2] at hrun
    exact arrB_sound _ _ 256 _ _ hb 256 le_rfl hrun.symm
  · rfl

/-- 6. The rival's masks. -/
theorem rival_masks : ∀ i : Fin 8, rivalMasks.getD i 0 = maskOf (rivalNet i) := by
  decide +kernel

/-- 6. **Every drawing of the narrower class with at most sixteen connections is E4 or the rival.** -/
theorem the_narrower_class_at_sixteen (w : Net 8) (hA : Halves w e4HeldStates) (hS : HalfTurn w e4HeldStates)
    (hc : connections w ≤ 16) : w = e4Net ∨ w = rivalNet := by
  obtain ⟨σ, hw, hh⟩ := hS
  have hσ : ∀ i, σ i = halfTurnPerm i := fun i => halfTurn_is_S i (σ i) (fun c => hh c i)
  have hpart : ∀ i, maskOf (w (halfTurnPerm i)) = mapMask sl (maskOf (w i)) := by
    intro i
    rw [← hσ i, hw i, ← mapMask_maskOf]
    congr 1
    have hf : (fun k : Fin 8 => ((σ k : Fin 8) : ℕ)) = fun k => ((halfTurnPerm k : Fin 8) : ℕ) :=
      funext fun k => by rw [hσ k]
    rw [hf]
    decide
  have hcardp : ∀ i, (w (halfTurnPerm i)).card = (w i).card := by
    intro i
    rw [← hσ i, hw i, Finset.card_map]
  have hopt : ∀ i : Fin 8, maskOf (w i) ∈ optsAt i := fun i =>
    List.mem_filter.2 ⟨List.mem_range.2 (maskOf_lt _), fixedOk_of_held w hA.1 i⟩
  have p0 := hpart 0
  have p1 := hpart 1
  have p2 := hpart 2
  have p6 := hpart 6
  have c0 := hcardp 0
  have c1 := hcardp 1
  have c2 := hcardp 2
  have c6 := hcardp 6
  have s0 : halfTurnPerm 0 = 4 := rfl
  have s1 : halfTurnPerm 1 = 5 := rfl
  have s2 : halfTurnPerm 2 = 3 := rfl
  have s6 : halfTurnPerm 6 = 7 := rfl
  rw [s0] at p0 c0
  rw [s1] at p1 c1
  rw [s2] at p2 c2
  rw [s6] at p6 c6
  have hsum : popc (maskOf (w 0)) + popc (maskOf (w 1)) + popc (maskOf (w 2)) + popc (maskOf (w 6)) ≤ 8 := by
    have e : connections w = 2 * ((w 0).card + (w 1).card + (w 2).card + (w 6).card) := by
      unfold connections
      rw [Fin.sum_univ_eight]
      omega
    rw [← card_eq_popc, ← card_eq_popc, ← card_eq_popc, ← card_eq_popc]
    omega
  set L := assemble (maskOf (w 0)) (maskOf (w 1)) (maskOf (w 2)) (maskOf (w 6)) with hLdef
  have hL : ∀ i : Fin 8, L.getD i 0 = maskOf (w i) := by
    intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact p2.symm
    · exact p0.symm
    · exact p1.symm
    · rfl
    · exact p6.symm
  have hcand : L ∈ candidates := by
    obtain ⟨o0, o1, o2, o6⟩ := opts_eq
    have m0 : maskOf (w 0) ∈ opts0 := o0 ▸ hopt 0
    have m1 : maskOf (w 1) ∈ opts1 := o1 ▸ hopt 1
    have m2 : maskOf (w 2) ∈ opts2 := o2 ▸ hopt 2
    have m6 : maskOf (w 6) ∈ opts6 := o6 ▸ hopt 6
    have f4 : fixedOk 4 (mapMask sl (maskOf (w 0))) = true := by
      rw [← p0]
      exact (List.mem_filter.1 (hopt 4)).2
    have f5 : fixedOk 5 (mapMask sl (maskOf (w 1))) = true := by
      rw [← p1]
      exact (List.mem_filter.1 (hopt 5)).2
    have f3 : fixedOk 3 (mapMask sl (maskOf (w 2))) = true := by
      rw [← p2]
      exact (List.mem_filter.1 (hopt 3)).2
    have f7 : fixedOk 7 (mapMask sl (maskOf (w 6))) = true := by
      rw [← p6]
      exact (List.mem_filter.1 (hopt 7)).2
    unfold candidates
    simp only [List.mem_flatMap, List.mem_filterMap]
    refine ⟨_, m0, _, m1, _, m2, _, m6, ?_⟩
    simp [hsum, f4, f5, f3, f7, hLdef]
  have hsurv : L ∈ survivors := List.mem_filter.2 ⟨hcand, arrivesAll_of_halves w L hL hA⟩
  rw [survivors_eq] at hsurv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsurv
  rcases hsurv with h | h
  · right
    funext i
    apply maskOf_injective
    rw [← hL i, h]
    exact rival_masks i
  · left
    funext i
    apply maskOf_injective
    rw [← hL i, h]
    exact e4Masks_eq i

/-- 7. With record 205 read at every rest, it is E4. -/
theorem E4_alone_under_record_205_at_every_rest (w : Net 8) (hA : Halves w e4HeldStates)
    (hS : HalfTurn w e4HeldStates) (hc : connections w ≤ 16)
    (h205 : ∃ p q : Fin 8, KnockTurnsAQuarterAtEveryRest w p q) : w = e4Net := by
  rcases the_narrower_class_at_sixteen w hA hS hc with h | h
  · exact h
  · obtain ⟨p, q, hpq⟩ := h205
    subst h
    exact absurd hpq (the_rival_fails_every_reading.2.2.1 p q)

/-- 7. With record 201 read at every rest, it is E4. -/
theorem E4_alone_under_record_201_at_every_rest (w : Net 8) (hA : Halves w e4HeldStates)
    (hS : HalfTurn w e4HeldStates) (hc : connections w ≤ 16)
    (h201 : ∃ σ : Equiv.Perm (Fin 8), TwoKnocksRenamedAtEveryRest w σ) : w = e4Net := by
  rcases the_narrower_class_at_sixteen w hA hS hc with h | h
  · exact h
  · obtain ⟨σ, hσ⟩ := h201
    subst h
    exact absurd hσ (the_rival_fails_every_reading.2.2.2 σ)

/-- 8. E4 is in the class, meets both readings at every rest, and has sixteen connections. -/
theorem e4_meets_the_narrower_class :
    Halves e4Net e4HeldStates ∧ HalfTurn e4Net e4HeldStates ∧ KnockTurnsAQuarterAtEveryRest e4Net 3 7 ∧
      TwoKnocksRenamedAtEveryRest e4Net halfTurnPerm ∧ connections e4Net = 16 := by
  obtain ⟨-, -, e3, e4⟩ := E4_meets_every_reading
  refine ⟨⟨?_, ?_, 3, by decide, by decide⟩, ⟨halfTurnPerm, ?_, ?_⟩, e3, e4, by decide⟩
  · intro c
    fin_cases c <;> decide +kernel
  · intro c
    exact ⟨4, by fin_cases c <;> decide +kernel⟩
  · intro i
    fin_cases i <;> decide +kernel
  · intro c i
    fin_cases c <;> fin_cases i <;> rfl

/-- 9. **Record 215 picks E4: of the drawings of the class meeting record 205 (or record 201) at every rest, E4 has
sixteen connections and every other has more.** -/
theorem of_the_drawings_meeting_the_other_conditions_E4_has_the_fewest_connections :
    (Halves e4Net e4HeldStates ∧ HalfTurn e4Net e4HeldStates ∧ KnockTurnsAQuarterAtEveryRest e4Net 3 7 ∧
      TwoKnocksRenamedAtEveryRest e4Net halfTurnPerm ∧ connections e4Net = 16) ∧
    (∀ w : Net 8, Halves w e4HeldStates → HalfTurn w e4HeldStates →
      (∃ p q : Fin 8, KnockTurnsAQuarterAtEveryRest w p q) → w ≠ e4Net → 16 < connections w) ∧
    (∀ w : Net 8, Halves w e4HeldStates → HalfTurn w e4HeldStates →
      (∃ σ : Equiv.Perm (Fin 8), TwoKnocksRenamedAtEveryRest w σ) → w ≠ e4Net → 16 < connections w) := by
  refine ⟨e4_meets_the_narrower_class, ?_, ?_⟩
  · intro w hA hS h205 hne
    by_contra hle
    exact hne (E4_alone_under_record_205_at_every_rest w hA hS (by omega) h205)
  · intro w hA hS h201 hne
    by_contra hle
    exact hne (E4_alone_under_record_201_at_every_rest w hA hS (by omega) h201)

end APFSib.FifthRest
