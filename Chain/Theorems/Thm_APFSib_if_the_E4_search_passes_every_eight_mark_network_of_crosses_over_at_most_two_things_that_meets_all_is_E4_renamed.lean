/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_if_the_E4_search_passes_every_eight_mark_network_of_crosses_over_at_most_two_things_that_meets_all_is_E4_renamed
title: If the E4 search passes, every eight-mark network of crosses over at most two things that meets all is E4
 renamed
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:17 Pacific, "add to lean...derive the twins from the calculus..." (a
 direction; not a ruling). Used: this packet's definitions, its first three theorem files, and the E4 search.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. Sets of things are numbers: bit 0 the input, bit k + 1 mark k.
 1. testBit_maskOf, maskOf_injective, cross_eq_mask: a set of things and its number say the same; a mark is
    unmarked exactly when the point's marked things meet its set.
 2. maskOf_mem_cands, maskOf_mem_crossMasks, feasible2_of_holds: a cross over at most two things that makes every
    true point is among the candidates kept.
 3. mapMask_maskOf: renaming the number renames the set.
 4. mem_choices, of_mem_choices, mem_choices': what the choice lists hold.
 5. halfTurn_relabel, relabel_relabel, relabel_card: the half turn, renamings and card survive renaming.
 6. dfsAll_knock, knock_searchAll, four_knocksAll: if dfsAll passes at the true start, its walk along the true four
    knocks reaches leafOk at true points.
 7. hasHalfTurn_of: a network with the half turn passes hasHalfTurn at its own ways and wiring.
 8. e4Masks_eq, relabel_of_isE4: isE4 at a network's wiring gives a renaming that carries it to E4.
 9. e4_of_searchE4: if searchE4 8 passes, every network of eight crosses over at most two things that meets A, B, Q,
    C and the half turn is E4 renamed.
note: The search itself is run in the next file. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_every_mark_having_its_twin_two_knocks_on_is_enough_no_network_of_seven_marks_or_fewer_meets_A_B_Q_C_and_the_twins_weaker_than_the_half_turn
import Definitions.Def_APFSib_TheSearchOfEveryEightMarkNetworkOfCrossesOverAtMostTwoThingsWithTheHalfTurnForE4

set_option autoImplicit false

namespace APFSib.EightMarks

theorem testBit_maskOf {n : ℕ} (S : Finset (Option (Fin n))) (j : ℕ) :
    (maskOf S).testBit j = decide (∃ s ∈ S, srcIdx s = j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [maskOf]
  | insert a S ha ih =>
    unfold maskOf at ih ⊢
    rw [Finset.fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]
    by_cases h1 : srcIdx a = j <;> simp [h1]

theorem srcIdx_injective {n : ℕ} : Function.Injective (srcIdx : Option (Fin n) → ℕ) := by
  intro x y h
  cases x <;> cases y <;> simp_all [srcIdx, Fin.ext_iff]

theorem srcIdx_le {n : ℕ} (s : Option (Fin n)) : srcIdx s ≤ n := by
  cases s with
  | none => simp [srcIdx]
  | some k => simp only [srcIdx]; omega

theorem maskOf_injective {n : ℕ} : Function.Injective (maskOf : Finset (Option (Fin n)) → ℕ) := by
  intro S S' h
  ext s
  have := congrArg (fun m => m.testBit (srcIdx s)) h
  simp only [testBit_maskOf, decide_eq_decide] at this
  constructor
  · intro hs
    obtain ⟨s', hs', he⟩ := this.1 ⟨s, hs, rfl⟩
    rw [srcIdx_injective he] at hs'
    exact hs'
  · intro hs
    obtain ⟨s', hs', he⟩ := this.2 ⟨s, hs, rfl⟩
    rw [srcIdx_injective he] at hs'
    exact hs'

theorem land_eq_zero_iff (x y : ℕ) :
    x &&& y = 0 ↔ ∀ j, ¬ (x.testBit j = true ∧ y.testBit j = true) := by
  constructor
  · intro h j hj
    have := congrArg (fun m => m.testBit j) h
    simp [Nat.testBit_and, hj.1, hj.2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all

theorem cross_eq_mask {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) (e : Option ℕ) (i : Fin n) :
    cross w a z i = ((fullOf (code z, a, e) &&& maskOf (w i)) == 0) := by
  unfold cross
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, land_eq_zero_iff]
  simp only [testBit_maskOf, testBit_fullOf, decide_eq_true_eq]
  constructor
  · rintro h j ⟨hj, s, hs, rfl⟩
    rw [srcOn_code, h s hs] at hj
    exact Bool.false_ne_true hj
  · intro h s hs
    have h1 := h (srcIdx s)
    rw [srcOn_code] at h1
    cases hv : valueOf a z s
    · rfl
    · exact absurd ⟨hv, s, hs, rfl⟩ h1

theorem maskOf_mem_cands {n : ℕ} (S : Finset (Option (Fin n))) (hS : S.card ≤ 2) :
    maskOf S ∈ (0 :: (List.range (n + 1)).flatMap fun s =>
      (List.range' (s + 1) (n + 1 - s)).map fun t => pairMask n s t) := by
  classical
  rcases Nat.lt_or_ge S.card 1 with h0 | h1
  · have : S = ∅ := Finset.card_eq_zero.1 (show S.card = 0 by omega)
    subst this
    simp [maskOf]
  rcases Nat.lt_or_ge S.card 2 with h1' | h2
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    refine ⟨srcIdx x, List.mem_range.2 (by have := srcIdx_le x; omega), ?_⟩
    rw [List.mem_map]
    refine ⟨n + 1, List.mem_range'_1.2 ⟨by have := srcIdx_le x; omega, by omega⟩, ?_⟩
    have hx : srcIdx x ≠ n + 1 := by have := srcIdx_le x; omega
    simp [pairMask, maskOf, hx]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
    apply List.mem_cons_of_mem
    rw [List.mem_flatMap]
    have hne : srcIdx x ≠ srcIdx y := fun h => hxy (srcIdx_injective h)
    have hxl := srcIdx_le x
    have hyl := srcIdx_le y
    have hm : maskOf ({x, y} : Finset (Option (Fin n))) = 2 ^ srcIdx x ||| 2 ^ srcIdx y := by
      unfold maskOf
      rw [Finset.fold_insert (by simpa using hxy), Finset.fold_singleton, Nat.or_zero]
    rw [hm]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨srcIdx x, List.mem_range.2 (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨srcIdx y, List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩
      simp [pairMask, show srcIdx x ≠ n + 1 by omega, show srcIdx y ≠ n + 1 by omega]
    · refine ⟨srcIdx y, List.mem_range.2 (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨srcIdx x, List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩
      simp [pairMask, show srcIdx x ≠ n + 1 by omega, show srcIdx y ≠ n + 1 by omega, Nat.or_comm]

theorem testBit_foldr_or (g : ℕ → ℕ) (l : List ℕ) (j : ℕ) :
    (l.foldr (fun k acc => g k ||| acc) 0).testBit j = l.any fun k => (g k).testBit j := by
  induction l with
  | nil => simp
  | cons k l ih => simp [List.foldr, Nat.testBit_or, ih]

theorem testBit_ite_pow (b : Bool) (p j : ℕ) :
    (if b = true then 2 ^ p else 0).testBit j = (b && decide (p = j)) := by
  cases b <;> simp [Nat.testBit_two_pow]

theorem testBit_mapMask (σl : List ℕ) (m j : ℕ) :
    (mapMask σl m).testBit j = ((m.testBit 0 && decide (0 = j)) ||
      (List.range σl.length).any fun k => m.testBit (k + 1) && decide (σl.getD k 0 + 1 = j)) := by
  unfold mapMask
  rw [Nat.testBit_or, testBit_foldr_or, testBit_ite_pow]
  simp only [testBit_ite_pow]

theorem mapMask_maskOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Option (Fin n))) :
    mapMask (List.ofFn fun k => (σ k : ℕ)) (maskOf S) =
      maskOf (S.map (Equiv.optionCongr σ).toEmbedding) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_mapMask, testBit_maskOf, testBit_maskOf, List.length_ofFn]
  rw [Bool.eq_iff_iff]
  simp only [testBit_maskOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro (⟨⟨s, hs, hs0⟩, rfl⟩ | ⟨k, hk, ⟨s, hs, hsk⟩, hkj⟩)
    · cases s with
      | none => exact ⟨none, ⟨none, hs, rfl⟩, rfl⟩
      | some m => simp [srcIdx] at hs0
    · cases s with
      | none => simp [srcIdx] at hsk
      | some m =>
        refine ⟨some (σ m), ⟨some m, hs, rfl⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk, Option.getD_some] at hkj
        have hmk : m = ⟨k, hk⟩ := Fin.ext (by simpa [srcIdx] using hsk)
        subst hmk
        simpa [srcIdx] using hkj
  · rintro ⟨x, ⟨s, hs, rfl⟩, hsj⟩
    cases s with
    | none =>
      left
      exact ⟨⟨none, hs, rfl⟩, by simpa [srcIdx] using hsj⟩
    | some m =>
      right
      refine ⟨m, m.2, ⟨some m, hs, rfl⟩, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos m.2, Option.getD_some]
      simpa [srcIdx] using hsj

theorem mem_choices : ∀ (opts : List (List ℕ)) (σl : List ℕ), σl.length = opts.length →
    (∀ i (h1 : i < σl.length) (h2 : i < opts.length), σl[i] ∈ opts[i]) → σl.Nodup →
      σl ∈ choices opts
  | [], [], _, _, _ => by simp [choices]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | o :: opts, x :: σl, hl, hm, hn => by
    rw [choices, List.mem_flatMap]
    refine ⟨σl, mem_choices opts σl (by simpa using hl)
      (fun i h1 h2 => hm (i + 1) (by simpa using h1) (by simpa using h2)) (List.nodup_cons.1 hn).2, ?_⟩
    rw [List.mem_map]
    refine ⟨x, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨hm 0 (by simp) (by simp), ?_⟩
    simpa [List.contains_iff_mem] using (List.nodup_cons.1 hn).1

theorem of_mem_choices : ∀ (opts : List (List ℕ)) (τl : List ℕ), τl ∈ choices opts →
    τl.length = opts.length ∧ (∀ i (h1 : i < τl.length) (h2 : i < opts.length), τl[i] ∈ opts[i]) ∧
      τl.Nodup
  | [], τl, h => by simp [choices] at h; subst h; simp
  | o :: opts, τl, h => by
    rw [choices, List.mem_flatMap] at h
    obtain ⟨tail, htail, hx⟩ := h
    rw [List.mem_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    rw [List.mem_filter] at hx
    obtain ⟨hl, hm, hn⟩ := of_mem_choices opts tail htail
    refine ⟨by simp [hl], ?_, ?_⟩
    · intro i h1 h2
      rcases i with _ | i
      · simpa using hx.1
      · simpa using hm i (by simpa using h1) (by simpa using h2)
    · refine List.nodup_cons.2 ⟨?_, hn⟩
      simpa [List.contains_iff_mem] using hx.2

theorem mem_choices' : ∀ (lists : List (List ℕ)) (W : List ℕ), W.length = lists.length →
    (∀ i (h1 : i < W.length) (h2 : i < lists.length), W[i] ∈ lists[i]) → W ∈ leafOk.choices' lists
  | [], [], _, _ => by simp [leafOk.choices']
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | o :: lists, x :: W, hl, hm => by
    rw [leafOk.choices', List.mem_flatMap]
    refine ⟨W, mem_choices' lists W (by simpa using hl)
      (fun i h1 h2 => hm (i + 1) (by simpa using h1) (by simpa using h2)), ?_⟩
    rw [List.mem_map]
    exact ⟨x, hm 0 (by simp) (by simp), rfl⟩

theorem maskOf_mem_crossMasks {n : ℕ} (w : Net n) (i : Fin n) (hcard : (w i).card ≤ 2)
    (pts : List (ℕ × Bool × Option ℕ))
    (hp : ∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) :
    maskOf (w i) ∈ crossMasks n i pts := by
  unfold crossMasks
  rw [List.mem_filter]
  refine ⟨maskOf_mem_cands _ hcard, ?_⟩
  rw [List.all_eq_true]
  intro pt hpt
  obtain ⟨z, a, e, hhold, rfl⟩ := hp pt hpt
  have h1 := cross_eq_mask w a z (e.map Fin.val) i
  have h2 := reqAt_encode z a e i
  rw [← hhold i] at h2
  have h3 : ((fullOf (encodePt z a e) &&& maskOf (w i)) == 0) = reqAt i (encodePt z a e) := by
    rw [h2, h1]
    rfl
  rw [h3]
  simp

theorem feasible2_of_holds {n : ℕ} (w : Net n) (hcard : ∀ i, (w i).card ≤ 2)
    (pts : List (ℕ × Bool × Option ℕ))
    (hp : ∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) :
    feasible2 n pts = true := by
  unfold feasible2
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have := maskOf_mem_crossMasks w ⟨i, hi⟩ (hcard _) pts hp
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact List.ne_nil_of_mem this

theorem halfTurn_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hS : HalfTurn w h) : HalfTurn (relabelNet τ w) fun c => h c ∘ τ.symm := by
  obtain ⟨σ, hw, hh⟩ := hS
  refine ⟨τ.symm.trans (σ.trans τ), fun j => ?_, fun c j => ?_⟩
  · have he : (Equiv.optionCongr σ).toEmbedding.trans (Equiv.optionCongr τ).toEmbedding =
        (Equiv.optionCongr τ).toEmbedding.trans
          (Equiv.optionCongr (τ.symm.trans (σ.trans τ))).toEmbedding := by
      refine Function.Embedding.ext fun s => ?_
      cases s <;> simp [Equiv.symm_apply_eq]
    simp only [relabelNet, Equiv.trans_apply, Equiv.symm_apply_apply, hw, Finset.map_map, he]
  · simp [hh]

theorem relabel_relabel {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) (w : Net n) :
    relabelNet τ₂ (relabelNet τ₁ w) = relabelNet (τ₁.trans τ₂) w := by
  funext j
  have he : (Equiv.optionCongr τ₁).toEmbedding.trans (Equiv.optionCongr τ₂).toEmbedding =
      (Equiv.optionCongr (τ₁.trans τ₂)).toEmbedding := by
    refine Function.Embedding.ext fun s => ?_
    cases s <;> simp
  simp only [relabelNet, Finset.map_map, Equiv.symm_trans_apply, he]

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) (d : ℕ) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi, Option.getD_some]

theorem dfsAll_knock {n : ℕ} (w : Net n) (hcard : ∀ i, (w i).card ≤ 2) (L : List ℕ) (hs : ℕ → ℕ) (c : ℕ)
    (r : ℕ → Fin n → Bool) (T : ℕ)
    (h_end : code (r T) = hs (c + 1))
    (h_before : ∀ t < T, code (r t) ≠ hs (c + 1))
    (h_distinct : ∀ s s', s < s' → s' ≤ T → r s ≠ r s')
    (h_flip : ∀ t < T, ∃ e : Fin n, PointHolds w (r t) (inputOf (c + 1)) (some e) ∧
        ∀ i, r (t + 1) i = xor (r t i) (decide (e = i))) :
    ∀ k t, T - t = k → t ≤ T → ∀ fuel (vis : List ℕ),
      (∀ v ∈ vis, ∃ s ≤ t, v = code (r s)) →
      ∀ pts : List (ℕ × Bool × Option ℕ),
        (∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) →
        dfsAll n L hs fuel c (code (r t)) vis pts = true →
        ∃ fuel' pts', (∀ pt ∈ pts', ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) ∧
          (if c = 3 then leafOk n L pts'
            else dfsAll n L hs fuel' (c + 1) (hs (c + 1)) [hs (c + 1)] pts') = true := by
  intro k
  induction k with
  | zero =>
    intro t hk ht fuel vis _ pts hpts hd
    have htT : t = T := by omega
    subst htT
    cases fuel with
    | zero => simp [dfsAll] at hd
    | succ f =>
      rw [dfsAll, if_pos h_end] at hd
      exact ⟨f, pts, hpts, hd⟩
  | succ k ih =>
    intro t hk ht fuel vis hvis pts hpts hd
    have htT : t < T := by omega
    cases fuel with
    | zero => simp [dfsAll] at hd
    | succ f =>
      rw [dfsAll, if_neg (h_before t htT), List.all_eq_true] at hd
      obtain ⟨e, hhold, hflip⟩ := h_flip t htT
      have hz2 : code (r t) ^^^ 2 ^ (e : ℕ) = code (r (t + 1)) := (code_xor _ _ e hflip).symm
      have hpts' : ∀ pt ∈ (code (r t), inputOf (c + 1), some (e : ℕ)) :: pts,
          ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e := by
        intro pt hpt
        rcases List.mem_cons.1 hpt with rfl | hpt
        · exact ⟨r t, inputOf (c + 1), some e, hhold, rfl⟩
        · exact hpts pt hpt
      have he := hd e (List.mem_range.2 e.2)
      rw [hz2] at he
      have hnv : vis.contains (code (r (t + 1))) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_mem] at hc
        obtain ⟨s, hs, hv⟩ := hvis _ hc
        exact h_distinct s (t + 1) (by omega) (by omega) (code_injective hv).symm
      rw [hnv, feasible_of_holds w _ hpts', feasible2_of_holds w hcard _ hpts'] at he
      simp only [Bool.false_or, Bool.and_self, Bool.not_true] at he
      refine ih (t + 1) (by omega) (by omega) f _ ?_ _ hpts' he
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨t + 1, le_refl _, rfl⟩
      · obtain ⟨s, hs, hsv⟩ := hvis v hv
        exact ⟨s, by omega, hsv⟩

theorem knock_searchAll {n : ℕ} (w : Net n) (hcard : ∀ i, (w i).card ≤ 2) (h : Fin 4 → Fin n → Bool)
    (hA : Halves w h) (hC : OneAtATime w h) (L : List ℕ) (hs : ℕ → ℕ)
    (hhs : ∀ c : Fin 4, hs c.val = code (h c)) (hhs1 : ∀ c : Fin 4, hs (c.val + 1) = code (h (c + 1)))
    (c : Fin 4) (fuel : ℕ) (pts : List (ℕ × Bool × Option ℕ))
    (hpts : ∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e)
    (hd : dfsAll n L hs fuel c.val (hs c.val) [hs c.val] pts = true) :
    ∃ fuel' pts', (∀ pt ∈ pts', ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) ∧
      (if c.val = 3 then leafOk n L pts'
        else dfsAll n L hs fuel' (c.val + 1) (hs (c.val + 1)) [hs (c.val + 1)] pts') = true := by
  obtain ⟨T, hTend, hTbefore, hTdist, hTflip, _⟩ :=
    knock_chain w (inputAt (c + 1)) (h c) (h (c + 1)) (hA.2.1 c) (hC c)
  have hin : inputOf (c.val + 1) = inputAt (c + 1) := by fin_cases c <;> rfl
  have e : code (run w (inputAt (c + 1)) (h c) 0) = hs c.val := (hhs c).symm
  have hd' : dfsAll n L hs fuel c.val (code (run w (inputAt (c + 1)) (h c) 0)) [hs c.val] pts = true := by
    rw [e]
    exact hd
  exact dfsAll_knock w hcard L hs c.val (run w (inputAt (c + 1)) (h c)) T
    (by rw [hTend, hhs1])
    (fun t ht heq => hTbefore t ht (code_injective (heq.trans (hhs1 c))))
    hTdist
    (fun t ht => by rw [hin]; exact hTflip t ht)
    (T - 0) 0 rfl (Nat.zero_le _) fuel [hs c.val]
    (by
      intro v hv
      rw [List.mem_singleton] at hv
      exact ⟨0, le_refl _, hv.trans (hhs c)⟩)
    pts hpts hd'

theorem four_knocksAll {n : ℕ} (w : Net n) (hcard : ∀ i, (w i).card ≤ 2) (h : Fin 4 → Fin n → Bool)
    (hA : Halves w h) (hC : OneAtATime w h) (L : List ℕ) (hs : ℕ → ℕ)
    (hhs : ∀ c : Fin 4, hs c.val = code (h c)) (hhs1 : ∀ c : Fin 4, hs (c.val + 1) = code (h (c + 1)))
    (fuel : ℕ) (pts : List (ℕ × Bool × Option ℕ))
    (hpts : ∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e)
    (hd : dfsAll n L hs fuel 0 (hs 0) [hs 0] pts = true) :
    ∃ pts', (∀ pt ∈ pts', ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) ∧ leafOk n L pts' = true := by
  obtain ⟨f1, p1, g1, d1⟩ := knock_searchAll w hcard h hA hC L hs hhs hhs1 0 fuel pts hpts hd
  obtain ⟨f2, p2, g2, d2⟩ := knock_searchAll w hcard h hA hC L hs hhs hhs1 1 f1 p1 g1 d1
  obtain ⟨f3, p3, g3, d3⟩ := knock_searchAll w hcard h hA hC L hs hhs hhs1 2 f2 p2 g2 d2
  obtain ⟨_, p4, g4, d4⟩ := knock_searchAll w hcard h hA hC L hs hhs hhs1 3 f3 p3 g3 d3
  exact ⟨p4, g4, d4⟩

theorem twin_of_halfTurn {n : ℕ} (h : Fin 4 → Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (hh : ∀ (c : Fin 4) (i : Fin n), h (c + 2) (σ i) = h c i) (i : Fin n) :
    ∀ c, h c (σ i) = h (c + 2) i := by
  intro c
  have e := hh (c + 2) i
  have e2 : c + 2 + 2 = c := by fin_cases c <;> rfl
  rw [e2] at e
  exact e

theorem hasHalfTurn_of {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hS : HalfTurn w h) :
    hasHalfTurn (List.ofFn (patOf h)) (List.ofFn fun i => maskOf (w i)) = true := by
  obtain ⟨σ, hw, hh⟩ := hS
  unfold hasHalfTurn
  rw [List.any_eq_true]
  refine ⟨List.ofFn fun k => (σ k : ℕ), mem_choices _ _ (by simp) ?_ (List.nodup_ofFn.2 ?_), ?_⟩
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    rw [List.getElem_ofFn, List.getElem_map, List.mem_filter, List.mem_range]
    refine ⟨by rw [List.length_ofFn]; exact (σ _).2, ?_⟩
    rw [getD_ofFn _ _ (σ ⟨i, hi⟩).2, List.getElem_ofFn, beq_iff_eq]
    exact patOf_of_twin h _ _ (twin_of_halfTurn h σ hh _)
  · intro a b hab
    exact σ.injective (Fin.ext hab)
  · rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range, List.length_ofFn] at hi
    rw [getD_ofFn _ _ hi, getD_ofFn _ _ (σ ⟨i, hi⟩).2, getD_ofFn _ _ hi, beq_iff_eq, mapMask_maskOf]
    simp only [Fin.eta, hw]

theorem e4Masks_eq : ∀ k : Fin 8, e4Masks.getD k 0 = maskOf (e4Net k) := by decide

theorem relabel_of_isE4 (w : Net 8) (L : List ℕ) (hL : L.length = 8)
    (hE : isE4 L (List.ofFn fun i => maskOf (w i)) = true) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net := by
  unfold isE4 at hE
  rw [List.any_eq_true] at hE
  obtain ⟨base, _, hb⟩ := hE
  rw [List.any_eq_true] at hb
  obtain ⟨τl, hτ, hall⟩ := hb
  obtain ⟨hlen, hmem, hnd⟩ := of_mem_choices _ τl hτ
  rw [List.length_map, hL] at hlen
  have hlt : ∀ i (hi : i < τl.length), τl[i] < 8 := by
    intro i hi
    have := hmem i hi (by rw [List.length_map]; omega)
    rw [List.getElem_map, List.mem_filter, List.mem_range] at this
    exact this.1
  let f : Fin 8 → Fin 8 := fun i => ⟨τl[i.val]'(by omega), hlt _ _⟩
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, Fin.mk.injEq] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
  let τ : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hτl : τl = List.ofFn fun k => (τ k : ℕ) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    rw [List.getElem_ofFn]
    rfl
  have key : ∀ i : Fin 8, (w i).map (Equiv.optionCongr τ).toEmbedding = e4Net (τ i) := by
    intro i
    apply maskOf_injective
    rw [List.all_eq_true] at hall
    have hi := hall i (List.mem_range.2 i.2)
    rw [beq_iff_eq, getD_ofFn _ _ i.2, hτl, getD_ofFn _ _ i.2] at hi
    rw [← mapMask_maskOf, hi, Fin.eta, e4Masks_eq]
  refine ⟨τ, funext fun j => ?_⟩
  have := key (τ.symm j)
  rw [Equiv.apply_symm_apply] at this
  exact this

theorem relabel_card {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (hcard : ∀ i, (w i).card ≤ 2) (j : Fin n) :
    (relabelNet τ w j).card ≤ 2 := by
  rw [relabelNet, Finset.card_map]
  exact hcard _

theorem e4_of_searchE4 (hsearch : searchE4 8 = true) (w : Net 8) (hcard : ∀ i, (w i).card ≤ 2)
    (hM : MeetsAll w) : ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net := by
  obtain ⟨h, p, q, hA, hB, hQ, hC, hHT⟩ := hM
  have hS := the_half_turn_gives_the_counts w h hHT
  -- the four ways and their twins
  have pair : ∀ (x y : ℕ), rot2 x = y → rot2 y = x → ∀ i, (patOf h i = x ∨ patOf h i = y) →
      (∃ j, patOf h j = x) ∧ (∃ j, patOf h j = y) := by
    intro x y hxy hyx i hi
    obtain ⟨j, hj⟩ := twin_exists h hS i
    rcases hi with hi | hi
    · rw [hi, hxy] at hj
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rw [hi, hyx] at hj
      exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  have four : (∃ j, patOf h j = 3) ∧ (∃ j, patOf h j = 6) ∧ (∃ j, patOf h j = 9) ∧
      (∃ j, patOf h j = 12) := by
    rcases gray_ways h p q hB hQ with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl p hp
      obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
    · obtain ⟨a3, a12⟩ := pair 3 12 rfl rfl p hp
      obtain ⟨a6, a9⟩ := pair 6 9 rfl rfl q hq
      exact ⟨a3, a6, a9, a12⟩
  -- sort the marks by the ways they read
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 8), Monotone (patOf h ∘ σ) :=
    ⟨_, Tuple.monotone_sort (patOf h)⟩
  have hA' := halves_relabel σ.symm w h hA
  have hC' := oneAtATime_relabel σ.symm w h hC
  have hHT' := halfTurn_relabel σ.symm w h hHT
  simp only [Equiv.symm_symm] at hA' hC' hHT'
  have hcard' := relabel_card σ.symm w hcard
  have hsorted : (List.ofFn (patOf fun c => h c ∘ σ)).SortedLE := by
    rw [List.sortedLE_ofFn_iff]
    exact hσ
  have hperm : List.Perm (List.ofFn (patOf fun c => h c ∘ σ)) (List.ofFn (patOf h)) :=
    Equiv.Perm.ofFn_comp_perm σ (patOf h)
  have hmem : ∀ x, (∃ j, patOf h j = x) → x ∈ List.ofFn (patOf fun c => h c ∘ σ) := by
    intro x hx
    rw [hperm.mem_iff, List.mem_ofFn]
    exact hx
  have hHL := hasHalfTurn_of (relabelNet σ.symm w) (fun c => h c ∘ σ) hHT'
  obtain ⟨a3, a6, a9, a12⟩ := four
  obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn (patOf fun c => h c ∘ σ) := ⟨_, rfl⟩
  rw [← hLdef] at hsorted hperm hmem hHL
  have m3 := hmem 3 a3
  have m6 := hmem 6 a6
  have m9 := hmem 9 a9
  have m12 := hmem 12 a12
  have hL := eq_withTheFour L hsorted m3 m6 m9 m12
  have hLlen : L.length = 8 := by rw [hLdef, List.length_ofFn]
  have hrest : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists (8 - 4) 0 := by
    have hlen := length_rest L m3 m6 m9 m12
    rw [hLlen] at hlen
    rw [← hlen]
    apply mem_sortedLists
    · exact (List.sortedLE_iff_pairwise.1 hsorted).sublist (rest_sublist L)
    · intro x hx
      have hxL := (rest_sublist L).subset hx
      rw [hLdef, List.mem_ofFn] at hxL
      obtain ⟨j, rfl⟩ := hxL
      exact ⟨Nat.zero_le _, patOf_lt _ _⟩
  have hcounts : countsOk L = true := by
    unfold countsOk
    rw [List.all_eq_true]
    intro P hP
    rw [List.mem_range] at hP
    rw [beq_iff_eq, hperm.count_eq, hperm.count_eq, ← count_ofFn, ← count_ofFn]
    exact counts_of_sameCounts h hS P hP
  -- held states as numbers
  have g : ∀ c : Fin 4, stateOf L (c.val % 4) = code (h c ∘ σ) := by
    intro c
    rw [Nat.mod_eq_of_lt c.2, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) c
  have g1 : ∀ c : Fin 4, stateOf L ((c.val + 1) % 4) = code (h (c + 1) ∘ σ) := by
    intro c
    have e : (c.val + 1) % 4 = (c + 1).val := by fin_cases c <;> rfl
    rw [e, hLdef]
    exact stateOf_patOf (fun c => h c ∘ σ) (c + 1)
  have hgood : ∀ pt ∈ heldPts (fun c => stateOf L (c % 4)),
      ∃ z a e, PointHolds (relabelNet σ.symm w) z a e ∧ pt = encodePt z a e := by
    intro pt hpt
    have hheld : ∀ c : Fin 4, PointHolds (relabelNet σ.symm w) (h c ∘ σ) (inputAt c) none := by
      intro c i
      have := congrFun (hA'.1 c) i
      simpa [step] using this
    simp only [heldPts, List.mem_cons, List.mem_nil_iff, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl
    · exact ⟨_, _, _, hheld 0, by rw [encodePt, ← g 0]; rfl⟩
    · exact ⟨_, _, _, hheld 1, by rw [encodePt, ← g 1]; rfl⟩
    · exact ⟨_, _, _, hheld 2, by rw [encodePt, ← g 2]; rfl⟩
    · exact ⟨_, _, _, hheld 3, by rw [encodePt, ← g 3]; rfl⟩
  -- the search passes this list of ways, so it walks the true knocks to the true wiring
  unfold searchE4 at hsearch
  rw [List.all_eq_true] at hsearch
  have hbody := hsearch _ hrest
  unfold searchE4Body at hbody
  rw [← hL, hcounts, feasible_of_holds _ _ hgood] at hbody
  simp only [Bool.not_true, Bool.false_or] at hbody
  obtain ⟨pts, hpts, hleaf⟩ := four_knocksAll (relabelNet σ.symm w) hcard' (fun c => h c ∘ σ) hA' hC' L
    (fun c => stateOf L (c % 4)) g g1 _ _ hgood hbody
  unfold leafOk at hleaf
  rw [List.all_eq_true] at hleaf
  have hW : (List.ofFn fun i => maskOf (relabelNet σ.symm w i)) ∈
      leafOk.choices' ((List.range 8).map fun i => crossMasks 8 i pts) := by
    apply mem_choices' _ _ (by simp)
    intro i h1 h2
    have hi : i < 8 := by simpa using h1
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact maskOf_mem_crossMasks (relabelNet σ.symm w) ⟨i, hi⟩ (hcard' _) pts hpts
  have hone := hleaf _ hW
  rw [hHL, Bool.not_true, Bool.false_or] at hone
  obtain ⟨τ, hτ⟩ := relabel_of_isE4 _ L hLlen hone
  exact ⟨σ.symm.trans τ, by rw [← relabel_relabel]; exact hτ⟩

end APFSib.EightMarks
