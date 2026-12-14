/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_the_search_finds_every_network_of_marks_that_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_counts_two_knocks_on
title: The search finds every network of marks that halves, is read by two marks in quarter turns, turns one mark
 at a time and has the counts two knocks on
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 16:20 Pacific, "need to finish this - lets proceed" (a direction; not a
 ruling). Used: this packet's two definition files.
status: PROVED (standard axioms or fewer). No definitions.
statement: in words. For any n, any network w of n marks (crosses over any sets), held states h and marks p, q:
 if w halves (A), p and q read the held states (B) in quarter turns (Q), one mark turns at a time (C), and every
 way a mark reads is read as often two knocks on, then search n is true (search_finds). The steps:
 1. code, patOf, stateOf: a state is fixed by its number; a sorted list of ways gives the held states' numbers.
 2. testBit_fullOf, testBit_blockedMask, feasible_of_holds: points that a network makes pass the check, since what a
    mark holds lies among the things unmarked wherever it must be marked.
 3. knock_chain: under C a knock is a chain of states, each one mark from the last, none twice, at most 2^n.
 4. dfs_knock, knock_search: the search walks every such chain.
 5. relabel lemmas: renaming the marks keeps A and C; sorting the marks by their ways is a renaming.
 6. gray_ways, twin_exists: two marks in quarter turns read the ways 6 or 9 and 3 or 12; with the counts, every
    way has its twin two knocks on, so 3, 6, 9 and 12 are all read.
note: The search is this seat's; nothing in it is trusted. What is trusted is the kernel's run of it (in the
 sibling theorem file) and these proofs that it misses nothing. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFSib_TheSearchOfEveryNetworkOfMarksByTheWaysItsMarksReadAndItsKnocksOneMarkAtATime
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace APFSib.EightMarks

theorem testBit_code : ∀ {n : ℕ} (z : Fin n → Bool) (i : Fin n), (code z).testBit i = z i
  | 0, _, i => i.elim0
  | n + 1, z, i => by
    cases i using Fin.cases with
    | zero => simp [code]
    | succ j =>
      have := testBit_code (fun k : Fin n => z k.succ) j
      simp only [code, Fin.val_succ, Nat.testBit_bit_succ]
      exact this

theorem testBit_code_ge : ∀ {n : ℕ} (z : Fin n → Bool) (j : ℕ), n ≤ j → (code z).testBit j = false
  | 0, _, j, _ => by simp [code]
  | n + 1, z, j, hj => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [code, Nat.testBit_bit_succ]
    exact testBit_code_ge _ k (by omega)

theorem code_injective {n : ℕ} : Function.Injective (code : (Fin n → Bool) → ℕ) := by
  intro z z' hzz
  funext i
  rw [← testBit_code z i, ← testBit_code z' i, hzz]

theorem code_xor {n : ℕ} (z z' : Fin n → Bool) (e : Fin n)
    (hz : ∀ i, z' i = xor (z i) (decide (e = i))) : code z' = code z ^^^ 2 ^ (e : ℕ) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hj : j < n
  · have h1 := testBit_code z' ⟨j, hj⟩
    have h2 := testBit_code z ⟨j, hj⟩
    simp only at h1 h2
    rw [h1, h2, hz]
    congr 1
    simp [Fin.ext_iff]
  · rw [testBit_code_ge _ _ (by omega), testBit_code_ge _ _ (by omega)]
    have : (e : ℕ) ≠ j := by omega
    simp [this]

theorem testBit_patOf {n : ℕ} (h : Fin 4 → Fin n → Bool) (i : Fin n) (c : Fin 4) :
    (patOf h i).testBit c = h c i := by
  have key : ∀ x0 x1 x2 x3 : Bool, ∀ c : Fin 4,
      (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat).testBit c = ![x0, x1, x2, x3] c := by
    decide
  unfold patOf
  rw [key]
  fin_cases c <;> rfl

theorem patOf_lt {n : ℕ} (h : Fin 4 → Fin n → Bool) (i : Fin n) : patOf h i < 16 := by
  unfold patOf
  generalize h 0 i = x0
  generalize h 1 i = x1
  generalize h 2 i = x2
  generalize h 3 i = x3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

theorem stateOf_ofFn : ∀ {n : ℕ} (f : Fin n → ℕ) (c : ℕ),
    stateOf (List.ofFn f) c = code fun j => (f j).testBit c
  | 0, _, _ => by simp [stateOf, code]
  | n + 1, f, c => by
    rw [List.ofFn_succ, stateOf, stateOf_ofFn (fun j : Fin n => f j.succ) c]
    rfl

theorem stateOf_patOf {n : ℕ} (h : Fin 4 → Fin n → Bool) (c : Fin 4) :
    stateOf (List.ofFn (patOf h)) c = code (h c) := by
  rw [stateOf_ofFn]
  congr 1
  funext j
  exact testBit_patOf h j c

theorem srcOn_code {n : ℕ} (z : Fin n → Bool) (a : Bool) (s : Option (Fin n)) :
    srcOn (code z) a (srcIdx s) = valueOf a z s := by
  cases s with
  | none => rfl
  | some k => simp [srcOn, srcIdx, valueOf, testBit_code]

theorem reqAt_encode {n : ℕ} (z : Fin n → Bool) (a : Bool) (e : Option (Fin n)) (i : Fin n) :
    reqAt i (encodePt z a e) = xor (z i) (decide (e = some i)) := by
  unfold reqAt encodePt
  simp only [testBit_code]
  congr 1
  cases e with
  | none => simp
  | some k =>
    by_cases hk : (k : ℕ) = i <;> simp [hk, Fin.ext_iff]

theorem count_ofFn {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (Finset.univ.filter fun i => f i = a).card = (List.ofFn f).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.card_filter_univ_succ', List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
    by_cases h0 : f 0 = a <;> simp [h0, add_comm]

theorem testBit_fullOf (pt : ℕ × Bool × Option ℕ) (s : ℕ) :
    (fullOf pt).testBit s = srcOn pt.1 pt.2.1 s := by
  cases s with
  | zero => simp [fullOf, srcOn]
  | succ k => simp only [fullOf, srcOn, Nat.testBit_bit_succ]

theorem testBit_blockedMask (i : ℕ) (pts : List (ℕ × Bool × Option ℕ)) (s : ℕ) :
    (blockedMask i pts).testBit s = pts.any fun pt => reqAt i pt && srcOn pt.1 pt.2.1 s := by
  induction pts with
  | nil => simp [blockedMask]
  | cons pt pts ih =>
    rw [blockedMask, List.any_cons]
    by_cases hr : reqAt i pt = true
    · rw [if_pos hr, Nat.testBit_or, testBit_fullOf, ih, hr, Bool.true_and]
    · rw [if_neg hr, ih]
      simp [hr]

theorem feasible_of_holds {n : ℕ} (w : Net n) (pts : List (ℕ × Bool × Option ℕ))
    (hp : ∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) :
    feasible n pts = true := by
  unfold feasible
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  unfold markOk
  rw [List.all_eq_true]
  intro pt hpt
  obtain ⟨z, a, e, hhold, rfl⟩ := hp pt hpt
  have hreq : reqAt i (encodePt z a e) = cross w a z ⟨i, hi⟩ := by
    have := reqAt_encode z a e ⟨i, hi⟩
    simp only at this
    rw [this, hhold ⟨i, hi⟩]
  rw [Bool.or_eq_true, hreq]
  by_cases hc : cross w a z ⟨i, hi⟩ = true
  · exact Or.inl hc
  · right
    have hex : ∃ s ∈ w ⟨i, hi⟩, valueOf a z s = true := by
      unfold cross at hc
      simpa using hc
    obtain ⟨s, hs, hv⟩ := hex
    have hsl : srcIdx s < n + 1 := by
      cases s with
      | none => simp [srcIdx]
      | some k => simp only [srcIdx]; omega
    have hblocked : (blockedMask i pts).testBit (srcIdx s) = false := by
      rw [testBit_blockedMask, List.any_eq_false]
      intro pt' hpt'
      obtain ⟨z', a', e', hhold', rfl⟩ := hp pt' hpt'
      have hreq' : reqAt i (encodePt z' a' e') = cross w a' z' ⟨i, hi⟩ := by
        have := reqAt_encode z' a' e' ⟨i, hi⟩
        simp only at this
        rw [this, hhold' ⟨i, hi⟩]
      rw [hreq']
      intro hboth
      rw [Bool.and_eq_true] at hboth
      obtain ⟨hc', hs'⟩ := hboth
      unfold cross at hc'
      have hfalse := (of_decide_eq_true hc') s hs
      have h2 : srcOn (code z') a' (srcIdx s) = true := hs'
      rw [srcOn_code, hfalse] at h2
      exact Bool.false_ne_true h2
    have hbit : (fullOf (encodePt z a e) &&& ((2 ^ (n + 1) - 1) ^^^ blockedMask i pts)).testBit
        (srcIdx s) = true := by
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hblocked, testBit_fullOf]
      show (srcOn (code z) a (srcIdx s) && (decide (srcIdx s < n + 1) ^^ false)) = true
      rw [srcOn_code, hv]
      simp [hsl]
    rw [bne_iff_ne]
    intro h0
    rw [h0, Nat.zero_testBit] at hbit
    exact Bool.false_ne_true hbit

theorem run_succ' {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) (t : ℕ) :
    run w a z (t + 1) = step w a (run w a z t) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add {n : ℕ} (w : Net n) (a : Bool) (z : Fin n → Bool) (s t : ℕ) :
    run w a (run w a z s) t = run w a z (s + t) := by
  unfold run
  rw [← Function.iterate_add_apply, add_comm]

theorem run_fixed {n : ℕ} (w : Net n) (a : Bool) (y : Fin n → Bool) (hy : step w a y = y) (t : ℕ) :
    run w a y t = y :=
  Function.iterate_fixed hy t

theorem knock_chain {n : ℕ} (w : Net n) (a : Bool) (z0 y : Fin n → Bool)
    (hreach : ∃ T, run w a z0 T = y)
    (hone : ∀ t, (Finset.univ.filter fun i => run w a z0 (t + 1) i ≠ run w a z0 t i).card ≤ 1) :
    ∃ T, run w a z0 T = y ∧ (∀ t < T, run w a z0 t ≠ y) ∧
      (∀ s s', s < s' → s' ≤ T → run w a z0 s ≠ run w a z0 s') ∧
      (∀ t < T, ∃ e : Fin n, PointHolds w (run w a z0 t) a (some e) ∧
        ∀ i, run w a z0 (t + 1) i = xor (run w a z0 t i) (decide (e = i))) ∧
      T + 1 ≤ 2 ^ n := by
  classical
  have hT : run w a z0 (Nat.find hreach) = y := Nat.find_spec hreach
  have hmin : ∀ t < Nat.find hreach, run w a z0 t ≠ y := fun t ht => Nat.find_min hreach ht
  have hdist : ∀ s s', s < s' → s' ≤ Nat.find hreach → run w a z0 s ≠ run w a z0 s' := by
    intro s s' hss' hs'T heq
    have h1 : run w a z0 (s + (Nat.find hreach - s')) = run w a z0 (s' + (Nat.find hreach - s')) := by
      rw [← run_add, ← run_add, heq]
    rw [show s' + (Nat.find hreach - s') = Nat.find hreach by omega, hT] at h1
    exact hmin (s + (Nat.find hreach - s')) (by omega) h1
  refine ⟨Nat.find hreach, hT, hmin, hdist, ?_, ?_⟩
  · intro t ht
    have hne : run w a z0 (t + 1) ≠ run w a z0 t := fun heq =>
      hdist t (t + 1) (by omega) (by omega) heq.symm
    obtain ⟨e, he⟩ : ∃ e, run w a z0 (t + 1) e ≠ run w a z0 t e := by
      by_contra hcon
      exact hne (funext fun i => by
        by_contra hi
        exact hcon ⟨i, hi⟩)
    have honly : ∀ i, run w a z0 (t + 1) i ≠ run w a z0 t i → i = e := by
      intro i hi
      by_contra hie
      have hsub : ({i, e} : Finset (Fin n)) ⊆
          Finset.univ.filter fun j => run w a z0 (t + 1) j ≠ run w a z0 t j := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_filter]
        rcases hj with rfl | rfl
        · exact ⟨Finset.mem_univ _, hi⟩
        · exact ⟨Finset.mem_univ _, he⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hie] at hle
      have := hone t
      omega
    have hflip : ∀ i, run w a z0 (t + 1) i = xor (run w a z0 t i) (decide (e = i)) := by
      intro i
      by_cases hie : e = i
      · subst hie
        revert he
        cases run w a z0 (t + 1) e <;> cases run w a z0 t e <;> simp
      · have hsame : run w a z0 (t + 1) i = run w a z0 t i := by
          by_contra hc
          exact hie (honly i hc).symm
        simp [hsame, hie]
    refine ⟨e, ?_, hflip⟩
    intro i
    have h1 := hflip i
    rw [run_succ'] at h1
    simpa [step] using h1
  · have hinj : Function.Injective fun s : Fin (Nat.find hreach + 1) => run w a z0 s := by
      intro s s' hss
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hdist s s' hlt (by omega) hss
      · exact hdist s' s hlt (by omega) hss.symm
    have := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fun, Fintype.card_bool] using this

theorem dfs_knock {n : ℕ} (w : Net n) (hs : ℕ → ℕ) (c : ℕ) (r : ℕ → Fin n → Bool) (T F : ℕ)
    (h_end : code (r T) = hs (c + 1))
    (h_before : ∀ t < T, code (r t) ≠ hs (c + 1))
    (h_distinct : ∀ s s', s < s' → s' ≤ T → r s ≠ r s')
    (h_flip : ∀ t < T, ∃ e : Fin n, PointHolds w (r t) (inputOf (c + 1)) (some e) ∧
        ∀ i, r (t + 1) i = xor (r t i) (decide (e = i)))
    (h_next : ∀ fuel, F ≤ fuel → ∀ pts : List (ℕ × Bool × Option ℕ),
        (∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) →
        (if c = 3 then true else dfs n hs fuel (c + 1) (hs (c + 1)) [hs (c + 1)] pts) = true) :
    ∀ k t, T - t = k → t ≤ T → ∀ fuel, T - t + F < fuel → ∀ vis : List ℕ,
      (∀ v ∈ vis, ∃ s ≤ t, v = code (r s)) →
      ∀ pts : List (ℕ × Bool × Option ℕ),
        (∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) →
        dfs n hs fuel c (code (r t)) vis pts = true := by
  intro k
  induction k with
  | zero =>
    intro t hk ht fuel hfuel vis _ pts hpts
    have htT : t = T := by omega
    subst htT
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dfs, if_pos h_end]
    exact h_next fuel' (by omega) pts hpts
  | succ k ih =>
    intro t hk ht fuel hfuel vis hvis pts hpts
    have htT : t < T := by omega
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [dfs, if_neg (h_before t htT)]
    obtain ⟨e, hhold, hflip⟩ := h_flip t htT
    have hz2 : code (r t) ^^^ 2 ^ (e : ℕ) = code (r (t + 1)) := (code_xor _ _ e hflip).symm
    have hpts' : ∀ pt ∈ (code (r t), inputOf (c + 1), some (e : ℕ)) :: pts,
        ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e := by
      intro pt hpt
      rcases List.mem_cons.1 hpt with rfl | hpt
      · exact ⟨r t, inputOf (c + 1), some e, hhold, rfl⟩
      · exact hpts pt hpt
    rw [List.any_eq_true]
    refine ⟨e, List.mem_range.2 e.2, ?_⟩
    rw [hz2, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨?_, feasible_of_holds w _ hpts', ?_⟩
    · rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hc
      rw [List.contains_iff_mem] at hc
      obtain ⟨s, hs, hv⟩ := hvis _ hc
      exact h_distinct s (t + 1) (by omega) (by omega) (code_injective hv).symm
    · refine ih (t + 1) (by omega) (by omega) fuel' (by omega) _ ?_ _ hpts'
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨t + 1, le_refl _, rfl⟩
      · obtain ⟨s, hs, hsv⟩ := hvis v hv
        exact ⟨s, by omega, hsv⟩

theorem cross_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (a : Bool) (z : Fin n → Bool)
    (j : Fin n) : cross (relabelNet τ w) a (z ∘ τ.symm) j = cross w a z (τ.symm j) := by
  unfold cross relabelNet
  rw [decide_eq_decide, Finset.forall_mem_map]
  apply forall₂_congr
  intro s _
  cases s <;> simp [valueOf]

theorem step_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (a : Bool) (z : Fin n → Bool) :
    step (relabelNet τ w) a (z ∘ τ.symm) = step w a z ∘ τ.symm :=
  funext fun j => cross_relabel τ w a z j

theorem run_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (a : Bool) (z : Fin n → Bool)
    (t : ℕ) : run (relabelNet τ w) a (z ∘ τ.symm) t = run w a z t ∘ τ.symm := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_succ', ih, step_relabel, run_succ']

theorem halves_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hA : Halves w h) : Halves (relabelNet τ w) fun c => h c ∘ τ.symm := by
  obtain ⟨hheld, hreach, o, ho⟩ := hA
  refine ⟨fun c => ?_, fun c => ?_, τ o, ?_⟩
  · show step (relabelNet τ w) (inputAt c) (h c ∘ τ.symm) = h c ∘ τ.symm
    rw [step_relabel, hheld c]
  · obtain ⟨T, hT⟩ := hreach c
    refine ⟨T, ?_⟩
    show run (relabelNet τ w) (inputAt (c + 1)) (h c ∘ τ.symm) T = h (c + 1) ∘ τ.symm
    rw [run_relabel, hT]
  · simpa using ho

theorem oneAtATime_relabel {n : ℕ} (τ : Equiv.Perm (Fin n)) (w : Net n) (h : Fin 4 → Fin n → Bool)
    (hC : OneAtATime w h) : OneAtATime (relabelNet τ w) fun c => h c ∘ τ.symm := by
  intro c t
  have hle := hC c t
  show (Finset.univ.filter fun i =>
    run (relabelNet τ w) (inputAt (c + 1)) (h c ∘ τ.symm) (t + 1) i ≠
      run (relabelNet τ w) (inputAt (c + 1)) (h c ∘ τ.symm) t i).card ≤ 1
  simp only [run_relabel, Function.comp_apply]
  calc _ = (Finset.univ.filter fun i =>
          run w (inputAt (c + 1)) (h c) (t + 1) i ≠ run w (inputAt (c + 1)) (h c) t i).card := by
        apply Finset.card_equiv τ.symm
        intro i
        simp
    _ ≤ 1 := hle

theorem pat_eq_iff_bits : ∀ P, P < 16 → ∀ x0 x1 x2 x3 : Bool,
    (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat = P ↔
      (x0 = P.testBit 0 ∧ x1 = P.testBit 1 ∧ x2 = P.testBit 2 ∧ x3 = P.testBit 3)) := by
  decide

theorem pat_eq_rot2_iff_bits : ∀ P, P < 16 → ∀ x0 x1 x2 x3 : Bool,
    (x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat = rot2 P ↔
      (x2 = P.testBit 0 ∧ x3 = P.testBit 1 ∧ x0 = P.testBit 2 ∧ x1 = P.testBit 3)) := by
  decide

theorem fun4_eq_iff (f : Fin 4 → Bool) (P : ℕ) :
    (f = fun c : Fin 4 => P.testBit c) ↔
      (f 0 = P.testBit 0 ∧ f 1 = P.testBit 1 ∧ f 2 = P.testBit 2 ∧ f 3 = P.testBit 3) := by
  constructor
  · intro hf
    subst hf
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩
    funext c
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
    · exact h3

theorem counts_of_sameCounts {n : ℕ} (h : Fin 4 → Fin n → Bool) (hS : SameCountsTwoKnocksOn h)
    (P : ℕ) (hP : P < 16) :
    (Finset.univ.filter fun i => patOf h i = P).card =
      (Finset.univ.filter fun i => patOf h i = rot2 P).card := by
  have e1 : (Finset.univ.filter fun i => patOf h i = P) =
      Finset.univ.filter fun i => (fun c => h c i) = fun c : Fin 4 => P.testBit c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fun4_eq_iff]
    exact pat_eq_iff_bits P hP _ _ _ _
  have e2 : (Finset.univ.filter fun i => patOf h i = rot2 P) =
      Finset.univ.filter fun i => (fun c => h (c + 2) i) = fun c : Fin 4 => P.testBit c := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fun4_eq_iff]
    exact pat_eq_rot2_iff_bits P hP _ _ _ _
  rw [e1, e2]
  exact hS _

theorem gray_ways {n : ℕ} (h : Fin 4 → Fin n → Bool) (p q : Fin n) (hB : ReadByTwo h p q)
    (hQ : QuarterTurns h p q) :
    ((patOf h p = 6 ∨ patOf h p = 9) ∧ (patOf h q = 3 ∨ patOf h q = 12)) ∨
      ((patOf h p = 3 ∨ patOf h p = 12) ∧ (patOf h q = 6 ∨ patOf h q = 9)) := by
  obtain ⟨_, hB⟩ := hB
  have h01 := hB 0 1 (by decide)
  have h02 := hB 0 2 (by decide)
  have h03 := hB 0 3 (by decide)
  have h12 := hB 1 2 (by decide)
  have h13 := hB 1 3 (by decide)
  have h23 := hB 2 3 (by decide)
  have q0 := hQ 0
  have q1 := hQ 1
  have q2 := hQ 2
  have q3 := hQ 3
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e1] at q0
  rw [e2] at q1
  rw [e3] at q2
  rw [e4] at q3
  unfold patOf
  revert h01 h02 h03 h12 h13 h23 q0 q1 q2 q3
  generalize h 0 p = x0
  generalize h 1 p = x1
  generalize h 2 p = x2
  generalize h 3 p = x3
  generalize h 0 q = y0
  generalize h 1 q = y1
  generalize h 2 q = y2
  generalize h 3 q = y3
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases y0 <;> cases y1 <;> cases y2 <;>
    cases y3 <;> decide

theorem twin_exists {n : ℕ} (h : Fin 4 → Fin n → Bool) (hS : SameCountsTwoKnocksOn h) (i : Fin n) :
    ∃ j, patOf h j = rot2 (patOf h i) := by
  have hc := hS fun c => h (c + 2) i
  have hpos : 0 < (Finset.univ.filter fun j => (fun c => h (c + 2) j) = fun c => h (c + 2) i).card :=
    Finset.card_pos.2 ⟨i, by simp⟩
  rw [← hc] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine ⟨j, ?_⟩
  have e0 : h 0 j = h 2 i := congrFun hj 0
  have e1 : h 1 j = h 3 i := congrFun hj 1
  have e2 : h 2 j = h 0 i := congrFun hj 2
  have e3 : h 3 j = h 1 i := congrFun hj 3
  unfold patOf
  rw [e0, e1, e2, e3]
  generalize h 0 i = x0
  generalize h 1 i = x1
  generalize h 2 i = x2
  generalize h 3 i = x3
  revert x0 x1 x2 x3
  decide

theorem mem_sortedLists : ∀ (l : List ℕ) (lo : ℕ), l.Pairwise (· ≤ ·) →
    (∀ x ∈ l, lo ≤ x ∧ x < 16) → l ∈ sortedLists l.length lo
  | [], lo, _, _ => by simp [sortedLists]
  | x :: l, lo, hp, hb => by
    rw [List.length_cons, sortedLists, List.mem_flatMap]
    have hx := hb x List.mem_cons_self
    refine ⟨x, ?_, ?_⟩
    · rw [List.mem_range'_1]
      omega
    · rw [List.mem_map]
      refine ⟨l, mem_sortedLists l x (List.pairwise_cons.1 hp).2 ?_, rfl⟩
      intro y hy
      exact ⟨(List.pairwise_cons.1 hp).1 y hy, (hb y (List.mem_cons_of_mem _ hy)).2⟩

theorem eq_withTheFour (L : List ℕ) (hL : L.SortedLE) (h3 : 3 ∈ L) (h6 : 6 ∈ L) (h9 : 9 ∈ L)
    (h12 : 12 ∈ L) : L = withTheFour ((((L.erase 3).erase 6).erase 9).erase 12) := by
  have m6 : 6 ∈ L.erase 3 := (List.mem_erase_of_ne (by decide)).2 h6
  have m9 : 9 ∈ (L.erase 3).erase 6 :=
    (List.mem_erase_of_ne (by decide)).2 ((List.mem_erase_of_ne (by decide)).2 h9)
  have m12 : 12 ∈ ((L.erase 3).erase 6).erase 9 :=
    (List.mem_erase_of_ne (by decide)).2
      ((List.mem_erase_of_ne (by decide)).2 ((List.mem_erase_of_ne (by decide)).2 h12))
  have hperm : List.Perm L (3 :: 6 :: 9 :: 12 :: ((((L.erase 3).erase 6).erase 9).erase 12)) :=
    (List.perm_cons_erase h3).trans (((List.perm_cons_erase m6).trans
      (((List.perm_cons_erase m9).trans ((List.perm_cons_erase m12).cons 9)).cons 6)).cons 3)
  have hw := List.perm_insertionSort (· ≤ ·) (3 :: 6 :: 9 :: 12 :: ((((L.erase 3).erase 6).erase 9).erase 12))
  exact (hperm.trans hw.symm).eq_of_sortedLE hL List.sortedLE_insertionSort

theorem knock_search {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (hA : Halves w h)
    (hC : OneAtATime w h) (hs : ℕ → ℕ) (hhs : ∀ c : Fin 4, hs c.val = code (h c))
    (hhs1 : ∀ c : Fin 4, hs (c.val + 1) = code (h (c + 1))) (c : Fin 4) (F : ℕ)
    (h_next : ∀ fuel, F ≤ fuel → ∀ pts : List (ℕ × Bool × Option ℕ),
        (∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) →
        (if c.val = 3 then true
          else dfs n hs fuel (c.val + 1) (hs (c.val + 1)) [hs (c.val + 1)] pts) = true) :
    ∃ T, T + 1 ≤ 2 ^ n ∧ ∀ fuel, T + F < fuel → ∀ pts : List (ℕ × Bool × Option ℕ),
        (∀ pt ∈ pts, ∃ z a e, PointHolds w z a e ∧ pt = encodePt z a e) →
        dfs n hs fuel c.val (hs c.val) [hs c.val] pts = true := by
  obtain ⟨T, hTend, hTbefore, hTdist, hTflip, hTbound⟩ :=
    knock_chain w (inputAt (c + 1)) (h c) (h (c + 1)) (hA.2.1 c) (hC c)
  have hin : inputOf (c.val + 1) = inputAt (c + 1) := by fin_cases c <;> rfl
  refine ⟨T, hTbound, ?_⟩
  intro fuel hfuel pts hpts
  have key := dfs_knock w hs c.val (run w (inputAt (c + 1)) (h c)) T F
    (by rw [hTend, hhs1])
    (fun t ht heq => hTbefore t ht (code_injective (heq.trans (hhs1 c))))
    hTdist
    (fun t ht => by rw [hin]; exact hTflip t ht)
    h_next (T - 0) 0 rfl (Nat.zero_le _) fuel (by omega) [hs c.val]
    (by
      intro v hv
      rw [List.mem_singleton] at hv
      exact ⟨0, le_refl _, hv.trans (hhs c)⟩)
    pts hpts
  have e : code (run w (inputAt (c + 1)) (h c) 0) = hs c.val := (hhs c).symm
  rw [e] at key
  exact key

theorem rest_sublist (L : List ℕ) : List.Sublist ((((L.erase 3).erase 6).erase 9).erase 12) L :=
  (((List.erase_sublist).trans List.erase_sublist).trans List.erase_sublist).trans List.erase_sublist

theorem length_rest (L : List ℕ) (h3 : 3 ∈ L) (h6 : 6 ∈ L) (h9 : 9 ∈ L) (h12 : 12 ∈ L) :
    ((((L.erase 3).erase 6).erase 9).erase 12).length = L.length - 4 := by
  have m6 : 6 ∈ L.erase 3 := (List.mem_erase_of_ne (by decide)).2 h6
  have m9 : 9 ∈ (L.erase 3).erase 6 :=
    (List.mem_erase_of_ne (by decide)).2 ((List.mem_erase_of_ne (by decide)).2 h9)
  have m12 : 12 ∈ ((L.erase 3).erase 6).erase 9 :=
    (List.mem_erase_of_ne (by decide)).2
      ((List.mem_erase_of_ne (by decide)).2 ((List.mem_erase_of_ne (by decide)).2 h12))
  rw [List.length_erase_of_mem m12, List.length_erase_of_mem m9, List.length_erase_of_mem m6,
    List.length_erase_of_mem h3]
  omega

theorem search_finds {n : ℕ} (w : Net n) (h : Fin 4 → Fin n → Bool) (p q : Fin n)
    (hA : Halves w h) (hB : ReadByTwo h p q) (hQ : QuarterTurns h p q) (hC : OneAtATime w h)
    (hS : SameCountsTwoKnocksOn h) : search n = true := by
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
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (patOf h ∘ σ) :=
    ⟨_, Tuple.monotone_sort (patOf h)⟩
  have hA' := halves_relabel σ.symm w h hA
  have hC' := oneAtATime_relabel σ.symm w h hC
  simp only [Equiv.symm_symm] at hA' hC'
  have hsorted : (List.ofFn (patOf fun c => h c ∘ σ)).SortedLE := by
    rw [List.sortedLE_ofFn_iff]
    exact hσ
  have hperm : List.Perm (List.ofFn (patOf fun c => h c ∘ σ)) (List.ofFn (patOf h)) :=
    Equiv.Perm.ofFn_comp_perm σ (patOf h)
  have hmem : ∀ x, (∃ j, patOf h j = x) → x ∈ List.ofFn (patOf fun c => h c ∘ σ) := by
    intro x hx
    rw [hperm.mem_iff, List.mem_ofFn]
    exact hx
  obtain ⟨a3, a6, a9, a12⟩ := four
  obtain ⟨L, hLdef⟩ : ∃ L, L = List.ofFn (patOf fun c => h c ∘ σ) := ⟨_, rfl⟩
  rw [← hLdef] at hsorted hperm hmem
  have m3 := hmem 3 a3
  have m6 := hmem 6 a6
  have m9 := hmem 9 a9
  have m12 := hmem 12 a12
  have hL := eq_withTheFour L hsorted m3 m6 m9 m12
  have hrest : ((((L.erase 3).erase 6).erase 9).erase 12) ∈ sortedLists (n - 4) 0 := by
    have hlen := length_rest L m3 m6 m9 m12
    have hLlen : L.length = n := by rw [hLdef, List.length_ofFn]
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
  -- the four knocks
  obtain ⟨T3, b3, K3⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 3 0 (fun _ _ _ _ => rfl)
  obtain ⟨T2, b2, K2⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 2 (T3 + 1) (fun fuel hf pts hp => K3 fuel (by omega) pts hp)
  obtain ⟨T1, b1, K1⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 1 (T2 + T3 + 2)
    (fun fuel hf pts hp => K2 fuel (by omega) pts hp)
  obtain ⟨T0, b0, K0⟩ := knock_search (relabelNet σ.symm w) (fun c => h c ∘ σ) hA' hC'
    (fun c => stateOf L (c % 4)) g g1 0 (T1 + T2 + T3 + 3)
    (fun fuel hf pts hp => K1 fuel (by omega) pts hp)
  unfold search
  rw [List.any_eq_true]
  refine ⟨_, hrest, ?_⟩
  rw [← hL, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨hcounts, feasible_of_holds _ _ hgood, K0 (4 * 2 ^ n + 4) (by omega) _ hgood⟩

end APFSib.EightMarks
