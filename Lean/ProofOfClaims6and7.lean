/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofExperiments
import ProofOfClaim1
import ProofWords
import BornFromOneSymmetry
import MainBell

/-! Claims 6 and 7. The published experiments and those of the formal statement are translated into each other, so that the published theorem on Born's rule applies. -/

set_option autoImplicit false
open Matrix Complex Filter Topology
namespace Paper50.Bridge

open Minimal (everyExchange Trial Asked Through Alike KeepsTheTable shareOf RateOf atRing cross2)
open Simple (zs self Ms done)
variable {n m : ℕ}

theorem keeps_is (S : CoherentSum n) (c : ℕ) : KeepsTheTable (fun n => sw n) (ups S) c ↔ S.matrixᴴ * S.matrix = (c : ℂ) ^ 2 • 1 := by
  rw [sum_matrix, pow_two]; exact MainPaper.keeps_mat (ups S) c

theorem matrix_dns (S : List (List (Simple.Step n (n * n)))) : (dns S).matrix = Ms (sw n) S := by rw [sum_matrix, ups_dns]

theorem self_is (H : List (Simple.Bits n)) : (self H : ℝ) = sq (zs H) / 2 := by
  rw [Minimal.self_sum]; unfold sq; congr 1; exact Finset.sum_congr rfl fun r _ => normSq_eq_norm_sq _

theorem self_live (H : List (Simple.Bits n)) : self H ≠ 0 ↔ zs H ≠ 0 := by
  rw [not_iff_not]
  have : (self H : ℝ) = 0 ↔ zs H = 0 := by rw [self_is, div_eq_zero_iff, sq_zero]; simp
  rw [← this]; norm_cast

/-! ## From the published experiments to those of the formal statement -/

open Classical in
/-- one strip for each group: any strip of the group -/
noncomputable def rep {κ : Type} (γ : Fin n → κ) (r : Fin n) : Fin n := (⟨r, rfl⟩ : ∃ s, γ s = γ r).choose
theorem rep_spec {κ : Type} (γ : Fin n → κ) (r : Fin n) : γ (rep γ r) = γ r := (⟨r, rfl⟩ : ∃ s, γ s = γ r).choose_spec
theorem rep_eq {κ : Type} (γ : Fin n → κ) {r s : Fin n} (h : γ r = γ s) : rep γ r = rep γ s := by
  unfold rep; congr 1; funext t; rw [h]

/-- a published experiment, told in the formal statement, with the answer that each series of labels stands for -/
structure Image (T : Trial n) where
  e : Experiment n
  decode : (Fin e.questions → Fin n) → T.ι
  canon : (Fin e.questions → Fin n) → Prop

theorem kept_statement {S : List (List (Simple.Step n (n * n)))} {c : ℕ} (h : KeepsTheTable (fun n => sw n) S c) : (dns S).matrixᴴ * (dns S).matrix = (c : ℂ) ^ 2 • 1 := by
  rw [← ups_dns S] at h; exact (keeps_is _ _).1 h

noncomputable def image : ∀ {T : Trial n}, Asked (fun n => sw n) T → Image T
  | _, .start H live =>
    { e := { start := H, start_ne := (self_live H).1 live, questions := 0, does := fun _ _ => [[]], group := fun _ _ r => r, factor := fun _ => 1,
             reversible := fun _ _ => ⟨le_rfl, by rw [one_matrix]; simp⟩ }
      decode := fun _ => ()
      canon := fun _ => True }
  | _, @Asked.next _ _ _ _ a κ inst γ S c hc hS =>
    let A := image a
    { e := extend A.e (fun w => dns (S (A.decode w))) (fun w => rep (γ (A.decode w))) c fun w =>
        ⟨hc, kept_statement (hS (A.decode w))⟩
      decode := fun w => ⟨A.decode (Fin.init (α := fun _ => Fin n) w), γ _ (w (Fin.last A.e.questions))⟩
      canon := fun w => A.canon (Fin.init (α := fun _ => Fin n) w) ∧ rep (γ (A.decode (Fin.init (α := fun _ => Fin n) w))) (w (Fin.last A.e.questions)) = w (Fin.last A.e.questions) }

theorem image_left {T : Trial n} (a : Asked (fun n => sw n) T) :
    (∀ w, (image a).canon w → zs (T.left ((image a).decode w)) = (2 : ℂ) ^ (image a).e.questions • (image a).e.left _ w) ∧
    (∀ w, ¬ (image a).canon w → (image a).e.left _ w = 0) ∧
    (∀ w w', (image a).canon w → (image a).canon w' → (image a).decode w = (image a).decode w' → w = w') ∧
    ∀ t, zs (T.left t) ≠ 0 → ∃ w, (image a).canon w ∧ (image a).decode w = t := by
  classical
  induction a with
  | start H live =>
    exact ⟨fun w _ => by show zs H = (2 : ℂ) ^ 0 • amplitude H; rw [pow_zero, one_smul]; rfl, fun w h => absurd trivial h, fun w w' _ _ _ => Subsingleton.elim (α := Fin 0 → Fin n) _ _, fun t _ => ⟨fun k : Fin 0 => k.elim0, trivial, rfl⟩⟩
  | @next T a κ inst γ S c hc hS ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have L : ∀ (w : Fin ((image a).e.questions + 1) → Fin n) (r : Fin n), (image (.next a κ γ S c hc hS)).e.left ((image a).e.questions + 1) w r =
        if rep (γ ((image a).decode (Fin.init (α := fun _ => Fin n) w))) r = w (Fin.last _) then (Ms (sw n) (S ((image a).decode (Fin.init (α := fun _ => Fin n) w))) *ᵥ (image a).e.left _ (Fin.init (α := fun _ => Fin n) w)) r else 0 := fun w r => by
      rw [← matrix_dns]; exact extend_last (image a).e (fun w => dns (S ((image a).decode w))) (fun w => rep (γ ((image a).decode w))) c (fun w => ⟨hc, kept_statement (hS ((image a).decode w))⟩) w r
    have Z : ∀ (i : T.ι) (k : κ i) (r : Fin n), zs ((T.next (fun n => sw n) κ γ S).left ⟨i, k⟩) r = if γ i r = k then 2 * (Ms (sw n) (S i) *ᵥ zs (T.left i)) r else 0 := fun i k r => by
      show zs (Minimal.group (γ i) k (done (sw n) (S i) (T.left i))) r = _
      rw [Minimal.group_num, Simple.done_is]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (w : Fin ((image a).e.questions + 1) → Fin n) ⟨h1, h2⟩
      funext r
      show zs ((T.next (fun n => sw n) κ γ S).left ⟨(image a).decode (Fin.init (α := fun _ => Fin n) w), γ _ (w (Fin.last _))⟩) r = (2 : ℂ) ^ ((image a).e.questions + 1) * (image (.next a κ γ S c hc hS)).e.left ((image a).e.questions + 1) w r
      refine (Z _ _ _).trans (Eq.trans ?_ (congrArg (fun v : ℂ => (2 : ℂ) ^ ((image a).e.questions + 1) * v) (L w r).symm))
      rw [i1 _ h1]
      show _ = (2 : ℂ) ^ ((image a).e.questions + 1) * (if _ then _ else _)
      have e : (γ ((image a).decode (Fin.init (α := fun _ => Fin n) w)) r = γ _ (w (Fin.last _))) ↔ rep (γ ((image a).decode (Fin.init (α := fun _ => Fin n) w))) r = w (Fin.last _) :=
        ⟨fun q => (rep_eq _ q).trans h2, fun q => by rw [← q]; exact (rep_spec _ r).symm⟩
      by_cases q : rep (γ ((image a).decode (Fin.init (α := fun _ => Fin n) w))) r = w (Fin.last _)
      · rw [if_pos q, if_pos (e.2 q), mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
      · rw [if_neg q, if_neg fun h => q (e.1 h), mul_zero]
    · intro (w : Fin ((image a).e.questions + 1) → Fin n) h
      funext r
      refine (L w r).trans ?_
      by_cases h1 : (image a).canon (Fin.init (α := fun _ => Fin n) w)
      · refine if_neg fun q => h ⟨h1, ?_⟩
        rw [← q]; exact rep_eq _ (rep_spec _ _)
      · rw [i2 _ h1, mulVec_zero]; simp
    · rintro (w : Fin ((image a).e.questions + 1) → Fin n) (w' : Fin ((image a).e.questions + 1) → Fin n) ⟨h1, h2⟩ ⟨h1', h2'⟩ e
      have e1 : (image a).decode (Fin.init (α := fun _ => Fin n) w) = (image a).decode (Fin.init (α := fun _ => Fin n) w') := congrArg Sigma.fst e
      have e2 := i3 _ _ h1 h1' e1
      have e3 : γ ((image a).decode (Fin.init (α := fun _ => Fin n) w)) (w (Fin.last _)) = γ ((image a).decode (Fin.init (α := fun _ => Fin n) w)) (w' (Fin.last _)) := by
        have := (Sigma.mk.inj_iff.1 e).2
        rw [← e2] at this; exact eq_of_heq this
      refine funext fun l => Fin.lastCases ?_ (fun l => congrFun e2 l) l
      rw [← h2, ← h2', ← e2]; exact rep_eq _ e3
    · rintro ⟨i, k⟩ h
      have nz : ∃ r, γ i r = k := by
        by_contra q; push Not at q
        exact h (funext fun r => by rw [Z, if_neg (q r)]; rfl)
      have iz : zs (T.left i) ≠ 0 := fun q => h (funext fun r => by rw [Z, q, mulVec_zero]; simp)
      obtain ⟨r, rfl⟩ := nz
      obtain ⟨w, h1, rfl⟩ := i4 i iz
      refine ⟨Fin.snoc (α := fun _ => Fin n) w (rep (γ ((image a).decode w)) r), ⟨?_, ?_⟩, ?_⟩
      · rw [Fin.init_snoc]; exact h1
      · rw [Fin.init_snoc, Fin.snoc_last]; exact rep_eq _ (rep_spec _ _)
      · show (⟨(image a).decode (Fin.init (α := fun _ => Fin n) (Fin.snoc (α := fun _ => Fin n) w (rep (γ ((image a).decode w)) r))), γ _ ((Fin.snoc (α := fun _ => Fin n) w (rep (γ ((image a).decode w)) r) : Fin ((image a).e.questions + 1) → Fin n) (Fin.last _))⟩ : Σ i, κ i) = _
        have e : ∀ u : Fin (image a).e.questions → Fin n, u = w → (⟨(image a).decode u, γ ((image a).decode u) (rep (γ ((image a).decode w)) r)⟩ : Σ i, κ i) = ⟨(image a).decode w, γ ((image a).decode w) r⟩ := fun u hu => by subst hu; rw [rep_spec (γ ((image a).decode u))]
        rw [Fin.snoc_last]; exact e _ (Fin.init_snoc (α := fun _ => Fin n) _ _)

/-- an experiment that goes on from another, in the formal statement -/
theorem image_through {T' T : Trial n} {a' : Asked (fun n => sw n) T'} {a : Asked (fun n => sw n) T} {π : T'.ι → T.ι} (h : Through (fun n => sw n) a' a π) :
    ∃ le : (image a).e.questions ≤ (image a').e.questions, (∀ w, π ((image a').decode w) = (image a).decode fun l => w (Fin.castLE le l)) ∧
      ∀ w, (image a').e.left (image a).e.questions w = (image a).e.left _ w := by
  induction h with
  | here a => exact ⟨le_rfl, fun w => rfl, fun w => rfl⟩
  | @on T' T a' a π h κ inst γ S c hc hS ih =>
    obtain ⟨le, d, l⟩ := ih
    refine ⟨le.trans (Nat.le_succ _), fun w => ?_, fun w => ?_⟩
    · exact d (Fin.init (α := fun _ => Fin n) w)
    · rw [← l]; exact extend_before (image a').e (fun w => dns (S ((image a').decode w))) (fun w => rep (γ ((image a').decode w))) c (fun w => ⟨hc, kept_statement (hS ((image a').decode w))⟩) _ le w

/-! ## The symmetry of the formal statement gives the published one -/

/-- the outcomes of the published experiments, read off the series of the formal statement -/
noncomputable def old (comes : Series) {n : ℕ} {T : Trial n} (a : Asked (fun n => sw n) T) (j : ℕ) : T.ι := (image a).decode fun l => comes (image a).e j l

open Classical in
theorem old_far (comes : Series) {T' T : Trial n} {a' : Asked (fun n => sw n) T'} {a : Asked (fun n => sw n) T} {π : T'.ι → T.ι} (h : Through (fun n => sw n) a' a π) (i : T.ι) (N : ℕ) :
    Minimal.LongRun.soFar (fun j => π (old comes a' j)) i N = ∑ w with (image a).decode w = i, frequency (comes (image a').e) w N := by
  obtain ⟨le, d, -⟩ := image_through h
  unfold Minimal.LongRun.soFar frequency old
  rw [← Finset.sum_div, ← Nat.cast_sum]; congr 2
  simp only [d]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => fun l : Fin (image a).e.questions => comes (image a').e j l) (t := Finset.univ.filter fun w => (image a).decode w = i) fun j hj => by
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hj ⊢; exact hj.2]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  congr 1; ext j
  simp only [Finset.mem_filter, funext_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [← hw]; exact congrArg _ (funext h2)⟩, h2⟩

open Classical in
/-- all the labels of an answer but one come never -/
theorem old_one (comes : Series) (sym : Symmetric comes) {T' T : Trial n} {a' : Asked (fun n => sw n) T'} {a : Asked (fun n => sw n) T} {π : T'.ι → T.ι} (h : Through (fun n => sw n) a' a π) :
    (∀ w, (image a).canon w → Tendsto (fun N => Minimal.LongRun.soFar (fun j => π (old comes a' j)) ((image a).decode w) N - frequency (comes (image a').e) w N) atTop (𝓝 0)) ∧
    ∀ i, zs (T.left i) = 0 → Tendsto (Minimal.LongRun.soFar (fun j => π (old comes a' j)) i) atTop (𝓝 0) := by
  obtain ⟨le, -, l⟩ := image_through h
  obtain ⟨i1, i2, i3, -⟩ := image_left a
  have none : ∀ w, (image a).e.left _ w = 0 → Tendsto (frequency (comes (image a').e) w) atTop (𝓝 0) := fun w hw => nothing_left comes sym _ _ le w ((l w).trans hw)
  refine ⟨fun w hw => ?_, fun i hi => ?_⟩
  · have e : (fun N => Minimal.LongRun.soFar (fun j => π (old comes a' j)) ((image a).decode w) N - frequency (comes (image a').e) w N) =
        fun N => ∑ v ∈ (Finset.univ.filter fun v => (image a).decode v = (image a).decode w).erase w, frequency (comes (image a').e) v N := funext fun N => by
      rw [old_far comes h, ← Finset.add_sum_erase _ _ (show w ∈ Finset.univ.filter fun v => (image a).decode v = (image a).decode w by simp)]; ring
    rw [e, show (0 : ℝ) = ∑ v ∈ (Finset.univ.filter fun v => (image a).decode v = (image a).decode w).erase w, 0 by simp]
    refine tendsto_finsetSum _ fun v hv => none v (i2 v fun cv => ?_)
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact hv.1 (i3 _ _ cv hw hv.2)
  · have e : Minimal.LongRun.soFar (fun j => π (old comes a' j)) i = fun N => ∑ v with (image a).decode v = i, frequency (comes (image a').e) v N := funext fun N => old_far comes h i N
    rw [e, show (0 : ℝ) = ∑ v with (image a).decode v = i, 0 by simp]
    refine tendsto_finsetSum _ fun v hv => none v ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases cv : (image a).canon v
    · have := i1 v cv
      rw [hv, hi] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ two_ne_zero)
    · exact i2 v cv

theorem equally_often (comes : Series) (sym : Symmetric comes) : Minimal.OneSymmetry.EquallyOften (fun n => sw n) (fun a j => old comes a j) := by
  classical
  intro n m T' T U' U a' a b' b π π' β ha hb al i
  obtain ⟨e, c, d, he, hc, hd, al⟩ := al
  have c0 : (c : ℂ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have num : ∀ i r, (c : ℂ) * zs (U.left (β i)) (e r) = d * zs (T.left i) r := fun i r => by
    have := Minimal.both_read c d _ _ ((al i).1 r); rwa [Minimal.atRing_num, Minimal.atRing_num] at this
  have none : ∀ i t, (∀ r, t ≠ e r) → zs (U.left (β i)) t = 0 := fun i t ht => by
    have := Minimal.both_read 1 0 (atRing t (U.left (β i))) [] fun E => by rw [(al i).2 t ht E]; simp
    rw [Minimal.atRing_num] at this; simpa using this
  have zero : ∀ i, zs (T.left i) = 0 ↔ zs (U.left (β i)) = 0 := fun i => by
    constructor
    · intro h; funext t
      by_cases q : ∃ r, t = e r
      · obtain ⟨r, rfl⟩ := q
        have := num i r; rw [h] at this; simpa [c0] using this
      · push Not at q; exact none i t q
    · intro h; funext r
      have := num i r; rw [h] at this; simpa [d0] using this.symm
  obtain ⟨p1, p2⟩ := old_one comes sym ha
  obtain ⟨q1, q2⟩ := old_one comes sym hb
  by_cases z0 : zs (T.left i) = 0
  · have := (p2 i z0).sub (q2 (β i) ((zero i).1 z0)); rwa [sub_zero] at this
  obtain ⟨le, -, l⟩ := image_through ha
  obtain ⟨le', -, l'⟩ := image_through hb
  obtain ⟨i1, i2, i3, i4⟩ := image_left a
  obtain ⟨j1, j2, j3, j4⟩ := image_left b
  obtain ⟨w, cw, dw⟩ := i4 i z0
  obtain ⟨v, cv, dv⟩ := j4 (β i) fun h => z0 ((zero i).2 h)
  obtain ⟨out, ho⟩ := matching (fun w v => (image a).canon w ∧ (image b).canon v ∧ (image b).decode v = β ((image a).decode w)) (fun w v v' h h' => j3 v v' h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm))
    (fun w w' v h h' => i3 w w' h.1 h'.1 (β.injective (h.2.2.symm.trans h'.2.2)))
  obtain ⟨strip, hs⟩ := matching (fun (r : Fin n) (t : Fin m) => t = e r) (fun _ _ _ h h' => h.trans h'.symm) (fun _ _ _ h h' => he (h.symm.trans h'))
  have two : ∀ k : ℕ, (2 : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  have key := sym (image a').e (image b').e _ _ le le' out ⟨fun w hw => ?_, fun v hv => ?_, strip, (d * 2 ^ (image a).e.questions : ℝ) / (c * 2 ^ (image b).e.questions), by
      have : (0 : ℝ) < c := by exact_mod_cast hc
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity, fun w v hwv => ?_⟩ w v ((ho w v).2 ⟨cw, cv, by rw [dv, dw]⟩)
  · have := ((p1 w cw).sub (q1 v cv)).add key
    rw [dw, dv] at this
    simp only [sub_zero, add_zero] at this
    refine this.congr fun N => by ring
  · rw [l]
    by_contra q
    have cw : (image a).canon w := by by_contra h; exact q (i2 w h)
    have zw : zs (T.left ((image a).decode w)) ≠ 0 := by rw [i1 w cw]; exact smul_ne_zero (two _) q
    obtain ⟨v, cv, dv⟩ := j4 (β ((image a).decode w)) fun h => zw ((zero _).2 h)
    have := (ho w v).2 ⟨cw, cv, dv⟩
    rw [hw] at this; simp at this
  · rw [l']
    by_contra q
    have cv : (image b).canon v := by by_contra h; exact q (j2 v h)
    have zv : zs (U.left ((image b).decode v)) ≠ 0 := by rw [j1 v cv]; exact smul_ne_zero (two _) q
    obtain ⟨w, cw, dw⟩ := i4 (β.symm ((image b).decode v)) fun h => zv (by have := (zero _).1 h; rwa [Equiv.apply_symm_apply] at this)
    have := out.mem_iff_mem.2 ((ho w v).2 ⟨cw, cv, by rw [dw, Equiv.apply_symm_apply]⟩)
    rw [hv] at this; simp at this
  · obtain ⟨cw, cv, dv⟩ := (ho w v).1 hwv
    rw [l, l']
    have zw := i1 w cw; have zv := j1 v cv
    rw [dv] at zv
    refine ⟨fun r s hs' => ?_, fun r hr => ?_, fun s hs' => ?_⟩
    · obtain rfl := (hs r s).1 hs'
      have := num ((image a).decode w) r
      rw [zw, zv] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero c0 (two _))]; linear_combination this
    · have := (hs r (e r)).2 rfl
      rw [hr] at this; simp at this
    · have : ∀ r, s ≠ e r := fun r h => by
        have := strip.mem_iff_mem.2 ((hs r s).2 h)
        rw [hs'] at this; simp at this
      have := none ((image a).decode w) s this
      rw [zv] at this
      exact (mul_eq_zero.1 this).resolve_left (two _)

/-! ## From the experiments of the formal statement to the published ones -/

theorem published (x : Experiment n) (k : ℕ) : ∃ (T : Trial n) (_ : Asked (fun n => sw n) T) (enc : T.ι ≃ (Fin k → Fin n)), ∀ t, zs (T.left t) = (2 : ℂ) ^ k • x.left k (enc t) := by
  classical
  induction k with
  | zero => exact ⟨_, .start x.start ((self_live _).2 x.start_ne), ⟨fun _ k => k.elim0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩, fun t => by
      show zs x.start = (2 : ℂ) ^ 0 • amplitude x.start; rw [pow_zero, one_smul]; rfl⟩
  | succ k ih =>
    obtain ⟨T, a, enc, h⟩ := ih
    refine ⟨_, .next a (fun _ => Fin n) (fun t => x.group k (enc t)) (fun t => ups (x.does k (enc t))) (x.factor k) (x.reversible k (fun _ => (some_strip x).some)).1 (fun t => (keeps_is _ _).2 (x.reversible k (enc t)).2),
      (Equiv.sigmaEquivProd T.ι (Fin n)).trans ((enc.prodCongr (Equiv.refl _)).trans ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin n))), ?_⟩
    rintro ⟨t, g⟩
    funext r
    show zs (Minimal.group (x.group k (enc t)) g (done (sw n) (ups (x.does k (enc t))) (T.left t))) r = (2 : ℂ) ^ (k + 1) * x.left (k + 1) (Fin.snoc (α := fun _ => Fin n) (enc t) g) r
    rw [Minimal.group_num, Simple.done_is, h, ← sum_matrix]
    show _ = (2 : ℂ) ^ (k + 1) * (if x.group k (Fin.init (Fin.snoc (α := fun _ => Fin n) (enc t) g)) r = (Fin.snoc (α := fun _ => Fin n) (enc t) g : Fin (k + 1) → Fin n) (Fin.last k) then ((x.does k (Fin.init (Fin.snoc (α := fun _ => Fin n) (enc t) g))).matrix *ᵥ x.left k (Fin.init (Fin.snoc (α := fun _ => Fin n) (enc t) g))) r else 0)
    rw [Fin.init_snoc, Fin.snoc_last]
    split_ifs
    · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp

theorem share_published (x : Experiment n) (k : ℕ) {T : Trial n} (enc : T.ι ≃ (Fin k → Fin n)) (h : ∀ t, zs (T.left t) = (2 : ℂ) ^ k • x.left k (enc t)) (t : T.ι) :
    shareOf T t = sq (x.left k (enc t)) / total x k := by
  have s : ∀ t, (self (T.left t) : ℝ) = (4 : ℝ) ^ k / 2 * sq (x.left k (enc t)) := fun t => by
    rw [self_is, h]; unfold sq
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, mul_pow]
    rw [show ‖(2 : ℂ)‖ = 2 by simp, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
  unfold shareOf total
  rw [s, Finset.sum_congr rfl fun j _ => s j, ← Finset.mul_sum, Equiv.sum_comp enc fun w => sq (x.left k w), mul_div_mul_left _ _ (by positivity)]

/-- **the symmetry gives Born's rule** -/
theorem symmetric_born (comes : Series) (sym : Symmetric comes) : Born comes := by
  classical
  intro n x w
  show Tendsto _ atTop (𝓝 (sq (x.left _ w) / total x _))
  by_cases z0 : x.left _ w = 0
  · rw [z0, sq_zero.2 rfl, zero_div]; exact nothing_left comes sym x _ le_rfl w z0
  obtain ⟨T, a, enc, h⟩ := published x x.questions
  obtain ⟨i1, i2, i3, i4⟩ := image_left a
  have two : ∀ k : ℕ, (2 : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  obtain ⟨v, cv, dv⟩ := i4 (enc.symm w) (by rw [h, Equiv.apply_symm_apply]; exact smul_ne_zero (two _) z0)
  obtain ⟨out, ho⟩ := matching (fun w v => (image a).canon v ∧ enc ((image a).decode v) = w) (fun w v v' h h' => i3 v v' h.1 h'.1 (enc.injective (h.2.trans h'.2.symm))) (fun w w' v h h' => h.2.symm.trans h'.2)
  have key := sym x (image a).e _ _ le_rfl le_rfl out ⟨fun w hw => ?_, fun v hv => ?_, PEquiv.refl _, (2 ^ x.questions : ℝ) / 2 ^ (image a).e.questions, by positivity, fun w v hwv => ⟨fun r s hs => ?_, fun r hr => by simp at hr, fun s hs => by simp at hs⟩⟩
    w v ((ho w v).2 ⟨cv, by rw [dv, Equiv.apply_symm_apply]⟩)
  · have one := (old_one comes sym (Through.here a)).1 v cv
    have rate : Tendsto (Minimal.LongRun.soFar (fun j => old comes a j) (enc.symm w)) atTop (𝓝 (shareOf T (enc.symm w))) :=
      (Minimal.OneSymmetry.born (fun n => Minimal.every_exchange_joins n) (fun a j => old comes a j) (equally_often comes sym) a (enc.symm w)).congr fun N => by unfold Minimal.LongRun.soFar; congr!
    rw [share_published x _ enc h, Equiv.apply_symm_apply] at rate
    rw [dv] at one
    have := (key.sub one).add rate
    simp only [sub_zero, zero_add] at this
    refine this.congr fun N => ?_
    show frequency (comes x) w N - frequency (comes (image a).e) v N - (Minimal.LongRun.soFar (fun j => old comes a j) (enc.symm w) N - frequency (comes (image a).e) v N) + _ = _
    ring
  · by_contra q
    obtain ⟨v, cv, dv⟩ := i4 (enc.symm w) (by rw [h, Equiv.apply_symm_apply]; exact smul_ne_zero (two _) q)
    have := (ho w v).2 ⟨cv, by rw [dv, Equiv.apply_symm_apply]⟩
    rw [hw] at this; simp at this
  · refine i2 v fun cv => ?_
    have := out.mem_iff_mem.2 ((ho _ v).2 ⟨cv, rfl⟩)
    rw [hv] at this; simp at this
  · obtain ⟨cv, rfl⟩ := (ho w v).1 hwv
    obtain rfl : r = s := by simpa using hs
    have := congrFun ((i1 v cv).symm.trans (h _)) r
    simp only [Pi.smul_apply, smul_eq_mul] at this
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (two _)]; linear_combination this

/-! ## There is a series -/

theorem some_born : ∃ comes : Series, Born comes := by
  classical
  obtain ⟨oc, ho⟩ := Minimal.OneSymmetry.it_can_be_had (σ := fun n => sw n)
  have b : Minimal.OneSymmetry.Born (fun n => sw n) oc := Minimal.OneSymmetry.born (fun n => Minimal.every_exchange_joins n) oc ho
  choose T a enc h using fun {n : ℕ} (x : Experiment n) => published x x.questions
  refine ⟨fun x j k => if l : k < x.questions then enc x (oc (a x) j) ⟨k, l⟩ else (some_strip x).some, fun {n} x w => ?_⟩
  show Tendsto _ atTop (𝓝 (sq (x.left _ w) / total x _))
  have := b (a x) ((enc x).symm w)
  unfold RateOf at this
  rw [share_published x _ (enc x) (h x), Equiv.apply_symm_apply] at this
  refine this.congr fun N => ?_
  unfold frequency
  congr 2
  refine congrArg _ (Finset.filter_congr fun j _ => ?_)
  rw [Equiv.eq_symm_apply, funext_iff]
  exact forall_congr' fun l => by simp only [l.isLt, dif_pos]

theorem claim6 : Claim6_born :=
  ⟨fun comes => ⟨symmetric_born comes, born_symmetric comes⟩, some_born.imp fun comes h => born_symmetric comes h⟩

/-! ## A series without Born's rule -/

/-- one strip in two: a superposition of two strips that leaves the same amplitude with each -/
theorem two_equal : ∃ x : Experiment 2, x.questions = 1 ∧ x.left 1 (fun _ => 0) ≠ 0 ∧ x.left 1 (fun _ => 1) ≠ 0 := by
  have am : amplitude ([fun _ => (true, true)] : Superposition 2) = fun _ => z (true, true) := by simp [amplitude]
  have ne : z (true, true) ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this
  refine ⟨⟨[fun _ => (true, true)], fun h => ne (by rw [am] at h; exact congrFun h 0), 1, fun _ _ => [[]], fun _ _ r => r, fun _ => 1, fun _ _ => ⟨le_rfl, by rw [one_matrix]; simp⟩⟩, rfl, fun h => ?_, fun h => ?_⟩
  · have := congrFun h 0
    simp only [Experiment.left, one_matrix, one_mulVec, am, if_true] at this; exact ne this
  · have := congrFun h 1
    simp only [Experiment.left, one_matrix, one_mulVec, am, if_true] at this; exact ne this

theorem without_born : ∃ comes : Series, (∀ {n : ℕ} (a : Experiment n) (j : ℕ), a.left a.questions (fun k => comes a j k) ≠ 0) ∧ ¬ Born comes := by
  classical
  have some : ∀ {n : ℕ} (x : Experiment n), ∃ w : Fin x.questions → Fin n, x.left _ w ≠ 0 := fun x => by
    by_contra h; push Not at h
    exact (total_pos x x.questions).ne' (Finset.sum_eq_zero fun w _ => sq_zero.2 (h w))
  choose w hw using @some
  refine ⟨fun x _ k => if l : k < x.questions then w x ⟨k, l⟩ else (some_strip x).some, fun x j => ?_, fun b => ?_⟩
  · convert hw x using 2 with l
    simp
  obtain ⟨x, q, h0, h1⟩ := two_equal
  -- one of the two never comes, and its weight is not zero
  have : ∃ v : Fin x.questions → Fin 2, x.left _ v ≠ 0 ∧ v ≠ w x := by
    have lab : ∀ g : Fin 2, x.left 1 (fun _ => g) ≠ 0 → x.left x.questions (fun _ => g) ≠ 0 := fun g h => by rw [q]; exact h
    by_cases e : (fun _ => 0) = w x
    · refine ⟨fun _ => 1, lab 1 h1, fun h => ?_⟩
      have := congrFun (e.trans h.symm) ⟨0, by omega⟩; simp at this
    · exact ⟨fun _ => 0, lab 0 h0, e⟩
  obtain ⟨v, v0, vw⟩ := this
  have lim := b x v
  have zero : frequency (fun _ k => if l : k < x.questions then w x ⟨k, l⟩ else (some_strip x).some) v = fun _ => (0 : ℝ) := by
    funext N; unfold frequency
    rw [Finset.filter_eq_empty_iff.2]
    · simp
    · intro j _ h
      exact vw (funext fun l => by have := h l; simp only [l.isLt, dif_pos] at this; exact this.symm)
  have lim' := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ))) (by rw [← zero]; exact lim)
  have p : 0 < sq (x.left _ v) := lt_of_le_of_ne (sq_nonneg _) fun h => v0 (sq_zero.1 h.symm)
  exact (div_pos p (total_pos x _)).ne lim'

theorem claim7 : Claim7_left_open :=
  ⟨ready_is_possible, fun _ c h k rest => pointer c h k rest, fun _ c h s => any_series c h s, without_born⟩

end Paper50.Bridge
