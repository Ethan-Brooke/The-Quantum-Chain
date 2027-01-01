/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneDevice
import TryAfterTry
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
**Two ways of counting words of answers agree** (`two_ways_of_counting`).
A series of answers is given. A word of `k` answers can be counted from every place in the series. Or the series is cut into groups of `k`, beginning at any place, and it is counted how many groups are the word.
If every word comes as often as its shares, multiplied, by the one way of counting, it does so by the other. Nothing is granted of the groups beforehand, not even that their frequencies settle.
One way round is plain: all the groups from the first `k` places together are all the places (`pool`). The other way takes the spread. Count a word at `m` places that lie apart. What is counted at two such places has nothing in common (`split`), so the square of the difference grows only as `m` (`spread`), and the groups from one place have at most a fixed part of it (`sampleBound`, `shrink`).
-/
set_option autoImplicit false
noncomputable section

namespace Minimal.Stages.Own.Counting
open Filter Topology Minimal.Stages.Own.OneDevice

/-! ## 1. Words, counted from every place -/

section
variable {α : Type*} [Fintype α] [DecidableEq α] (x : ℕ → α)

def fits : List α → ℕ → ℝ
  | [], _ => 1
  | a::w, i => if x i = a then fits w (i+1) else 0

def total (w : List α) (n : ℕ) := ∑ i ∈ Finset.range n, fits x w i

def Sliding (p : List α → ℝ) := ∀ w,
    Tendsto (fun n : ℕ => total x w n / n) atTop (𝓝 (p w))

omit [Fintype α] in
theorem limits (w : List α) (i : ℕ) :
    0 ≤ fits x w i ∧ fits x w i ≤ 1 := by
  induction w generalizing i with
  | nil => simp [fits]
  | cons a w ih =>
    rw [fits]
    split
    · exact ih _
    · norm_num

theorem fitFirst (w : List α) (i : ℕ) :
    ∑ b, fits x (b::w) i = fits x w (i+1) := by
  simp [fits]

theorem fitLast (w : List α) (i : ℕ) :
    ∑ b, fits x (w ++ [b]) i = fits x w i := by
  induction w generalizing i with
  | nil => simp [fits]
  | cons a w ih =>
    by_cases e : x i = a <;> simp [fits,e,ih]

theorem firstCount (w : List α) (n : ℕ) :
    ∑ b, total x (b::w) n = total x w n + fits x w n - fits x w 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,Finset.sum_range_succ,Finset.sum_add_distrib,fitFirst] at ih ⊢
    rw [ih]
    ring

theorem lastCount (w : List α) (n : ℕ) :
    ∑ b, total x (w ++ [b]) n = total x w n := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => fitLast x w i

theorem fromWindows {p : List α → ℝ} (s : Sliding x p) : Series p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    apply ge_of_tendsto' (s w)
    exact fun _ => div_nonneg (Finset.sum_nonneg fun i _ => (limits x w i).1)
      (by positivity)
  · refine tendsto_nhds_unique (s []) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    simp [total,fits,ne_of_gt h]
  · intro w
    have z : Tendsto (fun n : ℕ => fits x w n / n) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact Eventually.of_forall fun n => div_nonneg (limits x w n).1 (by positivity)
      exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
        (limits x w n).2 (by positivity)
    have t := ((s w).add z).sub
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (fits x w 0))
    rw [mul_zero,add_zero,sub_zero] at t
    have k := tendsto_finsetSum Finset.univ (fun b _ => s (b::w))
    refine tendsto_nhds_unique k (t.congr' ?_)
    filter_upwards with n
    rw [← Finset.sum_div,firstCount,sub_div,add_div,mul_one_div]
  · intro w
    have k := tendsto_finsetSum Finset.univ (fun b _ => s (w ++ [b]))
    refine tendsto_nhds_unique k ((s w).congr' ?_)
    filter_upwards with n
    rw [← Finset.sum_div,lastCount]
end

/-! ## 2. Means -/

section
def avg (f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, f i) / n

def Has (f : ℕ → ℝ) (c : ℝ) := Tendsto (avg f) atTop (𝓝 c)

variable {f g : ℕ → ℝ} {c e : ℝ}

theorem constant (a : ℝ) : Has (fun _ => a) a := by
  unfold Has
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [avg,ne_of_gt hn]

theorem Has.plus (h : Has f c) (k : Has g e) :
    Has (fun i => f i + g i) (c+e) := by
  unfold Has at *
  exact (h.add k).congr fun n => by simp [avg,Finset.sum_add_distrib,add_div]

theorem Has.minus (h : Has f c) (k : Has g e) :
    Has (fun i => f i - g i) (c-e) := by
  unfold Has at *
  exact (h.sub k).congr fun n => by simp [avg,Finset.sum_sub_distrib,sub_div]

theorem Has.times (h : Has f c) (a : ℝ) :
    Has (fun i => f i * a) (c*a) := by
  unfold Has at *
  exact (h.mul_const a).congr fun n => by simp [avg,← Finset.sum_mul,div_mul_eq_mul_div]

theorem collected {β : Type*} (t : Finset β) (v : β → ℕ → ℝ) (p : β → ℝ)
    (h : ∀ a ∈ t, Has (v a) (p a)) :
    Has (fun i => ∑ a ∈ t, v a i) (∑ a ∈ t, p a) := by
  unfold Has at *
  refine (tendsto_finsetSum t h).congr ?_
  intro n
  simp only [avg,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem vanishes (b : ∀ i, |f i| ≤ 1) :
    Tendsto (fun n : ℕ => f n / n) atTop (𝓝 0) := by
  have a := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have z := a.neg
  rw [neg_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z a
  · refine Eventually.of_forall fun n => ?_
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (abs_le.mp (b n)).1 (by positivity)
  exact Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (abs_le.mp (b n)).2 (by positivity)

/-- Dropping a fixed prefix has vanishing effect even without convergence. -/
theorem trim (b : ∀ i, |f i| ≤ 1) (s : ℕ) :
    Tendsto (fun n => avg (fun i => f (i+s)) n - avg f n) atTop (𝓝 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have t := (vanishes (f := fun i => f (i+s)) fun i => b _).sub
      (vanishes (f := fun _ => f s) fun _ => b _)
    have u := t.add ih
    rw [sub_zero,zero_add] at u
    refine u.congr fun n => ?_
    have a := Finset.sum_range_succ' (fun i => f (i+s)) n
    rw [Finset.sum_range_succ] at a
    simp only [zero_add] at a
    have d : ∀ i, i + s.succ = i + 1 + s := fun i => by omega
    simp only [avg,d]
    rw [show (∑ i ∈ Finset.range n, f (i+1+s)) =
      (∑ i ∈ Finset.range n, f (i+s)) + f (n+s) - f s by linarith]
    ring

theorem Has.later (h : Has f c) (b : ∀ i, |f i| ≤ 1) (s : ℕ) :
    Has (fun i => f (i+s)) c := by
  unfold Has at *
  simpa only [zero_add,sub_add_cancel] using (trim b s).add h
end

/-! ## 3. Every so many places -/

section
def takeEvery (f : ℕ → ℝ) (s d i : ℕ) := f (s+d*i)

/-- A finite mean square dominates the square of the mean. -/
theorem square (f : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    avg f n ^ 2 ≤ avg (fun i => f i ^ 2) n := by
  let a := avg f n
  have pos : (0:ℝ) < n := by positivity
  have e : (∑ i ∈ Finset.range n, f i) = a * n := by
    unfold a avg
    exact (div_mul_cancel₀ _ pos.ne').symm
  have u : 0 ≤ ∑ i ∈ Finset.range n, (f i ^ 2 - f i * (2*a) + a^2) := by
    refine Finset.sum_nonneg fun i _ => ?_
    nlinarith [sq_nonneg (f i - a)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,e,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul] at u
  change a^2 ≤ (∑ i ∈ Finset.range n, f i ^ 2) / (n:ℝ)
  exact (le_div_iff₀ pos).mpr (by linarith)

/-- Nonnegative costs on the sampled sites cost no more than the whole interval. -/
theorem sampleBound (f : ℕ → ℝ) (s d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    avg (takeEvery f s d) n ^ 2 ≤
      ((s+d:ℕ):ℝ) * avg (fun i => f i ^ 2) ((s+d)*n) := by
  let q := fun i => s+d*i
  have z : Set.InjOn q ↑(Finset.range n) := by
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel eq)
  have l : (Finset.range n).image q ⊆ Finset.range ((s+d)*n) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range, Nat.add_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.le_mul_of_pos_right s hn)
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) hd)
  refine le_trans (square _ n hn) ?_
  unfold avg takeEvery
  rw [show (∑ i ∈ Finset.range n, f (s+d*i)^2) =
    ∑ j ∈ (Finset.range n).image q, f j ^ 2 by rw [Finset.sum_image z]]
  rw [Nat.cast_mul,← div_div,← mul_div_assoc,mul_div_cancel₀ _ (by positivity : ((s+d:ℕ):ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg l fun i _ _ => sq_nonneg (f i)) (by positivity)
end

/-! ## 4. What is counted at places that lie apart -/

section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {x : ℕ → α} {p : List α → ℝ}

def Products (p : List α → ℝ) := ∀ w, p w = (w.map fun a => p [a]).prod

omit [Fintype α] in
theorem indicator (x : ℕ → α) (w : List α) (i : ℕ) :
    fits x w i ^ 2 = fits x w i := by
  induction w generalizing i with
  | nil => simp [fits]
  | cons a w ih => by_cases e : x i = a <;> simp [fits,e,ih]

omit [Fintype α] in
theorem concat (x : ℕ → α) (w v : List α) (i : ℕ) :
    fits x w i * fits x v (i+w.length) = fits x (w++v) i := by
  induction w generalizing i with
  | nil => simp [fits]
  | cons a w ih =>
    by_cases e : x i = a
    · simp only [fits,e,if_true,List.cons_append,List.length_cons]
      rw [show i+(w.length+1)=i+1+w.length by omega,ih]
    · simp [fits,e]

/-- Leave any finite gap unobserved by summing over its letters. -/
theorem separated (h : Sliding x p) (b : Products p) (w v : List α) (r : ℕ) :
    Has (fun i => fits x w i * fits x v (i+w.length+r)) (p w*p v) := by
  induction r generalizing v with
  | zero =>
    simp only [Nat.add_zero,concat]
    have e : p (w++v) = p w * p v := by
      rw [b (w++v),b w,b v,List.map_append,List.prod_append]
    rw [← e]
    exact h _
  | succ r ih =>
    have t := collected Finset.univ
      (fun a i => fits x w i * fits x (a::v) (i+w.length+r))
      (fun a => p w*p (a::v)) (fun a _ => ih (a::v))
    simp only [← Finset.mul_sum,fitFirst,(fromWindows x h).first] at t
    exact t

def dev (x : ℕ → α) (p : List α → ℝ) (w : List α) (i : ℕ) := fits x w i - p w

omit [Fintype α] in
theorem bounded (x : ℕ → α) (w : List α) (i : ℕ) : |fits x w i| ≤ 1 := by
  rw [abs_of_nonneg (limits x w i).1]
  exact (limits x w i).2

theorem share (h : Sliding x p) (w : List α) : 0 ≤ p w ∧ p w ≤ 1 := by
  refine ⟨(fromWindows x h).nonneg w, le_of_tendsto (h w) ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun i _ => (limits x w i).2
    _ = _ := by simp

theorem unit (h : Sliding x p) (w : List α) (i : ℕ) : |dev x p w i| ≤ 1 := by
  obtain ⟨u,v⟩ := share h w
  obtain ⟨a,b⟩ := limits x w i
  unfold dev
  rw [abs_le]
  constructor <;> linarith

theorem split (h : Sliding x p) (b : Products p) (w : List α) (a c : ℕ)
    (e : a + w.length ≤ c) :
    Has (fun i => dev x p w (i+a) * dev x p w (i+c)) 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  have t := (separated h b w w r).later (fun i => by
    rw [abs_mul]
    exact mul_le_one₀ (bounded x w i) (abs_nonneg _) (bounded x w _)) a
  have z : Has (fits x w) (p w) := h w
  have y := ((t.minus ((z.later (bounded x w) a).times (p w))).minus
    ((z.later (bounded x w) (a+w.length+r)).times (p w))).plus (constant (p w*p w))
  simp only [Nat.add_assoc] at y
  simp only [Nat.add_assoc,dev]
  convert y using 1
  · funext i
    ring
  · ring

omit [Fintype α] in
theorem diagonal (h : Sliding x p) (w : List α) (a : ℕ) :
    Has (fun i => dev x p w (i+a)^2) (p w - p w ^ 2) := by
  have z : Has (fits x w) (p w) := h w
  have y := ((z.later (bounded x w) a).times (1-2*p w)).plus (constant (p w^2))
  convert y using 1
  · funext i
    unfold dev
    rw [sub_sq,indicator]
    ring
  · ring

def block (f : ℕ → ℝ) (d m i : ℕ) := ∑ j ∈ Finset.range m, f (i+d*j)

/-- Exact sum of variances. The separation is between copies of the word. -/
theorem spread (h : Sliding x p) (b : Products p) (w : List α) {d : ℕ}
    (hd : w.length ≤ d) (m : ℕ) :
    Has (fun i => block (dev x p w) d m i ^ 2) (m*(p w - p w ^ 2)) := by
  induction m with
  | zero => simpa [block] using constant 0
  | succ m ih =>
    have t := collected (Finset.range m)
      (fun j i => dev x p w (i+d*j) * dev x p w (i+d*m)) (fun _ => 0)
      (fun j hj => split h b w (d*j) (d*m) (by
        have l := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
        rw [Nat.mul_succ] at l
        omega))
    simp only [← Finset.sum_mul,Finset.sum_const_zero] at t
    have u := (ih.plus (t.times 2)).plus (diagonal h w (d*m))
    convert u using 1
    · funext i
      simp only [block,Finset.sum_range_succ]
      ring
    · push_cast
      ring
end

/-! ## 5. The groups from one place -/

section
/-- A fixed number of translated copies changes the sample sum only at its ends. -/
theorem endEffects {f : ℕ → ℝ} (b : ∀ i, |f i| ≤ 1) (s d k m : ℕ) :
    Tendsto (fun n => avg (takeEvery (block f (d*k) m) s d) n -
      m * avg (takeEvery f s d) n) atTop (𝓝 0) := by
  have t := tendsto_finsetSum (Finset.range m) (fun j _ =>
    trim (f := takeEvery f s d) (fun i => b _) (k*j))
  simp only [Finset.sum_const_zero] at t
  refine t.congr fun n => ?_
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  congr 1
  unfold avg takeEvery block
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc]

theorem growing {d : ℕ} (h : 0 < d) :
    Tendsto (fun n : ℕ => d*n) atTop atTop := by
  apply tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i h)
  exact tendsto_id

theorem shrink {f : ℕ → ℝ} (b : ∀ i, |f i| ≤ 1) (s d k : ℕ)
    (hd : 0 < d) (v : ℝ) (hv : v ≤ 1)
    (law : ∀ m : ℕ, Has (fun i => block f (d*k) m i ^ 2) (m*v)) :
    Has (takeEvery f s d) 0 := by
  let L := s+d
  have hL : 0 < L := by unfold L; omega
  unfold Has
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (4*(L:ℝ)/ε^2)
  have ml : 0 < (m:ℝ) := lt_trans (by positivity) hm
  let a := (m:ℝ)*ε/2
  have ha : 0 < a := by unfold a; positivity
  have upper : (L:ℝ)*(m*v) < a^2 := by
    have e := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hm
    have r := mul_lt_mul_of_pos_left e ml
    have u := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (L:ℝ)*m)
    unfold a
    linarith
  have t : Has (fun i => block f (d*k) m i ^ 2) (m*v) := law m
  unfold Has at t
  have h := (t.comp (growing hL)).const_mul (L:ℝ)
  have h' := Metric.tendsto_nhds.mp (endEffects b s d k m) a ha
  filter_upwards [h.eventually (gt_mem_nhds upper),h',eventually_gt_atTop (0:ℕ)]
    with n h1 h2 hn
  have r : avg (takeEvery (block f (d*k) m) s d) n ^ 2 < a^2 :=
    lt_of_le_of_lt (sampleBound _ s d n hd hn) h1
  have z : |avg (takeEvery (block f (d*k) m) s d) n| < a :=
    (sq_lt_sq₀ (abs_nonneg _) ha.le).mp (by rw [sq_abs]; exact r)
  rw [Real.dist_eq,sub_zero] at h2 ⊢
  rw [abs_lt] at h2 z ⊢
  unfold a at h2 z
  constructor
  · apply lt_of_mul_lt_mul_left _ ml.le
    linarith
  · apply lt_of_mul_lt_mul_left _ ml.le
    linarith

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {x : ℕ → α} {p : List α → ℝ}

/-- The sampling interval may even be shorter than the word. We spread
    the auxiliary copies by the interval times the word length. -/
theorem everyStride (h : Sliding x p) (b : Products p)
    (w : List α) (s d : ℕ) (hd : 0 < d) :
    Has (takeEvery (fits x w) s d) (p w) := by
  have t := shrink (unit h w) s d w.length hd (p w - p w^2)
    (by linarith [(share h w).2,sq_nonneg (p w)])
    (spread h b w (Nat.le_mul_of_pos_left w.length hd))
  unfold takeEvery
  simpa only [zero_add,takeEvery,dev,sub_add_cancel] using t.plus (constant (p w))
end

/-! ## 6. All the groups together -/

section
theorem partition (f : ℕ → ℝ) (d m : ℕ) :
    ∑ i ∈ Finset.range (d*m), f i =
      ∑ s ∈ Finset.range d, ∑ j ∈ Finset.range m, takeEvery f s d j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,takeEvery]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

theorem remainder (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (b : ∀ i, |g i| ≤ C)
    (d n : ℕ) (hd : 0 < d) :
    |avg g n| ≤ |(∑ i ∈ Finset.range (d*(n/d)), g i) / (↑(n/d:ℕ) : ℝ)| + d*C / n := by
  let m := n/d
  let u := ∑ i ∈ Finset.range (d*m), g i
  let t := ∑ i ∈ Finset.range (n%d), g (d*m+i)
  have r : (∑ i ∈ Finset.range n, g i) = u + t := by
    unfold u t m
    rw [← Finset.sum_range_add, Nat.div_add_mod]
  have e : |t| ≤ d*C := by
    refine le_trans (Finset.abs_sum_le_sum_abs ..) ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range (n%d), C := Finset.sum_le_sum fun i _ => b _
      _ = ↑(n%d:ℕ)*C := by simp
      _ ≤ d*C := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hd).le) hC
  have l : |u / (n:ℝ)| ≤ |u / (m:ℝ)| := by
    by_cases z : m = 0
    · simp [u,z]
    rw [abs_div,abs_div, Nat.abs_cast,Nat.abs_cast]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (by exact_mod_cast Nat.div_le_self n d)
  rw [avg,r,add_div]
  refine (abs_add_le _ _).trans (add_le_add l ?_)
  rw [abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right e (by positivity)

/-- Pool the disjoint counts. No pre-existing all-start limit is needed. -/
theorem pool (f : ℕ → ℝ) (b : ∀ i, |f i| ≤ 1) (c : ℝ) {d : ℕ} (hd : 0 < d)
    (law : ∀ s < d, Has (takeEvery f s d) c) : Has f c := by
  let g := fun i => f i - c
  have each : ∀ s ∈ Finset.range d, Has (takeEvery g s d) 0 := by
    intro s hs
    unfold takeEvery
    simpa only [sub_self,takeEvery,g] using
      (law s (Finset.mem_range.mp hs)).minus (constant c)
  have all : Tendsto (fun m : ℕ => (∑ i ∈ Finset.range (d*m), g i) / m) atTop (𝓝 0) := by
    unfold Has at each
    have t := tendsto_finsetSum (Finset.range d) each
    simp only [Finset.sum_const_zero] at t
    exact t.congr fun m => by simp only [avg,← Finset.sum_div,partition g d m]
  have grows : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (k*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  have b' : ∀ i, |g i| ≤ 1 + |c| := fun i =>
    (abs_sub _ _).trans (add_le_add_left (b i) _)
  have low := ((all.comp grows).abs).add
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d*(1+|c|)))
  simp only [abs_zero,zero_add,mul_one_div,Function.comp_def,mul_zero] at low
  have j : Has g 0 := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using low.neg) low
    · exact Eventually.of_forall fun n => (abs_le.mp
        (remainder g _ (by positivity) b' d n hd)).1
    · exact Eventually.of_forall fun n => (abs_le.mp
        (remainder g _ (by positivity) b' d n hd)).2
  simpa only [zero_add,g,sub_add_cancel] using j.plus (constant c)
end

/-! ## 7. The two ways -/

section
open Minimal.Stages.Own.Two.Often
variable {n : ℕ}

theorem fits_a_word (r : ℕ → Fin n) : ∀ (l : List (Fin n)) (i : ℕ), fits r l i = 1 ∧ Word r l.get i ∨ fits r l i = 0 ∧ ¬ Word r l.get i := by
  intro l
  induction l with
  | nil => intro i; exact Or.inl ⟨rfl, fun j => j.elim0⟩
  | cons a l ih =>
    intro i
    have w : Word r (a :: l).get i ↔ r i = a ∧ Word r l.get (i + 1) := by
      unfold Word
      constructor
      · intro h
        exact ⟨h ⟨0, by simp⟩, fun j => by have := h j.succ; simpa [Nat.add_assoc, Nat.add_comm 1] using this⟩
      · rintro ⟨h0, h⟩ j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using h0
        · have := h j; simpa [Nat.add_assoc, Nat.add_comm 1] using this
    rw [w]
    by_cases e : r i = a
    · simp only [fits, e, if_true, true_and]; exact ih (i + 1)
    · right; simp [fits, e]

theorem mean_is_far {f : ℕ → ℝ} {P : ℕ → Prop} (h : ∀ i, f i = 1 ∧ P i ∨ f i = 0 ∧ ¬ P i) (N : ℕ) : avg f N = far P N := by
  classical
  unfold avg far; congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]

theorem word_of (r : ℕ → Fin n) (l : List (Fin n)) : avg (fits r l) = far (Word r l.get) := funext (mean_is_far (fits_a_word r l))
theorem groups_of (r : ℕ → Fin n) (l : List (Fin n)) (s : ℕ) : avg (takeEvery (fits r l) s l.length) = Two.Often.part (Two.Often.together l.length s r) (finFunctionFinEquiv l.get) := by
  funext N
  refine (mean_is_far (P := fun b => Word r l.get (s + l.length * b)) (fun i => fits_a_word r l _) N).trans ?_
  unfold Two.Often.part; congr 1; funext b; exact propext (word_at r l.get s b).symm

/-- **The two ways of counting agree.** Every word comes as often as its shares, multiplied, counted from every place, if and only if it does so among the groups of its length, from whatever place they begin -/
theorem two_ways_of_counting (r : ℕ → Fin n) (w : Fin n → ℝ) :
    (∀ (k : ℕ) (p : Fin k → Fin n), Tendsto (far (Word r p)) atTop (𝓝 (∏ j, w (p j)))) ↔
      ∀ k : ℕ, 0 < k → ∀ (s : ℕ) (p : Fin k → Fin n), Tendsto (Two.Often.part (Two.Often.together k s r) (finFunctionFinEquiv p)) atTop (𝓝 (∏ j, w (p j))) := by
  have prod : ∀ l : List (Fin n), (l.map w).prod = ∏ j, w (l.get j) := fun l => by
    rw [← List.prod_ofFn]; congr 1
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]; rfl
  have lists : ∀ {k : ℕ} (p : Fin k → Fin n), ∃ (l : List (Fin n)) (e : l.length = k), p = fun j => l.get (Fin.cast e.symm j) := fun {k} p =>
    ⟨List.ofFn p, List.length_ofFn, by funext j; simp⟩
  constructor
  · intro h k k0 s p
    obtain ⟨l, rfl, rfl⟩ := lists p
    have sl : Sliding r fun l => (l.map w).prod := fun l => by
      have := h l.length l.get; rw [← word_of, ← prod] at this; exact this
    have pr : Products fun l : List (Fin n) => (l.map w).prod := fun l => by simp
    have := everyStride sl pr l s l.length k0
    unfold Has at this; rw [groups_of, prod] at this; exact this
  · intro h k p
    obtain ⟨l, rfl, rfl⟩ := lists p
    rcases Nat.eq_zero_or_pos l.length with z | k0
    · have : l = [] := List.eq_nil_of_length_eq_zero z
      subst this
      have e : far (Word r ([] : List (Fin n)).get) = avg (fits r []) := (word_of r []).symm
      have o : avg (fits r []) = avg fun _ => 1 := rfl
      have := constant 1; unfold Has at this
      rw [← o, ← e] at this
      change Tendsto (far (Word r ([] : List (Fin n)).get)) atTop (𝓝 (∏ j, w (([] : List (Fin n)).get j)))
      rw [← prod]; simpa only [List.map_nil, List.prod_nil] using this
    · have := pool (fits r l) (bounded r l) (l.map w).prod k0 fun s _ => by
        unfold Has; rw [groups_of, prod]; exact h _ k0 s l.get
      unfold Has at this; rw [word_of, prod] at this; exact this
end
end Minimal.Stages.Own.Counting
#print axioms Minimal.Stages.Own.Counting.two_ways_of_counting
