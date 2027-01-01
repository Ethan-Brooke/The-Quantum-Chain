/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import EveryQuestionInTheLimit
import ForEveryNumber

/-!
**The state after an answer, for relative frequencies in the limit.** First it is asked in which group of strips the system is, and then something else. The two questions are put as one question whose answers are pairs (`A`). The first is required to be ideal with respect to the second (`OnlyShows`). Then, under the three conditions of `OneMoreRound.lean`:

1. the first answer comes as often as if nothing were asked later (`it_stays`),
2. the pair comes as often as the first answer, times the frequency of the second answer for the run with the moments of that group only (`pair_comes`),
3. among the repetitions with the first answer `g`, the second answer comes as often as for that run (`after_a_record`). This is Lüders' rule,
4. for each grouping and each later question there is such a question for the pair (`such_a_question`).
-/

set_option autoImplicit false
open Filter Topology Matrix Complex
namespace Minimal.Stages.Own.Two.Traces.Needed
open Minimal.Stages.Own.Two.Often
variable {n m m' : ℕ} {Γ T O : Type} [DecidableEq Γ] [Fintype Γ] [DecidableEq T] [Fintype T] [DecidableEq O] [Fintype O] {W : Often.World}

theorem squares {n : ℕ} : Every.Sq (shares (n := n)) := fun _ _ => rfl

omit [Fintype O] in
/-- the limit of the frequency of an answer, as a share of the squares -/
theorem answer_ends (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) (A : Asking n m O) (x : Runs n) (hx : NotAll x) (o : O) :
    Tendsto (Often.part (answers W A x hx) o) atTop (𝓝 (A.share shares x o)) := by
  have t := tendsto_finsetSum (Finset.univ.filter fun i => A.answer i = o) fun i _ =>
    OneMoreRound.weights D E R _ (still_there A.lossless (spare_left (m := m) hx)) i
  refine t.congr fun M => ?_
  classical
  have s := far_sum (P := fun j => answers W A x hx j = o)
    (Q := fun (i : {i // A.answer i = o}) j => W.found _ (still_there A.lossless (spare_left (m := m) hx)) j = i.1)
    (fun j => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨i, h⟩ => by show A.answer _ = o; rw [h]; exact i.2⟩)
    (fun j i i' h h' => Subtype.ext (h.symm.trans h')) M
  show _ = Often.far _ M
  rw [s, ← Finset.sum_subtype (Finset.univ.filter fun i => A.answer i = o) (by simp)
    (fun i => Often.far (fun j => W.found _ (still_there A.lossless (spare_left (m := m) hx)) j = i) M)]
  rfl

/-- **The first question is ideal with respect to the second.** Where the first answer is certain, the second comes as often as if the first question had not been put. -/
def OnlyShows (W : Often.World) (grp : Fin n → Γ) (A : Asking n m (Γ × T)) (later : Asking n m' T) : Prop :=
  ∀ (x : Runs n) (g : Γ) (hx : NotAll x), (∀ a, grp a ≠ g → x a = []) → ∀ t,
    AsOften (Often.part (answers W A x hx) (g, t)) (Often.part (answers W later x hx) t)

/-- in terms of the limits, this is the condition of `ForEveryNumber.lean` -/
theorem only_shows_iff (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) (grp : Fin n → Γ) (A : Asking n m (Γ × T)) (later : Asking n m' T) :
    OnlyShows W grp A later ↔ OnlyWhatItShows shares shares grp A later := by
  constructor
  · intro h x g hx none t
    exact sub_eq_zero.1 (tendsto_nhds_unique ((answer_ends D E R A x hx (g, t)).sub (answer_ends D E R later x hx t)) (h x g hx none t))
  · intro h x g hx none t
    exact both_to (answer_ends D E R A x hx (g, t)) (by rw [h x g hx none t]; exact answer_ends D E R later x hx t)

/-- **The pair** comes as often as the first answer, times what the second question gives for the run with the moments of the recorded group only. -/
theorem pair_comes (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}
    (only : OnlyShows W grp A later) (x : Runs n) (hx : NotAll x) (g : Γ) (t : T) :
    Tendsto (Often.part (answers W A x hx) (g, t)) atTop
      (𝓝 ((∑ a, normSq (onlyAt grp g (amp x) a)) / (∑ a, normSq (amp x a)) * later.share shares (kept grp g x) t)) := by
  have h := Every.from_one_demand squares squares ((only_shows_iff D E R grp A later).1 only) hx g t
  rw [Every.alone_is squares grp hx] at h
  rw [← h]; exact answer_ends D E R A x hx (g, t)

/-- the first answer of each try -/
theorem first_is_sum (A : Asking n m (Γ × T)) (x : Runs n) (hx : NotAll x) (g : Γ) (M : ℕ) :
    Often.part (fun j => (answers W A x hx j).1) g M = ∑ t, Often.part (answers W A x hx) (g, t) M :=
  far_sum (Q := fun t j => answers W A x hx j = (g, t))
    (fun j => ⟨fun h => ⟨(answers W A x hx j).2, Prod.ext h rfl⟩, fun ⟨t, h⟩ => by show (answers W A x hx j).1 = g; rw [h]⟩)
    (fun j t t' h h' => congrArg Prod.snd (h.symm.trans h')) M

/-- **The record stays:** the first answer comes as often as its squares, whatever is asked later. -/
theorem it_stays (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}
    (only : OnlyShows W grp A later) (x : Runs n) (hx : NotAll x) (g : Γ) :
    Tendsto (Often.part (fun j => (answers W A x hx j).1) g) atTop
      (𝓝 ((∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a))) := by
  have h := Every.it_stays squares squares ((only_shows_iff D E R grp A later).1 only) hx g
  rw [Every.alone_is squares grp hx] at h
  rw [← h]
  exact (tendsto_finsetSum Finset.univ fun t _ => answer_ends D E R A x hx (g, t)).congr fun M => (first_is_sum A x hx g M).symm

/-- **After a record.** Among the tries with the first answer `g`, the second answer comes as often as for the run with the moments of the group `g` only. -/
theorem after_a_record (D : OneMoreRound.Round W) (E : AmongTheOthers W) (R : Room W) {grp : Fin n → Γ} {A : Asking n m (Γ × T)} {later : Asking n m' T}
    (only : OnlyShows W grp A later) (x : Runs n) (g : Γ) (hg : NotAll (kept grp g x)) (hx : NotAll x) (t : T) :
    Tendsto (fun M => Often.part (answers W A x hx) (g, t) M / Often.part (fun j => (answers W A x hx j).1) g M) atTop
      (𝓝 (later.share shares (kept grp g x) t)) := by
  have p : 0 < (∑ a, normSq (onlyAt grp g (amp x) a)) / ∑ a, normSq (amp x a) := by
    rw [← amp_kept]; exact div_pos (size_pos hg) (size_pos hx)
  have t1 := (pair_comes D E R only x hx g t).div (it_stays D E R only x hx g) p.ne'
  rwa [mul_div_cancel_left₀ _ p.ne'] at t1

/-- **There is such a question,** for each grouping and each later question. -/
theorem such_a_question [Inhabited Γ] [Inhabited T] (grp : Fin n → Γ) (later : Asking n m' T) :
    ∃ (k : ℕ) (A : Asking n (k + k) (Γ × T)), ∀ W : Often.World, OneMoreRound.Round W → AmongTheOthers W → Room W → OnlyShows W grp A later := by
  obtain ⟨k, A, hA⟩ := Every.such_a_pair_can_be_asked grp later
  exact ⟨k, A, fun W D E R => (only_shows_iff D E R grp A later).2 (hA _ _ squares squares).only_what_it_shows⟩

end Minimal.Stages.Own.Two.Traces.Needed
