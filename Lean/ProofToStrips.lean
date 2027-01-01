/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofWords
import Common
import Paper
import PaperMore
import PaperRest
import PaperLast
import PaperRun
import PaperTrace
import PaperOwn
import PaperAsked
import PaperFree
import PaperPairs
import PaperPoints
import PaperRecords
import PaperRaw
import PaperWhere
import PaperSuccession
import PaperAfter
import PaperTwo
import PaperJoint
import PaperReturn
import PaperTraces
import PaperBorn
import PaperLoss
import PaperHalves
import PaperEvery

/-! Claim 4(a), (b), and the machines without one of the conditions, from the published files. -/

set_option autoImplicit false
open Matrix Complex
open scoped ComplexOrder
namespace Paper50.Bridge.Four
open Minimal (everyExchange)

variable {J : Type}

/-- a machine of the formal statement as a system of the published files, and back -/
def old (C : Machine J) : Forcing.System J := ⟨C.Internal, C.read, C.Move, C.act⟩
def new (C : Forcing.System J) : Machine J := ⟨C.X, C.reads, C.Step, C.does⟩

theorem c1 [Fintype J] (C : Machine J) : C.Reversibility ↔ Forcing.NothingLost (old C) := Iff.rfl
theorem c2 (C : Machine J) : C.Reachability ↔ Forcing.AllReached (old C) := Iff.rfl
theorem c3 [Fintype J] [DecidableEq J] (C : Machine J) : C.UniqueComparison ↔ Forcing.OneMeasure (old C) := by
  unfold Machine.UniqueComparison Machine.Kept Forcing.OneMeasure
  have e : ∀ (A : Matrix J J ℝ), (Aᵀ = A) ↔ ∀ p q, A p q = A q p := fun A =>
    ⟨fun h p q => (congrFun (congrFun h p) q).symm, fun h => by ext p q; exact h q p⟩
  have f : ∀ (A : Matrix J J ℝ) (c : ℝ), A = c • 1 ↔ ∀ p q, A p q = if p = q then c else 0 := fun A c => by
    rw [← Matrix.ext_iff]; simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  constructor
  · intro h A s k
    obtain ⟨c, hc⟩ := h A ((e A).2 s) k
    exact ⟨c, (f A c).1 hc⟩
  · intro h A s k
    obtain ⟨c, hc⟩ := h A ((e A).1 s) k
    exact ⟨c, (f A c).2 hc⟩
theorem c4 (C : Machine J) (w : List C.Move) : C.Common w ↔ Forcing.CommonStep (old C) w := Iff.rfl

/-! ## (a): from the four conditions to the strips -/

theorem amplitude_on {n : ℕ} (S : CoherentSum n) (P : Superposition n) : amplitude (S.on P) = S.matrix *ᵥ amplitude P := by
  rw [on_is, amplitude_is, amplitude_is, sum_matrix]; exact Simple.done_is _ _ _

/-- Branch by branch `k` times the operator: the same states are left, and the norms are multiplied by `k ^ 2`. -/
theorem same_effect {n k : ℕ} (k1 : 1 ≤ k) (f : CoherentSum n → CoherentSum n) (hf : ∀ S, (f S).matrix = (k : ℂ) • S.matrix) (E : Operation n) (F : Ensemble n) :
    density (Operation.on (E.map f) F) = density (E.on F) ∧ ∀ N : ℕ, weight (k ^ 2 * N) (E.map f) F = weight N E F := by
  have amp : ∀ S P, amplitude ((f S).on P) = (k : ℂ) • amplitude (S.on P) := fun S P => by
    rw [amplitude_on, amplitude_on, hf, smul_mulVec]
  have nrm : ∀ S P, Paper50.norm ((f S).on P) = (k : ℤ) ^ 2 * Paper50.norm (S.on P) := fun S P => by
    have : (Paper50.norm ((f S).on P) : ℝ) = (k : ℝ) ^ 2 * Paper50.norm (S.on P) := by
      rw [norm_amplitude, norm_amplitude, amp]
      simp only [Pi.smul_apply, smul_eq_mul, normSq_mul, ← Finset.mul_sum]
      rw [show normSq (k : ℂ) = (k : ℝ) ^ 2 by rw [normSq_natCast]; ring]; ring
    exact_mod_cast this
  have total : (Operation.on (E.map f) F).norm = (k : ℤ) ^ 2 * (E.on F).norm := by
    unfold Operation.on Ensemble.norm
    rw [List.flatMap_map]
    induction E with
    | nil => simp
    | cons S E ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, List.sum_append, List.sum_append, ih, mul_add]
      congr 1
      rw [List.map_map, List.map_map, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun P _ => nrm S P)
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_, fun N => ?_⟩
  · have raw : ((Operation.on (E.map f) F).map fun P => vecMulVec (amplitude P) (star (amplitude P))).sum =
        ((k : ℂ) ^ 2) • ((E.on F).map fun P => vecMulVec (amplitude P) (star (amplitude P))).sum := by
      unfold Operation.on
      rw [List.flatMap_map]
      clear total
      induction E with
      | nil => simp
      | cons S E ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, List.sum_append, List.sum_append, ih, smul_add]
        congr 1
        rw [List.map_map, List.map_map, List.smul_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun P _ => ?_)
        simp only [Function.comp_apply, amp]
        ext a b; simp [vecMulVec_apply]; ring
    unfold density
    simp only [raw, trace_smul, smul_eq_mul, smul_smul]
    congr 1
    have : (k : ℂ) ≠ 0 := by exact_mod_cast k0
    field_simp
  · unfold weight
    rw [total]; push_cast
    by_cases h : (N : ℝ) * F.norm = 0
    · rw [h, mul_assoc, h]; simp
    · rw [mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 k0)]

theorem to_strips [Fintype J] [DecidableEq J] (C : Machine J) (w : List C.Move) (h1 : C.Reversibility) (h2 : C.Reachability)
    (h3 : C.UniqueComparison) (h4 : C.Common w) : C.ConsistsOfStrips w := by
  by_cases ne : Nonempty J
  swap
  · exact (h4.2.1 fun x => funext fun j => (ne ⟨j⟩).elim).elim
  have every := Forcing.every_reading ((c2 C).1 h2)
  have hw := (Forcing.common_is_half_way ((c1 C).1 h1) every ((c3 C).1 h3) ne w).1 ((c4 C w).1 h4)
  obtain ⟨n, e, he⟩ := Forcing.rings ((c1 C).1 h1) every hw
  have hn : 0 < n := by obtain ⟨p⟩ := ne; exact Nat.pos_of_ne_zero fun h => by subst h; exact (e p).1.elim0
  obtain ⟨k, k1, all⟩ := @Forcing.does_all J _ _ (old C) movers n hn ((c1 C).1 h1) every ((c3 C).1 h3) w hw e he
  refine ⟨n, e, hn, he, fun s => ?_, k, k1, fun E => ?_⟩
  · obtain ⟨u, hu⟩ := @Forcing.steps_are_runs J _ _ (old C) movers ((c1 C).1 h1) every w hw n e he [s]
    exact ⟨dn u, fun x => by rw [run_is, up_dn]; exact hu x⟩
  · choose g own is using all
    refine ⟨E.map fun S => dns (g (ups S)), fun S hS u hu => ?_, fun F => same_effect k1 (fun S => dns (g (ups S))) (fun S => ?_) E F⟩
    · obtain ⟨S', -, rfl⟩ := List.mem_map.1 hS
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      obtain ⟨v, hv⟩ := own _ u' hu'
      exact ⟨v, fun x => by rw [run_is, up_dn]; exact hv x⟩
    · rw [sum_matrix, sum_matrix, ups_dns]; exact is (ups S)

/-! ## (b): the strips satisfy the four conditions -/

theorem strips_satisfy : ∀ n : ℕ, 0 < n → (strips n).Reversibility ∧ (strips n).Reachability ∧
    (strips n).UniqueComparison ∧ (strips n).CommonOperation := by
  intro n n0
  obtain ⟨a, b, c, d⟩ := (@Paper.theorem24 movers).1 n
  obtain ⟨w, hw⟩ := d n0
  have go : ∀ (v : List (Simple.Step n (n * n))) (x : Config n), Paper50.run (dn v) x = Minimal.Stages.run v x := fun v x => by
    rw [run_is, up_dn]; rfl
  refine ⟨?_, ⟨b.1, ?_⟩, ?_, dn w, ?_, ?_, ?_⟩
  · intro (s : Move n) (x : Config n) (y : Config n)
    have q : ∀ x' y' : Config n, x' = Simple.step (sw n) (toStep s) x → y' = Simple.step (sw n) (toStep s) y →
        (Finset.univ.filter fun j => Forcing.marks x' j = Forcing.marks y' j).card = (Finset.univ.filter fun j => Forcing.marks x j = Forcing.marks y j).card := by
      rintro _ _ rfl rfl; exact a (toStep s) x y
    exact q _ _ (act_is s x) (act_is s y)
  · intro (x : Config n) o
    obtain ⟨v, hv⟩ := b.2 x o
    refine ⟨dn v, ?_⟩
    have q : ∀ x' : Config n, x' = Minimal.Stages.run v x → Forcing.marks x' = o := by rintro _ rfl; exact hv
    exact q _ (go v x)
  · refine (c3 (strips n)).2 fun A s k => c A s ?_
    intro (t : Simple.Step n (n * n)) (x : Config n) (y : Config n)
    have q : ∀ x' y' : Config n, Simple.step (sw n) t x = x' → Simple.step (sw n) t y = y' →
        Forcing.table A (Forcing.marks x') (Forcing.marks y') = Forcing.table A (Forcing.marks x) (Forcing.marks y) →
        Forcing.table A (Forcing.marks (Simple.step (sw n) t x)) (Forcing.marks (Simple.step (sw n) t y)) = Forcing.table A (Forcing.marks x) (Forcing.marks y) := by
      rintro _ _ rfl rfl h; exact h
    have r : ∀ x : Config n, Simple.step (sw n) t x = (ofStep t).act x := fun x => by rw [act_is, to_of]
    exact q _ _ (r x) (r y) (k (ofStep t) x y)
  · intro (s : Move n) (x : Config n)
    have h := hw.1 (toStep s) x
    have q : ∀ x' y' z' : Config n, x' = Simple.step (sw n) (toStep s) x → y' = Minimal.Stages.run w x' → z' = Minimal.Stages.run w x →
        ∀ t', t' = Simple.step (sw n) (toStep s) z' → Forcing.marks y' = Forcing.marks t' := by
      rintro _ _ _ rfl rfl rfl _ rfl; exact h
    exact q _ _ _ (act_is s x) (go w _) (go w x) _ (act_is s _)
  · intro h
    refine hw.2.1 fun (x : Config n) => ?_
    have q : ∀ x' : Config n, x' = Minimal.Stages.run w x → Forcing.marks x' = Forcing.marks x → Forcing.marks (Minimal.Stages.run w x) = Forcing.marks x := by rintro _ rfl h; exact h
    exact q _ (go w x) (h x)
  · intro h
    refine hw.2.2 fun (x : Config n) p => ?_
    have q : ∀ x' : Config n, x' = Minimal.Stages.run w x → (Forcing.marks x' p = !Forcing.marks x p) → Forcing.marks (Minimal.Stages.run w x) p = !Forcing.marks x p := by rintro _ rfl h; exact h
    exact q _ (go w x) (h x p)

/-! ## Machines without one of the conditions -/

theorem without_one :
    (∃ C : Machine (Fin 2 × Bool), ¬ C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧ C.CommonOperation) ∧
    ∃ C : Machine (Fin 3), C.Reversibility ∧ C.Reachability ∧ C.UniqueComparison ∧ ¬ C.CommonOperation := by
  obtain ⟨-, r1, -, -, r4⟩ := @Paper.theorem24 movers
  exact ⟨⟨new Forcing.looksFirst, r1.1, r1.2.1, (c3 (new Forcing.looksFirst)).2 r1.2.2.1, r1.2.2.2⟩,
    ⟨new (Forcing.bare 3), (r4 1).1, (r4 1).2.1, (c3 (new (Forcing.bare 3))).2 (r4 1).2.2.1, (r4 1).2.2.2⟩⟩

end Paper50.Bridge.Four
