import Definitions.Def_LawsOfForm_Canonical
import Theorems.Thm_LawsOfForm_algebraic_completeness



set_option autoImplicit false
set_option autoImplicit false
namespace LawsOfForm.ConstantProof

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev DNF := List Clause
def lit (l : Lit) : Expr := if l.2 then .cross (.var l.1) else .var l.1
def clause (cs : Clause) : Expr := .cross (join (cs.map lit))
def form (ds : DNF) : Expr := join (ds.map clause)
def product (xs ys : DNF) : DNF := xs.flatMap (fun c => ys.map (fun d => c ++ d))
def normal : Expr → Bool → DNF
  | .blank, true => []
  | .blank, false => [[]]
  | .var v, p => [[(v,p)]]
  | .cross a, p => normal a (!p)
  | .beside a b, true => normal a true ++ normal b true
  | .beside a b, false => product (normal a false) (normal b false)

theorem eval_join_append (ρ : Nat → Bool) (xs ys : List Expr) :
    eval ρ (join (xs ++ ys)) = (eval ρ (join xs) || eval ρ (join ys)) := by
  induction xs with
  | nil => simp [join, eval]
  | cons a xs ih => simp [join, eval, ih, Bool.or_assoc]

theorem eval_clause_append (ρ : Nat → Bool) (xs ys : Clause) :
    eval ρ (clause (xs ++ ys)) = (eval ρ (clause xs) && eval ρ (clause ys)) := by
  simp only [clause, List.map_append, eval, eval_join_append]
  cases eval ρ (join (xs.map lit)) <;> cases eval ρ (join (ys.map lit)) <;> decide

theorem eval_form_append (ρ : Nat → Bool) (xs ys : DNF) :
    eval ρ (form (xs ++ ys)) = (eval ρ (form xs) || eval ρ (form ys)) := by
  simp only [form, List.map_append, eval_join_append]

theorem eval_form_cons (ρ : Nat → Bool) (c : Clause) (xs : DNF) :
    eval ρ (form (c :: xs)) = (eval ρ (clause c) || eval ρ (form xs)) := rfl

theorem eval_product_row (ρ : Nat → Bool) (c : Clause) (ys : DNF) :
    eval ρ (form (ys.map (fun d => c ++ d))) = (eval ρ (clause c) && eval ρ (form ys)) := by
  induction ys with
  | nil => simp [form, join, eval]
  | cons d ys ih =>
      simp only [List.map_cons, eval_form_cons, eval_clause_append, ih]
      cases eval ρ (clause c) <;> cases eval ρ (clause d) <;> cases eval ρ (form ys) <;> decide

theorem eval_product (ρ : Nat → Bool) (xs ys : DNF) :
    eval ρ (form (product xs ys)) = (eval ρ (form xs) && eval ρ (form ys)) := by
  induction xs with
  | nil => simp [product, form, join, eval]
  | cons c xs ih =>
      change eval ρ (form ((ys.map (fun d => c ++ d)) ++ product xs ys)) = _
      rw [eval_form_append, eval_product_row, ih, eval_form_cons]
      cases eval ρ (clause c) <;> cases eval ρ (form xs) <;> cases eval ρ (form ys) <;> decide

theorem normal_eval (ρ : Nat → Bool) (e : Expr) (p : Bool) :
    eval ρ (form (normal e p)) = (if p then eval ρ e else !(eval ρ e)) := by
  induction e generalizing p with
  | blank => cases p <;> rfl
  | var v => cases p <;> simp [normal, form, clause, lit, join, eval]
  | cross a ih => cases p <;> simp [normal, eval, ih]
  | beside a b iha ihb =>
      cases p <;> simp only [normal, eval_form_append, eval_product, iha, ihb, eval]
      all_goals cases eval ρ a <;> cases eval ρ b <;> decide

theorem join_depth (xs : List Expr) (n : Nat) (h : ∀ e ∈ xs, depth e ≤ n) : depth (join xs) ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le n
  | cons a xs ih =>
      exact max_le (h a (List.mem_cons_self ..)) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem clause_depth (cs : Clause) : depth (clause cs) ≤ 2 := by
  apply Nat.succ_le_succ
  apply join_depth
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
  rcases l with ⟨v,p⟩
  cases p <;> simp [lit, depth]

theorem form_depth (ds : DNF) : depth (form ds) ≤ 2 := by
  apply join_depth
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  exact clause_depth c

def Good (S : Finset Nat) (ds : DNF) : Prop := ∀ c ∈ ds, ∀ l ∈ c, l.1 ∈ S

theorem good_mono {S T : Finset Nat} {ds : DNF} (h : Good S ds) (hst : S ⊆ T) : Good T ds := by
  intro c hc l hl
  exact hst (h c hc l hl)

theorem good_append {S : Finset Nat} {xs ys : DNF} (hx : Good S xs) (hy : Good S ys) : Good S (xs ++ ys) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc l hl
  · exact hy c hc l hl

theorem good_product {S : Finset Nat} {xs ys : DNF} (hx : Good S xs) (hy : Good S ys) : Good S (product xs ys) := by
  intro c hc l hl
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  rcases List.mem_append.mp hl with hl | hl
  · exact hx a ha l hl
  · exact hy b hb l hl

theorem normal_good (e : Expr) (p : Bool) : Good (freeVars e) (normal e p) := by
  induction e generalizing p with
  | blank => cases p <;> simp [Good, normal]
  | var v =>
      simp only [Good, normal, List.mem_singleton]
      intro c hc
      subst c
      intro l hl
      have hl := List.mem_singleton.mp hl
      subst l
      exact Finset.mem_singleton_self v
  | cross a ih => exact ih (!p)
  | beside a b iha ihb =>
      have ha (p) := good_mono (iha p) (Finset.subset_union_left : freeVars a ⊆ freeVars a ∪ freeVars b)
      have hb (p) := good_mono (ihb p) (Finset.subset_union_right : freeVars b ⊆ freeVars a ∪ freeVars b)
      cases p
      · exact good_product (ha false) (hb false)
      · exact good_append (ha true) (hb true)

theorem join_vars (xs : List Expr) (S : Finset Nat) (h : ∀ e ∈ xs, freeVars e ⊆ S) : freeVars (join xs) ⊆ S := by
  induction xs with
  | nil => exact Finset.empty_subset _
  | cons a xs ih =>
      exact Finset.union_subset (h a (List.mem_cons_self ..)) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem form_vars (S : Finset Nat) (ds : DNF) (h : Good S ds) : freeVars (form ds) ⊆ S := by
  apply join_vars
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  change freeVars (join (c.map lit)) ⊆ S
  apply join_vars
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
  have hv := h c hc l hl
  rcases l with ⟨v,p⟩
  cases p <;> exact Finset.singleton_subset_iff.mpr hv

theorem canon (e : Expr) : ∃ f : Expr, Algebra e f ∧ depth f ≤ 2 ∧ freeVars f ⊆ freeVars e := by
  refine ⟨form (normal e true), ?_, form_depth _, form_vars _ _ (normal_good e true)⟩
  apply (LawsOfForm.algebraic_completeness _ _).2
  intro ρ
  exact (normal_eval ρ e true).symm

end LawsOfForm.ConstantProof
open LawsOfForm

theorem solution (e : Expr) :
  ∃ f : Expr, Algebra e f ∧ depth f ≤ 2 ∧ freeVars f ⊆ freeVars e := by
  exact LawsOfForm.ConstantProof.canon e

#print axioms solution
