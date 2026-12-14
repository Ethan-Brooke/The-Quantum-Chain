/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_active_statements_for_matched_circuit_tests
title: Active in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Active151.lean and its original source and build records.
statement: Sib's half turn intertwines the two projected next updates for any raw states whose visible components are related by that turn.
-/
import Definitions.Def_APFSeeker_TheActiveForMatchedCircuitTests

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase eight)

open Seeker.Identify150 (Source switched reached eightWiring)

open Seeker.SignedSources151 (Code evalCode)

open Seeker.Hidden151 (changes)

namespace Seeker.Active151

private theorem classifySource {ι : Type*} (labels : Fin 8 ↪ ι)
    (path : Phase → Fin 6 → ι → Bool)
    (same : ∀ p (t : Fin 6) i, path p t (labels i) = Trace150.expected p t.val i)
    (quiet : ∀ j, (¬ ∃ i, labels i = j) → ∀ p t, path p t j = path 0 0 j)
    (o : Option ι) :
    ∃ c : Code, (∀ p (t : Fin 5),
      readSource (switched p) (path p t.castSucc) o = evalCode c p t) ∧
      ∀ s : Source, c = .inr s → o = place labels s := by
  cases o with
  | none =>
    refine ⟨.inr 0, fun _ _ => rfl, ?_⟩
    intro s h; cases h; rfl
  | some j =>
    by_cases hit : ∃ i, labels i = j
    · obtain ⟨i,rfl⟩ := hit
      refine ⟨.inr i.succ, fun p t => ?_, ?_⟩
      · simpa [readSource,evalCode,Identify150.sourceValue,Trace150.expected,reached] using same p t.castSucc i
      · intro s h; cases h; simp [place]
    · exact ⟨.inl (path 0 0 j),fun p t => quiet j hit p t.castSucc,fun _ h => by cases h⟩

/-- Hidden gate values are constant across the joined test; even a constant
input to a visible NOR is incompatible with its complete measured responses. -/
theorem closed {ι : Type*} (labels : Fin 8 ↪ ι) (W : ι → Option ι × Option ι)
    (path : Phase → Fin 6 → ι → Bool)
    (same : ∀ p (t : Fin 6) i, path p t (labels i) = Trace150.expected p t.val i)
    (one : ∀ p t i j, changes (fun q (s : Fin 5) => path q s.castSucc) p t i →
      changes (fun q (s : Fin 5) => path q s.castSucc) p t j → i = j)
    (next : ∀ p, path p 4 = path (p+1) 0) (fixed : ∀ p, path p 5 = path p 4)
    (run : ∀ p (t : Fin 5), act W (switched p) (path p t.castSucc) = path p t.succ) :
    ClosedWiring W labels := by
  have quiet := Cycle151.hiddenConstant path labels (fun p t i => same p t.castSucc i) one next fixed
  intro i
  obtain ⟨a,ha,sourceA⟩ := classifySource labels path same quiet (W (labels i)).1
  obtain ⟨b,hb,sourceB⟩ := classifySource labels path same quiet (W (labels i)).2
  have gates : ∀ p t, nor2 (evalCode a p t) (evalCode b p t) =
      eightStep (switched p) (reached p t) i := by
    intro p t
    rw [← ha,← hb]
    exact (congrFun (run p t) (labels i)).trans (same p t.succ i)
  rcases SignedSources151.classify i a b gates with h | h
  · exact Or.inl (Prod.ext (sourceA _ h.1) (sourceB _ h.2))
  · exact Or.inr (Prod.ext (sourceA _ h.1) (sourceB _ h.2))

/-- The established input pairs determine every future visible update from every raw state. -/
theorem everyState {ι : Type*} (labels : Fin 8 ↪ ι) (W : ι → Option ι × Option ι)
    (h : ClosedWiring W labels) (a : Bool) (s : ι → Bool) :
    (act W a s) ∘ labels = eightStep a (s ∘ labels) := by
  have src (u : Source) : readSource a s (place labels u) =
      Identify150.sourceValue a (s ∘ labels) u := by
    refine Fin.cases ?_ (fun i => ?_) u
    · rfl
    · simp [place, readSource,Identify150.sourceValue]
  rw [← Identify150.nativeEquation]
  funext i
  rcases h i with good | rev
  · simp only [Function.comp_apply,act,good,src,Identify150.update]
  · simp only [Function.comp_apply,act,rev,src,Identify150.update,nor2,Bool.or_comm]

/-- Sib's half turn intertwines the two projected next updates for any raw
states whose visible components are related by that turn. -/
theorem projectedTurn {ι : Type*} (labels : Fin 8 ↪ ι) (W : ι → Option ι × Option ι)
    (h : ClosedWiring W labels) (a : Bool) (s t : ι → Bool)
    (rel : t ∘ labels = (s ∘ labels) ∘ APFSib.TwoModulators.halfTurnRenaming) :
    (act W a t) ∘ labels =
      ((act W a s) ∘ labels) ∘ APFSib.TwoModulators.halfTurnRenaming := by
  rw [everyState labels W h, everyState labels W h, rel]
  exact APFSib.TwoModulators.the_half_turn_renaming_keeps_E4s_wiring _ _

theorem originalReads (k : Fin 2) (s : Dispatch.Room) (h : Prepare150.atPhase k s 0)
    (p : Phase) (t : Fin 6) (i : Fin 8) : original k s p t i = Trace150.expected p t.val i := by
  have number : ∀ q : Phase, Prepare150.nextPhase 0 q.val = q := by decide +kernel
  have hp := Series150.phase k s 0 h p.val
  rw [number] at hp
  exact Trace150.readsAtCut k _ p hp _ i

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let s := Prepare150.reached k n.val Trial150.home
      Trial150.Complete C hr b (Series150.serial k n) (Series150.stage k s 4) ∧
      ∀ {ι : Type} (labels : Fin 8 ↪ ι) (W : ι → Option ι × Option ι)
        (path : Phase → Fin 6 → ι → Bool),
        (∀ p t i, path p t (labels i) = original k s p t i) →
        (∀ p t i j, changes (fun q (v : Fin 5) => path q v.castSucc) p t i →
          changes (fun q (v : Fin 5) => path q v.castSucc) p t j → i = j) →
        (∀ p, path p 4 = path (p+1) 0) → (∀ p, path p 5 = path p 4) →
        (∀ p (t : Fin 5), act W (switched p) (path p t.castSucc) = path p t.succ) →
        ClosedWiring W labels ∧ ∀ a y, (act W a y) ∘ labels = eightStep a (y ∘ labels) := by
  obtain ⟨orig,n,phase,complete,_⟩ := Series150.named C hc hr b k
  refine ⟨orig,n,complete,?_⟩
  intro ι labels W path matching one next fixed run
  have h := closed labels W path (fun p t i => (matching p t i).trans
    (originalReads k _ phase p t i)) one next fixed run
  exact ⟨h,everyState labels W h⟩

end Seeker.Active151
