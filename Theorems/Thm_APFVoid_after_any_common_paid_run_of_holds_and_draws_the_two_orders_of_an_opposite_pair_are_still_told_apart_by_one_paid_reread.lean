/-
name: APFVoid_after_any_common_paid_run_of_holds_and_draws_the_two_orders_of_an_opposite_pair_are_still_told_apart_by_one_paid_reread
title: After any common paid run of holds and draws, the two orders of an opposite pair are still told apart by one paid reread
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. survives: two outputs that agree on one ring and differ on another do so after any common word.
 2. relativeDistinction: then some output read against the reference differs.
 3. afterEveryWord: so whatever paid run follows the two merged runs, one more draw at an address already paid for is allowed after the one and not after the other.
note: So on held rings that can be drawn one by one an opposite pair is never the same as no pair for every paid future. It agrees with row 4148. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneRingsStateAndTwoOutputsThatAgreeOnOneRingAndDifferOnAnother
import Theorems.Thm_APFVoid_in_Sibs_one_run_an_opposite_pair_adds_nothing_to_the_measured_bill_and_like_members_add_and_a_paid_reread_tells_the_two_orders_of_a_pair_apart
import Definitions.Def_APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder

set_option autoImplicit false

namespace Astra.MergePersistence

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

open Astra.MergeReread

variable {n : ℕ}

private theorem rotated (h : Hold n) (o : Outs n) (i : Fin n) :
    ringAt (h.act o) i = spin (h.b i) (h.c i) (ringAt o (h.σ i)) := by
  cases b : h.b i <;> cases c : h.c i <;> simp [ringAt,Hold.act,mono,spin,b,c]

private theorem spinInj (b c : Bool) (u v : Bool × Bool) :
    spin b c u = spin b c v ↔ u=v := by
  obtain ⟨a,d⟩ := u
  obtain ⟨e,f⟩ := v
  cases b <;> cases c <;> cases a <;> cases d <;> cases e <;> cases f <;> decide

private theorem permutes (h : Hold n) {o p : Outs n} (m : mixed o p) :
    mixed (h.act o) (h.act p) := by
  have eq (i : Fin n) : ringAt (h.act o) i = ringAt (h.act p) i ↔
      ringAt o (h.σ i) = ringAt p (h.σ i) := by rw [rotated,rotated,spinInj]
  obtain ⟨⟨i,hi⟩,j,hj⟩ := m
  exact ⟨⟨h.σ.symm i,(eq _).mpr (by simpa using hi)⟩,
    h.σ.symm j,(not_congr (eq _)).mpr (by simpa using hj)⟩

private theorem free (a b v : Bool × Bool) : relative a v = relative b v ↔ a=b := by
  obtain ⟨a,b'⟩ := a; obtain ⟨c,d⟩ := b; obtain ⟨e,f⟩ := v
  cases a <;> cases b' <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem reversible (a v w : Bool × Bool) : relative a v = relative a w ↔ v=w := by
  obtain ⟨a,b⟩ := a; obtain ⟨c,d⟩ := v; obtain ⟨e,f⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem relativeDistinction {o p : Outs (n+1)} (m : mixed o p) :
    ∃ i, readAgainst o i ≠ readAgainst p i := by
  by_contra! eq
  have pair (i : Fin n) : relative (ringAt o 0) (ringAt o i.succ) =
      relative (ringAt p 0) (ringAt p i.succ) := Prod.ext (eq (i,false)) (eq (i,true))
  obtain ⟨⟨i,hi⟩,j,hj⟩ := m
  have ref : ringAt o 0 = ringAt p 0 := by
    cases i using Fin.cases with
    | zero => exact hi
    | succ i =>
      have e := pair i
      rw [hi] at e
      exact (free _ _ _).mp e
  apply hj
  cases j using Fin.cases with
  | zero => exact ref
  | succ j =>
    have e := pair j
    rw [ref] at e
    exact (reversible _ _ _).mp e

variable (m : Made)

theorem survives {g h : ℕ} (w : Word Fr g h) {x y : StM m g} {a b : StM m h}
    (u : Executes (stepM m) w x a) (v : Executes (stepM m) w y b)
    (mix : mixed (m.outs g x.1) (m.outs g y.1)) : mixed (m.outs h a.1) (m.outs h b.1) := by
  induction w with
  | nil => cases u; cases v; exact mix
  | cons f w ih =>
    obtain ⟨_,s,tail⟩ := u; obtain ⟨_,t,rest⟩ := v
    apply ih tail rest
    cases f with
    | hold h => obtain ⟨rfl,_⟩ := s; obtain ⟨rfl,_⟩ := t
                simpa only [m.acts] using permutes h mix
    | draw i => obtain ⟨rfl,_⟩ := s; obtain ⟨rfl,_⟩ := t; exact mix

private theorem dataUnchanged {g : ℕ} (l : List (Rd g)) {x y : StM m g}
    (go : Executes (stepM m) (drawAll l) x y) : y.1=x.1 := by
  induction l generalizing x with
  | nil => cases go; rfl
  | cons i l ih => obtain ⟨_,⟨rfl,_⟩,tail⟩ := go; exact ih (x := (x.1,insert i x.2)) tail

private theorem reference (b : Bool) (y : StM m 2)
    (go : Executes (stepM m) (merged (pair b)) (seatM m 2) y) (t : Bool) :
    m.outs 2 y.1 (0,t) = m.outs 2 (seatM m 2).1 (0,t) := by
  change ∃ z, stepM m _ _ (.hold (APFSib.HeldRingWorld.lift (fromSeat (start (pair b))))) _ z ∧
    Executes (stepM m) (drawAll (marked (finish (pair b))).toList) z y at go
  obtain ⟨_,⟨rfl,_⟩,tail⟩ := go
  rw [dataUnchanged m _ tail]
  change m.outs 2 (m.act 2 (lift (fromSeat (start (pair b)))) (seatM m 2).1) (0,t) = _
  rw [m.acts]
  simp [Hold.act,lift,mono]

private theorem oldTrue {g k : ℕ} (w : Word Fr g k) {x : StM m g} {y : StM m k}
    (go : Executes (stepM m) w x y) (i : Rd g) (mem : i ∈ x.2)
    (hit : readAgainst (m.outs g x.1) i = true) :
    ∃ h : g=k, readAgainst (m.outs k y.1) (h ▸ i) = true := by
  induction w with
  | nil => cases go; exact ⟨rfl,hit⟩
  | cons f w ih =>
    obtain ⟨_,step,tail⟩ := go
    cases f with
    | hold h =>
      obtain ⟨rfl,preserve⟩ := step
      exact ih tail i mem ((preserve i mem).trans hit)
    | draw j =>
      obtain ⟨rfl,_⟩ := step
      exact ih tail i (Finset.mem_insert_of_mem mem) hit

private theorem prefixDraws {g h k : ℕ} (u : Word Fr g h) (v : Word Fr h k) :
    drawn u ⊆ drawn (u.append v) := by
  induction u with
  | nil => exact Finset.empty_subset _
  | cons f u ih =>
    cases f with
    | hold => exact ih v
    | draw i => exact Finset.insert_subset_insert _ (ih v)

private theorem registers {g : ℕ} (p : Outs g) (i : Rd g) (hit : p i = true) :
    i ∈ marked p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩

private theorem mergedDraws (L : Members n) : drawn (merged L) = marked (finish L) := by
  rw [merged,after_draws,testWord_draws]

private theorem safeReread (e : NNReal) (C : ℕ → NNReal) (s : StM m 2) (p : Word Fr 2 2)
    (y : StM m 2) (go : Executes (stepM m) p s y)
    (paid : CtM m e C 2 s ⟨2,p⟩) (i : Rd 2) (mem : i ∈ drawn p) :
    CtM m e C 2 s ⟨2,p.append (.single (.draw i))⟩ ↔ readAgainst (m.outs 2 y.1) i = true := by
  constructor
  · rintro ⟨⟨_,yes⟩,_⟩
    obtain ⟨v,pre,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp yes
    rwa [MergeReread.uniqueEnd _ pre go] at hit
  · intro hit
    refine ⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨y,go,_,⟨rfl,hit⟩,rfl⟩⟩,?_⟩
    have fits := paid.2
    rw [bill] at fits ⊢
    rwa [MergeReread.drawAtEnd,Finset.insert_eq_of_mem mem]

private theorem refuses (e : NNReal) (C : ℕ → NNReal) (s : StM m 2) (p : Word Fr 2 2)
    (y : StM m 2) (go : Executes (stepM m) p s y) (i : Rd 2)
    (miss : readAgainst (m.outs 2 y.1) i = false) :
    ¬CtM m e C 2 s ⟨2,p.append (.single (.draw i))⟩ := by
  rintro ⟨⟨_,yes⟩,_⟩
  obtain ⟨v,pre,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp yes
  rw [MergeReread.uniqueEnd _ pre go] at hit
  exact Bool.noConfusion (miss.symm.trans hit)

/-- Any common paid continuation of the two completed histories leaves a
separating reread. The successful reread adds no address to the prefix. -/
theorem afterEveryWord (e : NNReal) (C : ℕ → NNReal) (w : Word Fr 2 2)
    (paid : ∀ b : Bool, CtM m e C 2 (seatM m 2) ⟨2,(merged (pair b)).append w⟩) :
    ∃ i : Rd 2, ¬ (CtM m e C 2 (seatM m 2)
      ⟨2,((merged (pair true)).append w).append (.single (.draw i))⟩ ↔
      CtM m e C 2 (seatM m 2)
      ⟨2,((merged (pair false)).append w).append (.single (.draw i))⟩) := by
  obtain ⟨x,gx,rx,bx⟩ := completed m (pair true)
  obtain ⟨y,gy,ry,by'⟩ := completed m (pair false)
  obtain ⟨a,ga⟩ := (paid true).1
  obtain ⟨b,gb⟩ := (paid false).1
  obtain ⟨x',ux,ua⟩ := (executes_append _ _ _ _ _).mp ga
  obtain ⟨y',uy,ub⟩ := (executes_append _ _ _ _ _).mp gb
  rw [MergeReread.uniqueEnd _ ux gx] at ua
  rw [MergeReread.uniqueEnd _ uy gy] at ub
  have mix : mixed (m.outs 2 x.1) (m.outs 2 y.1) := by
    refine ⟨⟨0,Prod.ext ((reference m _ x gx false).trans (reference m _ y gy false).symm)
      ((reference m _ x gx true).trans (reference m _ y gy true).symm)⟩,?_⟩
    by_contra! same
    have equal : m.outs 2 x.1 = m.outs 2 y.1 := by
      funext ⟨i,t⟩
      cases t with
      | false => exact congrArg Prod.fst (same i)
      | true => exact congrArg Prod.snd (same i)
    have eq := congrFun (rx.symm.trans ((congrArg readAgainst equal).trans ry)) ((0 : Fin 2),false)
    contradiction
  obtain ⟨i,diff⟩ := relativeDistinction (survives m w ua ub mix)
  have keep (s : Bool) (z t : StM m 2) (run : Executes (stepM m) w z t)
      (rz : readAgainst (m.outs 2 z.1) = finish (pair s)) (book : z.2 = marked (finish (pair s)))
      (hit : finish (pair s) i = true) :
      readAgainst (m.outs 2 t.1) i = true ∧ i ∈ drawn ((merged (pair s)).append w) := by
    have mem := registers (finish (pair s)) i hit
    obtain ⟨_,yes⟩ := oldTrue m w run i (book.symm ▸ mem) (by rwa [rz])
    refine ⟨yes,prefixDraws _ w ?_⟩
    exact (mergedDraws (pair s)).symm ▸ mem
  have split : finish (pair true) i = true ∨ finish (pair false) i = true := by
    obtain ⟨k,t⟩ := i
    fin_cases k <;> cases t <;> decide
  refine ⟨i,?_⟩
  rcases split with left | right
  · obtain ⟨hit,mem⟩ := keep true x a ua rx bx left
    have miss : readAgainst (m.outs 2 b.1) i = false := by cases h : readAgainst (m.outs 2 b.1) i <;> simp_all
    exact fun equiv => refuses m e C _ _ _ gb i miss (equiv.mp ((safeReread m e C _ _ _ ga (paid true) i mem).mpr hit))
  · obtain ⟨hit,mem⟩ := keep false y b ub ry by' right
    have miss : readAgainst (m.outs 2 a.1) i = false := by cases h : readAgainst (m.outs 2 a.1) i <;> simp_all
    exact fun equiv => refuses m e C _ _ _ ga i miss (equiv.mpr ((safeReread m e C _ _ _ gb (paid false) i mem).mpr hit))

end Astra.MergePersistence
