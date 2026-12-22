/-
name: APFVoid_no_word_of_holds_and_draws_deletes_an_opposite_pair_held_on_open_rings_since_after_every_common_word_one_more_paid_draw_tells_the_pairs_apart
title: No word of holds and draws deletes an opposite pair held on open rings, since after every common word one more paid draw tells the pairs apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/multiplicity_096 and opposite_deletion, 22 December 2026, on his yes of 09:46 to MSG builder 615; research,
 carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 On the rebuilt occupant, with three rings read against ring 0:
 1. From one start with no record kept, one hold prepares the same first member beside either of two different opposite pairs, at no cost.
 2. exposedPair: after any word of holds and draws that runs on both preparations, there is one more draw that is allowed on the one history
    and not on the other, with all charges counted and the capacity for six outputs kept.
 3. firstSeparator: before any such word, one draw at epsilon already tells the two apart.
note: Void: this is of members stored on open rings. It leaves open a different realization, in which the members are already out of reach at the joint boundary. So record 252's merge is not a word run on such a store, and row 4127 does not say that it is. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TwoRoomsThatAgreeOnOneRingAndDifferOnAnotherAndTheTwoOppositePairsBesideOneMember

set_option autoImplicit false

namespace Astra.HeldPairDeletion

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach APFBuilder.K1OnHeldRings

open APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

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

private theorem deterministic {g h : ℕ} (w : Word Fr g h) {x : StM m g} {a b : StM m h}
    (u : Executes (stepM m) w x a) (v : Executes (stepM m) w x b) : a=b := by
  induction w with
  | nil => exact u.symm.trans v
  | cons f w ih =>
    obtain ⟨_,s,tail⟩ := u; obtain ⟨_,t,rest⟩ := v
    cases f <;> obtain ⟨rfl,_⟩ := s <;> obtain ⟨rfl,_⟩ := t <;> exact ih tail rest

private theorem contained {g h : ℕ} (w : Word Fr g h) (k : ℕ) :
    keptByFragments keptFrag k w ⊆ menu g := by
  induction w with
  | nil => simp [keptByFragments]
  | cons f w ih =>
    cases f with
    | hold h => simpa [keptByFragments,keptFrag] using ih
    | draw i =>
      change ({recOf i} : Finset (ℕ × Bool)) ∪ _ ⊆ _
      apply Finset.union_subset
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · exact ih

private theorem fits {g h : ℕ} (w : Word Fr g h) (eps : NNReal) (C : ℕ → NNReal)
    (cap : eps * (2*g : ℕ) ≤ C g) : calibration eps g (resource g ⟨h,w⟩) ≤ C g := by
  have h1 := Finset.card_le_card (contained w g)
  have h2 : (menu g).card ≤ 2*g :=
    (Finset.card_image_le).trans (by simp [Rd,Nat.mul_comm])
  apply le_trans _ cap
  apply mul_le_mul_of_nonneg_left _ bot_le
  exact_mod_cast h1.trans h2

theorem nextDraw {g h : ℕ} (p : Word Fr g h) {x : StM m g} {a : StM m h}
    (u : Executes (stepM m) p x a) (eps : NNReal) (C : ℕ → NNReal)
    (cap : eps * (2*g : ℕ) ≤ C g) (i : Rd h) :
    CtM m eps C g x ⟨h,p.append (.single (.draw i))⟩ ↔ readAgainst (m.outs h a.1) i = true := by
  constructor
  · rintro ⟨⟨z,go⟩,_⟩
    obtain ⟨v,pre,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp go
    rwa [← deterministic m p pre u]
  · intro hit
    exact ⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨a,u,_,⟨rfl,hit⟩,rfl⟩⟩,fits _ _ _ cap⟩

/-- Two histories, with their own original prefixes already executed. If both
    accept a common word, a single common draw then distinguishes the prefixes
    plus the word plus the draw under the whole capacity guard. -/
theorem everyCommonWord {g h k : ℕ} (p r : Word Fr g h) (w : Word Fr h k) {s : StM m g}
    {x y : StM m h} {a b : StM m k} (px : Executes (stepM m) p s x)
    (ry : Executes (stepM m) r s y) (u : Executes (stepM m) w x a) (v : Executes (stepM m) w y b)
    (mix : mixed (m.outs h x.1) (m.outs h y.1)) (eps : NNReal) (C : ℕ → NNReal)
    (cap : eps * (2*g : ℕ) ≤ C g) :
    ∃ i : Rd k, ¬ (CtM m eps C g s ⟨k,(p.append w).append (.single (.draw i))⟩ ↔
                   CtM m eps C g s ⟨k,(r.append w).append (.single (.draw i))⟩) := by
  obtain ⟨i,d⟩ := relativeDistinction (survives m w u v mix)
  have a' := (executes_append _ _ _ _ _).mpr ⟨x,px,u⟩
  have b' := (executes_append _ _ _ _ _).mpr ⟨y,ry,v⟩
  refine ⟨i,?_⟩
  rw [nextDraw m _ a' eps C cap i,nextDraw m _ b' eps C cap i]
  cases h1 : readAgainst (m.outs k a.1) i <;> cases h2 : readAgainst (m.outs k b.1) i <;> simp_all

theorem twoPairs (b : Bool) (s : Bool) :
    readAgainst (offered b) ((0 : Fin 3),s) = true ∧
    readAgainst (offered b) ((2 : Fin 3),s) = !(readAgainst (offered b) ((1 : Fin 3),s)) := by
  cases b <;> cases s <;> decide

theorem mixedInputs : mixed (offered false) (offered true) := by
  exact ⟨⟨0,by decide⟩,2,by decide⟩

private theorem paints (o : Outs n) : (loadFromBlank o).act (fun _ => false) = o := by
  funext ⟨i,b⟩
  cases b <;> cases h : o (i,false) <;> cases j : o (i,true) <;>
    simp [Hold.act,loadFromBlank,mono,h,j]

theorem commonStart :
    ∃ base : StM m 3, base.2 = ∅ ∧ ∀ b : Bool, ∃ endState : StM m 3,
      Executes (stepM m) (make b) base endState ∧ endState.2 = ∅ ∧ m.outs 3 endState.1 = offered b ∧
      resource 3 ⟨3,make b⟩ = ∅ := by
  obtain ⟨root,blank⟩ := m.every 3 (fun _ => false)
  refine ⟨(root,∅),rfl,fun b => ⟨(m.act 3 (loadFromBlank (offered b)) root,∅),?_,rfl,?_,?_⟩⟩
  · exact ⟨_,⟨rfl,by simp⟩,rfl⟩
  · rw [m.acts,blank,paints]
  · rfl

/-- On this original simultaneous representation any common executable proposal
    for erasure leaves a paid separator under the full six-output cap. -/
theorem exposedPair (eps : NNReal) (C : ℕ → NNReal) (cap : eps * 6 ≤ C 3) :
    ∃ (base x y : StM m 3),
      Executes (stepM m) (make false) base x ∧ Executes (stepM m) (make true) base y ∧
      m.outs 3 x.1 = offered false ∧ m.outs 3 y.1 = offered true ∧
      ∀ (w : Word Fr 3 3) (a b : StM m 3), Executes (stepM m) w x a →
        Executes (stepM m) w y b → ∃ i : Rd 3,
          ¬ (CtM m eps C 3 base ⟨3,((make false).append w).append (.single (.draw i))⟩ ↔
             CtM m eps C 3 base ⟨3,((make true).append w).append (.single (.draw i))⟩) := by
  obtain ⟨base,_,reach⟩ := commonStart m
  obtain ⟨x,hx,_,ex,_⟩ := reach false
  obtain ⟨y,hy,_,ey,_⟩ := reach true
  refine ⟨base,x,y,hx,hy,ex,ey,fun w a b u v => everyCommonWord m _ _ w hx hy u v ?_ eps C ?_⟩
  · rw [ex,ey]; exact mixedInputs
  · simpa using cap

/-- A particular one-record separator, before any proposed deleting word.
    Holds in either preparation have zero tariff. -/
theorem firstSeparator (eps : NNReal) (C : ℕ → NNReal) (cap : eps ≤ C 3) :
    let i : Rd 3 := (1,true)
    ∃ base : StM m 3,
      CtM m eps C 3 base ⟨3,(make false).append (.single (.draw i))⟩ ∧
      ¬CtM m eps C 3 base ⟨3,(make true).append (.single (.draw i))⟩ ∧
      ∀ b, calibration eps 3 (resource 3 ⟨3,(make b).append (.single (.draw i))⟩) = eps := by
  dsimp only
  let i : Rd 3 := (1,true)
  obtain ⟨base,_,go⟩ := commonStart m
  obtain ⟨x,hx,_,ox,_⟩ := go false
  obtain ⟨y,hy,_,oy,_⟩ := go true
  have cost (b : Bool) :
      calibration eps 3 (resource 3 ⟨3,(make b).append (.single (.draw i))⟩) = eps := by
    simp [make,Word.single,Word.append,calibration,resource,keptByFragments,keptFrag]
  have pos : readAgainst (m.outs 3 x.1) i = true := by rw [ox]; decide
  have neg : readAgainst (m.outs 3 y.1) i = false := by rw [oy]; decide
  refine ⟨base,⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨x,hx,_,⟨rfl,pos⟩,rfl⟩⟩,(cost false).le.trans cap⟩,?_,cost⟩
  rintro ⟨⟨z,e⟩,_⟩
  obtain ⟨v,p,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp e
  have h := deterministic m _ p hy
  subst v
  exact Bool.noConfusion (neg.symm.trans hit)

end Astra.HeldPairDeletion
