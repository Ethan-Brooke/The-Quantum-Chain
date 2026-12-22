/-
name: APFVoid_with_one_more_key_a_word_that_gives_the_home_reference_back_still_gives_the_whole_starting_field_back
title: With one more key, a word that gives the home reference back still gives the whole starting field back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. With any one more address allowed, and any word, a field from the start is a turn of the start, or even, or in Seeker 126's
    form, or one heading made on the added key.
 2. If the reference is back at home, only the first is left, and it is the start.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheCasesAFieldCanBeInWithOneMoreKey
import Theorems.Thm_APFVoid_a_heading_made_at_home_never_comes_back_with_the_opposite_heading_there_so_it_is_not_the_home_reference
import Definitions.Def_APFVoid_OneSelectedHeadingOfOneWayFlownFromHome

set_option autoImplicit false

namespace Astra.FourInvariant093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open TwoWaysGrid (JField zeroJ gainPair madeF madeFirstF madeSecondF madePairF onlyAtJ)

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys)

open Astra.FixedReference093

open Astra.FourBranch093 (branch)

private theorem cornerTurn {d j} (h : corners d j) : corners d (turnJ j) := by
  obtain ⟨a,b,c,e⟩ := h
  simp only [corners,turnJ,turn_eq]
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem rotCorner {d j} (k : Fin 4) (h : corners d j) : corners d (turnJ^[k.val] j) := by
  fin_cases k
  · exact h
  · exact cornerTurn h
  · exact cornerTurn (cornerTurn h)
  · exact cornerTurn (cornerTurn (cornerTurn h))

private theorem nextRot (F : JField) (k : Fin 4) : turnField (rot k F) = rot (k+1) F := by
  funext p q
  fin_cases k
  · rfl
  · rfl
  · rfl
  · change turnJ (turnJ (turnJ (turnJ (F p q)))) = F p q
    apply Prod.ext <;> apply Num4.ext <;> simp [turnJ,turn_eq]

private theorem oneMasked (b s : Bool) (p : V3) (F : JField)
    (h : ∀ q, corners 0 (if b then F p q else F q p)) : evenField (madeF b p s F) := by
  intro x y
  cases b <;> cases s <;> by_cases h₁ : x=p <;> by_cases h₂ : y=p <;>
    have hx := h x <;> have hy := h y <;>
    simp_all [corners,madeF,madeFirstF,madeSecondF,TwoWays.gainFirst,TwoWays.gainSecond,
      MarkWorld.partOn,zeroJ]

private theorem pairMasked (s : Bool) (p : V3) (F : JField) (h : corners 0 (F p p)) :
    evenField (madePairF p s F) := by
  intro x y
  rcases h with ⟨a,b,c,d⟩
  by_cases atCell : x=p ∧ y=p <;> cases s <;>
    simp [madePairF,onlyAtJ,atCell,corners,gainPair,a,b,c,d,zeroJ]

theorem evenStep {g h : Ctx} (f : Fr g h) (x : St g) (e : evenField x.1.2) :
    evenField (act f x).1.2 := by
  have u : uniform x.1.2 := fun p q => ⟨0,e p q⟩
  cases f with
  | marks => exact e
  | knockBoth => exact fun p q => cornerTurn (e p q)
  | grid _ op =>
    cases op with
    | rd | rdPair => exact e
    | tick1 => exact (ticks u _).1
    | tick2 => exact (ticks u _).2
    | mk b p s => exact oneMasked b s p _ (fun q => by cases b <;> apply e)
    | mkPair p s => exact pairMasked s p _ (e p p)

local instance (a : Bool) (j : TwoWays.Joint2) : Decidable (Seeker.Phase126.axis a j) := by
  cases a <;> unfold Seeker.Phase126.axis <;> infer_instance

private theorem firstPair {B : JField} (atHome : B site site = home) (k : Fin 4) (s : Bool) :
    ∃ t, Seeker.Phase126.Valid t (madePairF site s (rot k B)) := by
  have whereAt : rot k B site site = turnJ^[k.val] home := congrArg (turnJ^[k.val]) atHome
  rw [madePairF,whereAt]
  have valid (d : Bool) (v : Fin 4) : ∃ t : Fin 4,
      Seeker.Phase126.axis (Seeker.Phase126.band (t.val : ℤ)) (gainPair d (turnJ^[v.val] home)) := by
    fin_cases v <;> cases d <;> decide +kernel
  obtain ⟨t,ht⟩ := valid s k
  exact ⟨(t.val : ℤ),Seeker.Phase126.single _ _ _ _ (by simpa [site,Seeker.Phase126.height] using ht)⟩

private theorem selected {r : TiedGrid.Rc} {e : Rec gTwo} (k : inlE gTwo r ∈ insert e keys) :
    r = oldPair ∨ inlE gTwo r = e := by
  rcases Finset.mem_insert.mp k with h | h
  · exact Or.inr h
  · left
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records] at h
    simpa [oldPair,inlE,inrE] using h

private theorem stepClass {g h : Ctx} (f : Fr g h) (x z : St g) {B A : JField} {e : Rec gTwo}
    (uni : uniform B) (atHome : B site site = home) (away : awayEven B)
    (fee : keptFrag gTwo g h f ⊆ insert e keys) (prior : classified e B x.1.2 A z.1.2 g.1) :
    classified e B (act f x).1.2 A (act f z).1.2 h.1 := by
  rcases prior with ⟨clock,k,hx,hz⟩ | ev | ⟨t,hv⟩ | ⟨b,s,extra,hb⟩
  · have un : uniform x.1.2 := by
      rw [hx]; intro p q; obtain ⟨d,v⟩ := uni p q; exact ⟨d,rotCorner k v⟩
    have off : awayEven x.1.2 := by
      rw [hx]; exact fun p q j => rotCorner k (away p q j)
    cases f with
    | marks => exact Or.inl ⟨clock,k,hx,hz⟩
    | knockBoth => exact Or.inl ⟨clock,_,(congrArg turnField hx).trans (nextRot B k),
        (congrArg turnField hz).trans (nextRot A k)⟩
    | @grid c _ m op =>
      cases op with
      | rd | rdPair => exact Or.inl ⟨clock,k,hx,hz⟩
      | tick1 => exact Or.inr (Or.inl (ticks un _).1)
      | tick2 => exact Or.inr (Or.inl (ticks un _).2)
      | mk w p a =>
        by_cases homeP : p=site
        · subst p
          have key := selected (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
          change TiedGrid.wayRec w c site a = oldPair ∨ inlE gTwo (TiedGrid.wayRec w c site a) = e at key
          change c=(0,0) at clock
          subst c
          rcases key with key | key
          · cases key
          · exact Or.inr (Or.inr (Or.inr ⟨w,a,key.symm,FourBranch093.reset w a _ _
                (by cases w <;> rfl)⟩))
        · exact Or.inr (Or.inl (oneMasked w a p x.1.2 (fun q => by
            cases w <;> apply off <;> simp [homeP])))
      | mkPair p a =>
        by_cases homeP : p=site
        · subst p
          have gr := firstPair atHome k a
          rw [← hx] at gr
          exact Or.inr (Or.inr (Or.inl gr))
        · exact Or.inr (Or.inl (pairMasked a p _ (off p p (by simp [homeP]))))
  · exact Or.inr (Or.inl (evenStep f x ev))
  · exact Or.inr (Or.inr (Or.inl (Seeker.Phase126.fragment f x hv)))
  · apply Or.inr; apply Or.inr; apply Or.inr
    refine ⟨b,s,extra,?_⟩
    cases f with
    | marks => exact hb
    | knockBoth => exact FourBranch093.turn hb
    | @grid c _ m op =>
      cases op with
      | rd | rdPair => exact hb
      | tick1 => exact FourBranch093.first hb
      | tick2 => exact FourBranch093.second hb
      | mk w p a =>
        rcases selected (r := TiedGrid.wayRec w c p a)
          (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _))) with key | key
        · cases key
        · rw [extra] at key
          change (Sum.inl (Sum.inl (w,p,TwoWays.axisOf w c,a)) : Rec gTwo) =
            Sum.inl (Sum.inl (b,site,TwoWays.axisOf b (0,0),s)) at key
          simp only [Sum.inl.injEq,Prod.mk.injEq] at key
          obtain ⟨rfl,rfl,phase,rfl⟩ := key
          exact FourBranch093.reset _ _ _ _ (phase.trans (by cases w <;> rfl))
      | mkPair p a =>
        rcases selected (r := TiedGrid.pairRec c p a)
          (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _))) with key | key
        · obtain ⟨i,j⟩ := c
          simp only [oldPair,TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at key
          obtain ⟨rfl,rfl,rfl,rfl⟩ := key
          exact FourBranch093.pair hb
        · rw [extra] at key
          cases key

theorem along {g h : Ctx} (w : Word Fr g h) (x z : St g) {B A : JField} {e : Rec gTwo}
    (uni : uniform B) (atHome : B site site = home) (away : awayEven B) (fee : charge w ⊆ insert e keys)
    (pr : classified e B x.1.2 A z.1.2 g.1) :
    classified e B (FieldContinuation.terminal w x).1.2 A (FieldContinuation.terminal w z).1.2 h.1 := by
  induction w with
  | nil => exact pr
  | cons f tail ih =>
    exact ih (act f x) (act f z) (Finset.Subset.trans Finset.subset_union_right fee)
      (stepClass f x z uni atHome away (Finset.Subset.trans Finset.subset_union_left fee) pr)

theorem fixed {e B F A G} (base : B site site = home) (ref : F site site = home)
    (cl : classified e B F A G (0,0)) : F = B ∧ G = A := by
  rcases cl with ⟨_,r⟩ | ev | grade | ⟨_,_,_,one⟩
  · exact FixedReference093.fixed base ref (Or.inl r)
  · exact FixedReference093.fixed base ref (Or.inr (Or.inl ev))
  · exact FixedReference093.fixed base ref (Or.inr (Or.inr grade))
  · exact (FourBranch093.excludes one ref).elim

end Astra.FourInvariant093
