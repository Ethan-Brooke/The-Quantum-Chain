/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_the_exposed_row_test_passes_through_each_actual_free_second_tick
title: An exposed first row forces a one-place origin for the second flight and a missing corner at its unique front
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: An exposed first row forces a one-place origin for the second flight and a missing corner at its unique front. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheMirrorSiteMapOnBothRowsOfTheOriginalField

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.TicksBeforePair (site)
open Complex (I)
noncomputable section

theorem zeroRead (J : Joint2) : (toC J.1,toC J.2) = (0 : Face) ↔ J = zeroJ := by
  have z (x : Num4) : toC x = 0 ↔ x = ⟨0,0,0,0⟩ := by
    obtain ⟨a,b,c,d⟩ := x
    simp [toC, Prod.ext_iff, Complex.ext_iff,and_assoc]
  change (toC J.1,toC J.2) = ((0 : C2),(0 : C2)) ↔ _
  rw [Prod.mk.injEq,z,z]
  rw [Prod.ext_iff]; rfl

theorem tickReads (k : Fin 3) (F : JField) :
    see (tickSecond k F) = move k (see F) := by
  funext p q
  ext <;> simp [see,move,tickSecond,cTick,tickField,toC,relay,cRelay] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

theorem firstPart {F : JField} {P : Prop} (f : rim (flip F) ∨ thin (flip F) ∨ P)
    (a : stays (see F)) (u : both (see F)) : P := by
  have off (p q : V3) (n : p ≠ site) : F p q = zeroJ := (zeroRead _).mp (a p q n)
  obtain ⟨⟨q,h⟩,⟨v,g⟩⟩ := u
  have one (b : Bool) (e : ∀ r, column b (flip F r site)) : False := by
    cases b
    · obtain ⟨a1,a2,a3,a4⟩ := show (F site q).1.r = 0 ∧ (F site q).1.x = 0 ∧
          (F site q).1.y = 0 ∧ (F site q).1.z = 0 from e q
      exact h (by simp [see,toC,a1,a2,a3,a4])
    · obtain ⟨a1,a2,a3,a4⟩ := show (F site v).2.r = 0 ∧ (F site v).2.x = 0 ∧
          (F site v).2.y = 0 ∧ (F site v).2.z = 0 from e v
      exact g (by simp [see,toC,a1,a2,a3,a4])
  have live : flip F q site ≠ zeroJ := by
    intro z
    have e : F site q = zeroJ := congrArg swapJ z
    exact h (by simp [see,e,toC,zeroJ])
  rcases f with (gone|⟨r,x,w,c,_⟩)|⟨x,b,z,c⟩|t
  · exact (live (gone q site)).elim
  · have hx : x = site := by
      by_contra n
      exact w (by simp [flip,off x r n,swapJ,zeroJ])
    subst x; exact (one true c).elim
  · have hx : site = x := by
      by_contra n
      exact live (z q site n)
    subst x; exact (one b c).elim
  exact t

theorem firstOpen {F : JField} {k : Fin 3} (f : form k F)
    (a : stays (see F)) (u : both (see F)) : Trail k F := firstPart f a u

theorem rimMore {F : JField} {k : Fin 3} (h : Trail k F) : rim (tickSecond (k+1) F) := by
  induction h with
  | side _ a => exact sideStep a _
  | pair => exact pairStep _ _ _ _ _
  | more _ ih => exact nextRim ih _

theorem frontier {F : JField} {k : Fin 3} (h : Trail k F)
    (a : stays (see F)) (q : V3) (z : high (see F) q) :
    (see F site q).1.1 = 0 ∨ (see F site q).1.2 = 0 := by
  have simple (G : JField) (c : clean (G site q)) :
      (see G site q).1.1 = 0 ∨ (see G site q).1.2 = 0 := by
    rcases c.1 with ⟨r,x⟩|⟨y,w⟩
    · exact Or.inl (by simp [see,toC,r,x])
    exact Or.inr (by simp [see,toC,y,w])
  have edge (G : JField) (s : rim G) (u : stays (see G)) (t : high (see G) q) :
      clean (G site q) := by
    by_cases w : G site q = zeroJ
    · simp [w,zeroJ,clean]
    rcases s with off|⟨p,v,g,c,b⟩
    · exact (w (off site q)).elim
    have ep : p = site := by
      by_contra n
      exact g ((zeroRead _).mp (u p v n))
    subst p
    have eq : v = q := by
      by_contra n
      have e : height q ≤ height v := le_of_not_gt (fun lt => w (b site q lt))
      exact g ((zeroRead _).mp (t v e n))
    subst v
    exact fromCol (c site)
  apply simple
  cases h with
  | side _ s =>
    obtain ⟨v,_,e,c⟩ := s
    by_cases w : q = v
    · subst v; exact fromCol (c site)
    simp [e site q w,clean,zeroJ]
  | pair _ p v b J =>
    unfold onlyAtJ
    split <;> cases b <;> simp [clean,gainPair,zeroJ]
  | more t => exact edge _ (rimMore t) a z

end

end Seeker.Mirror209
