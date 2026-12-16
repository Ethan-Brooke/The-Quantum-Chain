/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_the_three_literal_signed_targets_have_the_same_paid_readings_as_the_served_flight
title: Both signed orders and the site alone have the paid readings of the corresponding original rooms for nonzero straight coefficient
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: Both signed orders and the site alone have the paid readings of the corresponding original rooms for nonzero straight coefficient. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_every_typed_three_key_continuation_sees_only_the_opposed_part_of_the_joint_reflection
import Theorems.Thm_APFSeeker_the_count_sign_puts_the_exchange_in_the_hidden_part_of_the_served_field

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.WeylStep APFOne.DiracWalk
open APFOne.LoadedInlet (fly)
open Complex (I)

theorem seesSigned (x : Room) (c d : ℤ) :
    see (signed c d x).1.2 = mix c d (see x.1.2) := by
  funext p q
  have h : (coef d q : ℂ) = (d : ℂ) * signAt q := by
    unfold coef signAt
    split <;> simp
  ext <;> simp [signed,replaceGrid,together,field,joint,num,cmul,nadd,extra,cross,see,toC,mix,spin,h] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem seesFlight (x : Room) :
    see (move91 x).1.2 = round (see x.1.2) := by
  change see (tickSecond 0 (tickSecond 2 (tickSecond 1 x.1.2))) = _
  rw [tickReads,tickReads,tickReads]
  rfl

theorem liftThree {x y : Room} {v : ℤ × ℤ} (h : matchRoom v (g := gTwo) x y) :
    matchRoom v (g := gTwo) (move91 x) (move91 y) := by
  have a : related v (0,1) (tickSecond 1 x.1.2) (tickSecond 1 y.1.2) :=
    second (a := 0) (b := 0) h.2.2
  exact ⟨h.1,h.2.1,second (b := 2) (second (b := 1) a)⟩

theorem target (c d : ℤ) :
    see (signed c d served).1.2 = mix c d initial ∧
    see (signed c d (move91 served)).1.2 = mix c d (round initial) ∧
    see (move91 (signed c d served)).1.2 = round (mix c d initial) := by
  rw [seesFlight (signed c d served),seesSigned,seesSigned,free,ground]
  exact ⟨rfl,rfl,rfl⟩

theorem compare (c d : ℤ) (nc : c ≠ 0) :
    inView (signed c d served) served ∧
    inView (signed c d (move91 served)) (move91 served) ∧
    inView (move91 (signed c d served)) (move91 served) := by
  have a : matchRoom (c,0) (g := gTwo) (signed c d served) served := by
    refine ⟨rfl,rfl,extra d served.1.2,?_,rfl⟩
    rw [ground]
    apply evenPiece _ _ skewStart
    intro p q h
    have k : q ≠ site := by intro e; subst q; exact h rfl
    simp [impulse,onlyAtJ,k]
  refine ⟨agreement nc a,agreement nc ?_,agreement nc (liftThree a)⟩
  refine ⟨rfl,rfl,extra d (move91 served).1.2,?_,rfl⟩
  change hidden (0,0) (extra d (fly served.1.2))
  rw [ground]
  exact evenPiece _ d (skewFlight _ skewStart) support
end

end Seeker.Profile210
