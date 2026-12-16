/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_same_opposed_writer_erases_the_hidden_exchange_after_any_number_of_later_free_rounds
title: A shared successful old writer gives the identical room for unit straight numerator after any delay and any one integer exchange
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: A shared successful old writer gives the identical room for unit straight numerator after any delay and any one integer exchange. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_signed_site_turn_is_hidden_from_every_paid_three_address_word_at_every_depth

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.TurnWriter
open APFOne.CornerScalar (joint num)
open APFPaper6.TwoWaysGrid (gainPair madePairF)
open APFPaper6.TwoWays (cmul)
open Seeker.Lineage091 (move91)

theorem delayed (n k : ℕ) (c d : ℤ) :
    matchRoom (c,0) (g := gTwo) (room101 k (signed c d (endpoint n))) (endpoint (n+k)) := by
  induction k with
  | zero => exact across n c d
  | succ j ih =>
    have t (x : Room) : room101 (j+1) x = move91 (room101 j x) := by
      unfold room101
      rw [Function.iterate_succ_apply']
      rfl
    rw [t,← Nat.add_assoc,forwardStep]
    exact liftThree ih

theorem oldErases {x y : Room} (h : matchRoom (1,0) (g := gTwo) x y) (z : Room) :
    Executes step old x z ↔ Executes step old y z := by
  have eq : gainPair false (x.1.2 site site) = gainPair false (y.1.2 site site) := by
    rw [(remade h.2.2).1]
    simp [joint,num,cmul]
  have ok : runs (writer site) x ↔ runs (writer site) y := by
    change gainPair false (x.1.2 site site) ≠ zeroJ ↔ gainPair false (y.1.2 site site) ≠ zeroJ
    rw [eq]
  have same : act (writer site) x = act (writer site) y := by
    refine Prod.ext (Prod.ext ?_ ?_) h.2.1
    · change Function.update x.1.1 (pairKey site) true = Function.update y.1.1 (pairKey site) true
      rw [h.1]
    · change madePairF site false x.1.2 = madePairF site false y.1.2
      unfold madePairF
      rw [eq]
  have e (x : Room) : Executes step old x z ↔ runs (writer site) x ∧ act (writer site) x = z := by
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨a,rfl⟩,rfl⟩
  rw [e,e,ok,same]

theorem erasure (n k : ℕ) (d : ℤ) (z : Room) :
    Executes step old (room101 k (signed 1 d (endpoint n))) z ↔
      Executes step old (endpoint (n+k)) z :=
  oldErases (delayed n k 1 d) z
end

end Seeker.Scope214
