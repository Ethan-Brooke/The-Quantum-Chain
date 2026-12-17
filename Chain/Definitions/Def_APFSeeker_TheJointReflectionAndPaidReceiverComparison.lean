/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_TheJointReflectionAndPaidReceiverComparison
title: The simultaneous reflection and a comparison using the actual three spent addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The simultaneous reflection and a comparison using the actual three spent addresses. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_complete_exchange_also_misses_the_three_key_receiver_in_either_order
import Theorems.Thm_APFSeeker_the_full_second_way_returns_at_home_by_one_scalar_without_leakage_to_the_other_heading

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

def rightR (b : Fin 3) (F : JField) : JField := fun p q =>
  (reflectAt b (fun t => (F p t).1) q, reflectAt b (fun t => (F p t).2) q)

def leftR (a : Fin 3) (F : JField) := Mirror209.flip (rightR a (Mirror209.flip F))

def reflect (g : GCtx) (F : JField) := leftR g.1 (rightR g.2 F)

def together (F G : JField) : JField := fun p q =>
  (nadd (F p q).1 (G p q).1, nadd (F p q).2 (G p q).2)

def hidden (g : GCtx) (F : JField) : Prop := reflect g F = F

def related (v : ℤ × ℤ) (g : GCtx) (F G : JField) : Prop :=
  ∃ E, hidden g E ∧ F = together (field v G) E

def matchRoom (v : ℤ × ℤ) {g : Ctx} (x y : St g) : Prop :=
  x.1.1 = y.1.1 ∧ x.2 = y.2 ∧ related v g.1 x.1.2 y.1.2

def inView (x y : Room) : Prop :=
  ∀ {t : Ctx} (w : Word Fr gTwo t), charge w ⊆ keys →
    ((∃ z, Executes step w x z) ↔ (∃ z, Executes step w y z)) ∧
    ∀ z u, Executes step w x z → Executes step w y u → z.1.1 = u.1.1 ∧ z.2 = u.2

def replaceGrid (x : Room) (F : JField) : Room := ((x.1.1,F),x.2)
def coef (d : ℤ) (q : V3) : ℤ := if Coupling.height q % 4 < 2 then d else -d

def cross (d : ℤ) (u : Num4) : Num4 := ⟨-d*u.z,d*u.y,-d*u.x,d*u.r⟩
def extra (d : ℤ) (F : JField) : JField := fun p q =>
  (cross (coef d q) (F p q).1,cross (coef d q) (F p q).2)

def signed (c d : ℤ) (x : Room) : Room :=
  replaceGrid x (together (field (c,0) x.1.2) (extra d x.1.2))
end

end Seeker.Profile210
