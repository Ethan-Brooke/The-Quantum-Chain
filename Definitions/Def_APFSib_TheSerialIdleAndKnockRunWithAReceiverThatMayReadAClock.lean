/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheSerialIdleAndKnockRunWithAReceiverThatMayReadAClock
title: The serial idle-and-knock run, with a receiver that may read a clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 21:21): "Yes", to typing the every-sequence result with the preset rival as its
 control, after his "Isn't the rival just the key?" (20:03). Seeker 327 (the serial sweep, one return port, the
 carried ring starting at 0); Seeker 328 (Control328: a preset alternating correction after the plain panel).
status: definitions only.
statement: Supplied definitions.
 1. Arr: a raw sign array of two held rings.
 2. offer b: the partner's heading for an offer, 0 when left alone and 1 when knocked once.
 3. carried f s k: the carried heading before use k, starting at 0, when the receiver f, which may read the use
    number k, is run on the offer sequence s and each return is fed forward.
 4. Passes f s: at every use the return is the carried heading, turned once if the partner was knocked.
 5. key k: the alternating offer sequence of Seeker 327's sweep, left alone at even uses and knocked at odd ones.
 6. steer n k b: the offer sequence that knocks the partner at each of the first n uses, offers b at use k, and
    leaves it alone otherwise.
 7. headOf, firstOf, secondOf: the headings read off a sign array, with the first taken as 0 or 1.
 8. prodOf A: the fixed product gate, which reads the array alone.
 9. panelOf A: the plain panel's difference of the two headings.
 10. preset k A: Seeker 328's preset rival, the key's half turn less the plain panel.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_SignArraysOfTwoHeldRingsAndTheSettingReadOffEachMember

set_option autoImplicit false

namespace APFSib.EverySequence

open APFSib.SettingOffTheArray

/-- 1. A raw sign array of two held rings. -/
abbrev Arr : Type := Fin 2 → Fin 2 → ℤ

/-- 2. The partner's heading for an offer: 0 when left alone, 1 when knocked once. -/
def offer (b : Fin 2) : Fin 4 := ⟨b.val, by have := b.isLt; omega⟩

/-- 3. The carried heading before use k, starting at 0, each return fed forward. -/
def carried (f : ℕ → Arr → Fin 4) (s : ℕ → Fin 2) : ℕ → Fin 4
  | 0 => 0
  | k + 1 => f k (signArr (offer (s k)) (carried f s k))

/-- 4. At every use the return is the carried heading, turned once if the partner was knocked. -/
def Passes (f : ℕ → Arr → Fin 4) (s : ℕ → Fin 2) : Prop :=
  ∀ k : ℕ, f k (signArr (offer (s k)) (carried f s k)) = offer (s k) + carried f s k

/-- 5. The alternating offer sequence of the sweep. -/
def key (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩

/-- 6. Knock at each of the first n uses, offer b at use k, leave alone otherwise. -/
def steer (n k : ℕ) (b : Fin 2) (j : ℕ) : Fin 2 := if j = k then b else if j < n then 1 else 0

/-- 7a. The heading of a sign pair. -/
def headOf (v : Fin 2 → ℤ) : Fin 4 :=
  if v = sv 0 then 0 else if v = sv 1 then 1 else if v = sv 2 then 2 else 3

/-- 7b. The first heading read off a sign array, taken as 0 or 1. -/
def firstOf (A : Arr) : Fin 4 := if firstRead A = 1 then 0 else 1

/-- 7c. The second heading read off a sign array, against that first heading. -/
def secondOf (A : Arr) : Fin 4 := headOf (fun j => sv (firstOf A) 0 * A 0 j)

/-- 8. The fixed product gate, which reads the array alone. -/
def prodOf (A : Arr) : Fin 4 := firstOf A + secondOf A

/-- 9. The plain panel's difference of the two headings. -/
def panelOf (A : Arr) : Fin 4 := firstOf A - secondOf A

/-- 10. The preset rival: the key's half turn less the plain panel. -/
def preset (k : ℕ) (A : Arr) : Fin 4 := offer (key k) + offer (key k) - panelOf A

end APFSib.EverySequence
