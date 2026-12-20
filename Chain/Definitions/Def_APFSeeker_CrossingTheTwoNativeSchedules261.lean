/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_CrossingTheTwoNativeSchedules261
title: Ordered grid fragments and ordered mark fragments with every coupled knock retained on the mark path
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Ordered grid fragments and ordered mark fragments with every coupled knock retained on the mark path. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_choice_of_which_contact_to_pair_with_a_clock_is_extra_information
import Theorems.Thm_APFSeeker_every_successful_prefix_preserving_the_incoming_grid_and_book_leaves_both_clocks

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

/-- Retain every grid fragment. It can run with any fixed mark context. -/
def gridPath (b : MCtx) : {g h : Ctx} → Word Fr g h → Word Fr (g.1,b) (h.1,b)
  | _, _, .nil _ => .nil _
  | _, _, .cons (.grid _ f) w => .cons (.grid b f) (gridPath b w)
  | _, _, .cons (.marks _ _) w => let rest := gridPath b w; rest
  | _, _, .cons (.knockBoth _) w => gridPath b w

/-- Keep all mark wires, positive reads and actual coupled knocks in order. -/
def markPath (a : GCtx) : {g h : Ctx} → Word Fr g h → Word Fr (a,g.2) (a,h.2)
  | _, _, .nil _ => .nil _
  | _, _, .cons (.grid _ _) w => let rest := markPath a w; rest
  | _, _, .cons (.marks _ f) w => .cons (.marks a f) (markPath a w)
  | _, _, .cons (.knockBoth _) w => .cons (.knockBoth a) (markPath a w)

def turns : {g h : Ctx} → Word Fr g h → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (.knockBoth _) w => turns w + 1
  | _, _, .cons (.marks _ _) w => turns w
  | _, _, .cons (.grid _ _) w => turns w

def shift (t : TiedGrid.St) : TiedGrid.St := (t.1,turnField t.2)

def spin (n : ℕ) {g : Ctx} (s : St g) : St g := (shift^[n] s.1,s.2)

/-- The first word supplies grid operations and the second supplies mark operations. -/
def splice (u v : W) : W := (gridPath gTwo.2 u).append (markPath gTwo.1 v)

def balance (u v : W) (x y z : Room) : Prop :=
  spin (turns u) z = spin (turns v) (mix x y)

end Seeker.Cross261
