/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheNativeExchangeForRegisteredLocalActions
title: Native exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, NativeExchange146.lean and its original source and build records.
statement: Defines native exchange data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_field_exchange_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (JField)

namespace Seeker.Exchange146

def cg (c : GCtx) : GCtx := (c.2,c.1)

def cx (g : Ctx) : Ctx := (cg g.1,g.2)

def keySwap : TiedGrid.Rc → TiedGrid.Rc
  | .inl (w,p,a,s) => .inl (!w,p,a,s)
  | .inr (p,a,b,s) => .inr (p,b,a,s)

def room {g : Ctx} (x : St g) : St (cx g) :=
  ((fun k => x.1.1 (keySwap k),flipField x.1.2),x.2)

def gridStep : {a b : GCtx} → TiedGrid.Fr a b → TiedGrid.Fr (cg a) (cg b)
  | _,_,.rd c w p s => .rd (cg c) (!w) p s
  | _,_,.mk c w p s => .mk (cg c) (!w) p s
  | _,_,.rdPair c p s => .rdPair (cg c) p s
  | _,_,.mkPair c p s => .mkPair (cg c) p s
  | _,_,.tick1 c => .tick2 (cg c)
  | _,_,.tick2 c => .tick1 (cg c)

def frag : {g h : Ctx} → Fr g h → Fr (cx g) (cx h)
  | _,_,.grid m f => .grid m (gridStep f)
  | _,_,.marks c f => .marks (cg c) f
  | _,_,.knockBoth c => .knockBoth (cg c)

def word : {g h : Ctx} → Word Fr g h → Word Fr (cx g) (cx h)
  | _,_,.nil g => .nil (cx g)
  | _,_,.cons f u => .cons (frag f) (word u)

end Seeker.Exchange146
