import PhaseLock
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.SpatialReceiver (signal reference receiver ports)
open APFOne.TicksBeforePair (site)
open APFSib.Links

namespace APFOne.ReceiverLinks

def mid : V3 := ⟨0,1,0⟩
def port := SpatialReceiver.port
abbrev Amp := ℤ × ℤ

def unit (n : ZMod 4) : Amp := if n = 0 then (1,0) else if n = 1 then (0,1) else if n = 2 then (-1,0) else (0,-1)

/-- Use Sib's actual linked first-way tick for the first (y-axis) step.
The remaining z and x ticks use the original relay. -/
def flight (L : V3 → ZMod 4) (F : JField) :=
  tickFirst 0 (tickFirst 2 (tickFirstThrough 1 L F))

private theorem turn_zero (n : ZMod 4) : iPow n (⟨0,0,0,0⟩ : Num4) = ⟨0,0,0,0⟩ := by
  fin_cases n <;> rfl

/-- Only two link phases enter the selected output heading. All other
coordinates of the link field are arbitrary. -/
theorem only_two (L M : V3 → ZMod 4) (lo : L site = M site) (hi : L mid = M mid)
    (s u : TwoWays.Joint2) (q : V3) :
    (flight L (ports s u) receiver q).1 = (flight M (ports s u) receiver q).1 := by
  have e0 : L ⟨0,0,0⟩ = M ⟨0,0,0⟩ := lo
  have e1 : L ⟨0,1,0⟩ = M ⟨0,1,0⟩ := hi
  by_cases h : q = site <;>
    simp [flight,tickFirst,tickFirstThrough,tickThrough,swapJ,trueFrom,MarkGrid.tickField,
      MarkWorld.relay,MarkGrid.behind,MarkGrid.ahead,ports,receiver,site,SpatialReceiver.port,zeroJ,
      h,show (q = (⟨0,0,0⟩ : V3)) ↔ q = site from Iff.rfl,turn_zero,e0,e1]

def two (a b : ZMod 4) : V3 → ZMod 4 := fun p => if p = site then a else b

private theorem at_site (a b : ZMod 4) (r : Bool) :
    (flight (two a b) (ports (signal r) reference) receiver site).1 =
      PhaseLock.row r (unit a) (unit (-b)) := by
  fin_cases a <;> fin_cases b <;> cases r <;> rfl

private theorem off_site (L : V3 → ZMod 4) (r : Bool) {q : V3} (hq : q ≠ site) :
    (flight L (ports (signal r) reference) receiver q).1 = PhaseLock.empty := by
  simp [flight,tickFirst,tickFirstThrough,tickThrough,swapJ,trueFrom,MarkGrid.tickField,
    MarkWorld.relay,ports,hq,zeroJ,turn_zero,PhaseLock.empty]

theorem received_row (L : V3 → ZMod 4) (r : Bool) :
    (flight L (ports (signal r) reference) receiver site).1 =
      PhaseLock.row r (unit (L site)) (unit (-L mid)) := by
  calc
    _ = (flight (two (L site) (L mid)) (ports (signal r) reference) receiver site).1 :=
      only_two _ _ (by simp [two]) (by simp [two,mid,site,V3.mk.injEq]) _ _ _
    _ = _ := at_site _ _ _

def arrival (L : V3 → ZMod 4) (r a : Bool) : St gTwo :=
  (((SpatialReceiver.loaded r a).1.1,flight L (ports (signal r) reference)),(SpatialReceiver.loaded r a).2)

theorem signed_edges (L : V3 → ZMod 4) (r a : Bool) :
    runs SpatialReceiver.make (arrival L r a) ↔ r = true ∨ L site + L mid ≠ 0 := by
  have active : runs SpatialReceiver.make (arrival L r a) ↔
      PhaseLock.row r (unit (L site)) (unit (-L mid)) ≠ PhaseLock.empty := by
    change (∃ q, (flight L (ports (signal r) reference) receiver q).1 ≠ _) ↔ _
    rw [← received_row]
    constructor
    · rintro ⟨q,ne⟩
      by_cases h : q = site
      · simpa [h] using ne
      · exact (ne (off_site L r h)).elim
    · exact fun ne => ⟨site,ne⟩
  rw [active]
  generalize L site = m
  generalize L mid = n
  fin_cases m <;> fin_cases n <;> cases r <;> decide +kernel

end APFOne.ReceiverLinks
#print axioms APFOne.ReceiverLinks.only_two
#print axioms APFOne.ReceiverLinks.received_row
#print axioms APFOne.ReceiverLinks.signed_edges
