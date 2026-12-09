import ReferenceEmitter
import SpatialReceiver

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.ReferenceEmitter (Book Marks port pose put key address chunk sample)

namespace APFOne.SpatialTransport

/- Paper 6's integer relay and first-way filter are the only spatial actions.
Paper 1 Supplement v9.28 fixes the whole bill, Paper 5 v7.33 requires actual
relative recombination, and Paper 37 v0.17 requires an actual admitted output.
Consulted the parked fp4_process_defender.py and the prior TicksBeforePair,
ReferenceEmitter, SpatialReceiver and PortExchange sources. A single grid's
two coordinates are explicitly distinguished from two original owner grids. -/

def src (outward : Bool) : V3 := if outward then site else port
def dst (outward : Bool) : V3 := if outward then port else site
def bend (outward : Bool) : V3 := if outward then ⟨-1,1,-1⟩ else ReferenceEmitter.mid
def upper (v : Num4) : TwoWays.Joint2 := (v,⟨0,0,0,0⟩)
def lower (v : Num4) : TwoWays.Joint2 := (⟨0,0,0,0⟩,v)
def quarter (outward : Bool) (v : Num4) : Num4 :=
  if outward then ⟨v.x,-v.r,v.z,-v.y⟩ else TwoWays.quarter v

def transfer (outward : Bool) :=
  (chunk (bend outward) false).append (chunk (dst outward) true)

theorem two_samples (outward : Bool) (v : Num4) :
    sample (src outward) (bend outward) false (upper v) = lower (quarter outward v) ∧
    sample (bend outward) (dst outward) true (lower (quarter outward v)) = upper v := by
  cases outward <;> cases v <;> constructor <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [src,dst,bend,ReferenceEmitter.mid,port,site,sample,upper,lower,quarter,TwoWays.quarter,
      TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,MarkGrid.ahead,MarkGrid.behind,
      onlyAtJ,V3.mk.injEq,zeroJ,TwoWays.gainFirst]

private theorem nonzero_samples (outward : Bool) (v : Num4) (nz : v ≠ ⟨0,0,0,0⟩) :
    lower (quarter outward v) ≠ zeroJ ∧ upper v ≠ zeroJ := by
  rcases v with ⟨r,x,y,z⟩
  cases outward <;> simp [upper,lower,quarter,TwoWays.quarter,zeroJ,Num4.mk.injEq] at nz ⊢ <;> tauto

private theorem row_away (fromPos : V3) (j : TwoWays.Joint2) (p q : V3) (off : q ≠ site) :
    TicksBeforePair.lap (onlyAtJ fromPos site j) p q = zeroJ := by
  simp [TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,onlyAtJ,off,zeroJ]

private theorem stage (b : Book) (m : Marks) (fromPos toPos : V3) (s : Bool) (j k : TwoWays.Joint2)
    (atSite : sample fromPos toPos s j = k) (nz : k ≠ zeroJ) :
    Executes step (chunk toPos s) (pose b m fromPos j) (pose (put b toPos s) m toPos k) := by
  let F := TicksBeforePair.lap (onlyAtJ fromPos site j)
  let x : St gTwo := ((b,F),m)
  have flown : Executes step TicksBeforePair.ticks (pose b m fromPos j) x :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have exactHere : TwoWays.gainFirst s (F toPos site) = k := by
    change sample fromPos toPos s j = k
    exact atSite
  have nzRow : TwoWays.gainFirst s (F toPos site) ≠ zeroJ := fun e => nz (exactHere.symm.trans e)
  have active : runs (ReferenceEmitter.make toPos s) x := by
    change ∃ q, TwoWays.firstOpen s (F toPos q)
    refine ⟨site,?_⟩
    cases s <;> intro eq <;> apply nzRow <;> simp [TwoWays.gainFirst,eq,zeroJ]
  have shape : madeFirstF toPos s F = onlyAtJ toPos site k := by
    funext p q
    by_cases hp : p = toPos
    · subst p
      by_cases hq : q = site
      · subst q
        calc madeFirstF toPos s F toPos site = TwoWays.gainFirst s (F toPos site) := by simp [madeFirstF]
             _ = k := exactHere
             _ = onlyAtJ toPos site k toPos site := by simp [onlyAtJ]
      · rw [show madeFirstF toPos s F toPos q = TwoWays.gainFirst s (F toPos q) by simp [madeFirstF],
          show F toPos q = zeroJ from row_away fromPos j toPos q hq]
        cases s <;> simp [onlyAtJ,hq,TwoWays.gainFirst,zeroJ]
    · simp [madeFirstF,onlyAtJ,hp]
  have written : step gTwo gTwo (ReferenceEmitter.make toPos s) x (pose (put b toPos s) m toPos k) :=
    ⟨active,Prod.ext (Prod.ext rfl shape.symm) rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,flown,_,written,rfl⟩

def finalBook (outward : Bool) (b : Book) := put (put b (bend outward) false) (dst outward) true

/-- The full field is one pulse moving from one named spatial coordinate
to another, with precisely the same four raw amplitude coordinates. -/
theorem exact_transfer (outward : Bool) (b : Book) (m : Marks) (v : Num4) (nz : v ≠ ⟨0,0,0,0⟩) :
    let x := pose b m (src outward) (upper v)
    let y := pose (finalBook outward b) m (dst outward) (upper v)
    Executes step (transfer outward) x y ∧ x.1.2 (dst outward) site = zeroJ ∧
    y.1.2 (src outward) site = zeroJ ∧ y.1.2 (dst outward) site = upper v ∧
    (∀ p q, (p,q) ≠ (dst outward,site) → y.1.2 p q = zeroJ) ∧ y.2 = x.2 := by
  dsimp only
  obtain ⟨one,two⟩ := two_samples outward v
  obtain ⟨n1,n2⟩ := nonzero_samples outward v nz
  have run := (executes_append step _ _ _ _).mpr
    ⟨_,stage b m _ _ false _ _ one n1,stage (put b (bend outward) false) m _ _ true _ _ two n2⟩
  have apart : src outward ≠ dst outward := by cases outward <;> decide +kernel
  refine ⟨run,?_,?_,?_,?_,rfl⟩
  · simp [pose,onlyAtJ,Ne.symm apart]
  · simp [pose,onlyAtJ,apart]
  · simp [pose,onlyAtJ]
  · intro p q off
    simp [pose,onlyAtJ,show ¬(p = dst outward ∧ q = site) from fun h => off (Prod.ext h.1 h.2)]

/-- The two record addresses are the only changes to the book. -/
theorem spectators (outward : Bool) (b : Book) (r : TiedGrid.Rc)
    (hm : r ≠ key (bend outward) false) (ht : r ≠ key (dst outward) true) :
    finalBook outward b r = b r := by
  simp [finalBook,put,Function.update_of_ne ht,Function.update_of_ne hm]

theorem price (outward : Bool) :
    charge (transfer outward) = {address (bend outward) false,address (dst outward) true} := by
  rw [transfer,charge_append,ReferenceEmitter.chunk_price,ReferenceEmitter.chunk_price]
  simp

/-- On the actual emitter the first turn/capture reuses its pre-existing
midpoint record. The grid book and entire modulator memory stay literal. -/
theorem reused_midpoint (a : Bool) :
    let x := ReferenceEmitter.endState a
    let k := lower (quarter false ReferenceEmitter.reference.1)
    Executes step (chunk ReferenceEmitter.mid false) x (pose x.1.1 x.2 ReferenceEmitter.mid k) := by
  dsimp only
  let x := ReferenceEmitter.endState a
  have known : x.1.1 (key ReferenceEmitter.mid false) = true := (ReferenceEmitter.recorded a).2.2.1
  have unchanged : put x.1.1 ReferenceEmitter.mid false = x.1.1 := by
    funext r
    by_cases h : r = key ReferenceEmitter.mid false
    · subst r
      rw [put,Function.update_self,known]
    · exact Function.update_of_ne h _ _
  have go := stage x.1.1 x.2 port ReferenceEmitter.mid false (upper ReferenceEmitter.reference.1)
    (lower (quarter false ReferenceEmitter.reference.1)) (two_samples false _).1 (by decide +kernel)
  rw [unchanged] at go
  exact go

def output (a : Bool) := pose (finalBook false (ReferenceEmitter.endState a).1.1)
  (ReferenceEmitter.endState a).2 site ReferenceEmitter.reference

def donorHistory (a : Bool) := (ReferenceEmitter.network a).append (transfer false)

theorem donor_run (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) :
    Executes step (donorHistory a) (RouteService.start GeometricService.source) (output a) := by
  obtain ⟨_,_,before,_,_⟩ := ReferenceEmitter.attached C hc hr a
  have after := (exact_transfer false (ReferenceEmitter.endState a).1.1 (ReferenceEmitter.endState a).2
    ReferenceEmitter.reference.1 (by decide +kernel)).1
  exact (executes_append step _ _ _ _).mpr ⟨_,before,after⟩

theorem donor_bill (a : Bool) :
    resource gTwo ⟨gTwo,donorHistory a⟩ = insert (address site true) (resource gTwo ⟨gTwo,ReferenceEmitter.network a⟩) ∧
    calibration gTwo (resource gTwo ⟨gTwo,donorHistory a⟩) = 6 := by
  have old := ReferenceEmitter.total_bill a
  have midIn : address ReferenceEmitter.mid false ∈ resource gTwo ⟨gTwo,ReferenceEmitter.network a⟩ := by
    rw [old.1]
    exact Finset.mem_insert_self _ _
  have newAt : address site true ∉ resource gTwo ⟨gTwo,ReferenceEmitter.network a⟩ := by
    rw [old.1,ServingMotion.original_records]
    intro h
    rcases Finset.mem_insert.mp h with same | h
    · exact (by decide +kernel : address site true ≠ address ReferenceEmitter.mid false) same
    rcases Finset.mem_insert.mp h with same | h
    · exact (by decide +kernel : address site true ≠ address port true) same
    rcases Finset.mem_union.mp h with grid | marks
    · obtain ⟨_,hm,e⟩ := Finset.mem_map.mp grid
      obtain rfl := Finset.mem_singleton.mp hm
      cases e
    · obtain ⟨_,_,e⟩ := Finset.mem_map.mp marks
      cases e
  have bill : resource gTwo ⟨gTwo,donorHistory a⟩ =
      insert (address site true) (resource gTwo ⟨gTwo,ReferenceEmitter.network a⟩) := by
    change charge ((ReferenceEmitter.network a).append (transfer false)) = _
    rw [charge_append,price]
    change (resource gTwo ⟨gTwo,ReferenceEmitter.network a⟩ ∪ {address ReferenceEmitter.mid false,
      address site true}) = _
    ext r
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inr h
      · exact Or.inr (h ▸ midIn)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  refine ⟨bill,?_⟩
  rw [bill]
  have was := old.2
  unfold calibration at was ⊢
  rw [Finset.card_insert_of_notMem newAt,Nat.cast_add,Nat.cast_one,was]
  norm_num

theorem donor_full_task (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (a : Bool) :
    (∀ t ∈ (alignTwo C hr site).carried, t.val (APFB01.physicalClass (InClass C gTwo) (output a)) = true) ∧
    (InClass C gTwo (RouteService.start GeometricService.source) ⟨gTwo,donorHistory a⟩ ↔ 4 ≤ C) := by
  let raw := pose (finalBook false (ReferenceEmitter.endState a).1.1) (LoadedResult.ctrl a).2
    site ReferenceEmitter.reference
  have held : raw.1.1 (pairKey site) = true := by rfl
  refine ⟨FamilyRepair.established C hr site raw held,?_⟩
  have capEq : cap C gTwo = C + 2 := rfl
  constructor
  · intro admit
    have room := admit.2
    rw [(donor_bill a).2,capEq] at room
    exact le_of_add_le_add_right (show (4 : NNReal) + 2 ≤ C + 2 from (by norm_num : (4 : NNReal) + 2 = 6) ▸ room)
  · intro room
    refine ⟨⟨_,donor_run C hc hr a⟩,?_⟩
    rw [(donor_bill a).2,capEq]
    calc (6 : NNReal) = 4 + 2 := by norm_num
         _ ≤ C + 2 := add_le_add room le_rfl

/-- These six empty-charge ticks alone put no packet at the new port.
The first flight has an explicit additional occupied corner before filtering. -/
theorem bare_flight (outward : Bool) :
    let F := onlyAtJ (src outward) site ReferenceEmitter.reference
    let spill : V3 := if outward then ⟨1,1,1⟩ else ⟨1,3,1⟩
    TicksBeforePair.lap F spill site = ReferenceEmitter.reference ∧
    TicksBeforePair.lap (TicksBeforePair.lap F) (dst outward) site = zeroJ := by
  cases outward <;> exact ⟨rfl,rfl⟩

/-- The last filter on this route eliminates all other first-way positions
on the same grid, even when the input has an arbitrary spectator field. -/
theorem outside_final_cut (p : V3) (s : Bool) (x y : St gTwo) (write : step gTwo gTwo (ReferenceEmitter.make p s) x y)
    (t q : V3) (off : t ≠ p) : y.1.2 t q = zeroJ := by
  rw [write.2]
  change madeFirstF p s x.1.2 t q = zeroJ
  simp [madeFirstF,off]

/-- Therefore the literal receiver loading, which must keep the independently
served nonzero signal at the origin, is not the endpoint of this final filter. -/
theorem cannot_load_preserving_signal (r a : Bool) (x : St gTwo) :
    ¬ step gTwo gTwo (ReferenceEmitter.make port true) x (SpatialReceiver.loaded r a) := by
  intro write
  have lost := outside_final_cut port true x _ write site site (by decide +kernel)
  cases r <;> cases a <;> contradiction

theorem transfer_cannot_load_preserving_signal (r a : Bool) (x : St gTwo) :
    ¬ Executes step (transfer true) x (SpatialReceiver.loaded r a) := by
  intro go
  obtain ⟨_,_,last⟩ := (executes_append step _ _ _ _).mp go
  obtain ⟨_,_,single⟩ := (executes_append step _ _ _ _).mp last
  obtain ⟨z,write,rest⟩ := single
  change z = SpatialReceiver.loaded r a at rest
  rw [rest] at write
  exact cannot_load_preserving_signal r a _ write

end APFOne.SpatialTransport
#print axioms APFOne.SpatialTransport.two_samples
#print axioms APFOne.SpatialTransport.exact_transfer
#print axioms APFOne.SpatialTransport.spectators
#print axioms APFOne.SpatialTransport.reused_midpoint
#print axioms APFOne.SpatialTransport.donor_run
#print axioms APFOne.SpatialTransport.donor_bill
#print axioms APFOne.SpatialTransport.donor_full_task
#print axioms APFOne.SpatialTransport.bare_flight
#print axioms APFOne.SpatialTransport.transfer_cannot_load_preserving_signal
