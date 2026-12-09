import DonorCalibration
import PrewriteReference

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.ReferenceEmitter (Book Marks mid port pose put key address chunk sample)
namespace APFOne.RemoteEmitter

abbrev Amp := ℤ × ℤ
def seed (a : Amp) := CornerScalar.joint (2*a.2,-2*a.1) TwoWays.singlet
def middle (a : Amp) : TwoWays.Joint2 :=
  (⟨0,0,0,0⟩,⟨-2*a.1,-2*a.2,2*a.2,-2*a.1⟩)
def packet (a : Amp) := PrewriteReference.formatRef (2*a.1,2*a.2)
def finalBook (b : Book) := put (put b mid false) port true

private theorem scaled_sample (a : Amp) (src dst : V3) (s : Bool) (j : TwoWays.Joint2) :
    sample src dst s (CornerScalar.joint a j) = CornerScalar.joint a (sample src dst s j) := by
  unfold ReferenceEmitter.sample TicksBeforePair.lap
  rw [CornerScalar.localized, (CornerScalar.tick a 1 _).1, (CornerScalar.tick a 2 _).1,
    (CornerScalar.tick a 0 _).1]
  cases s <;> simp [CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWays.gainFirst]

private theorem scaled_packets (a : Amp) :
    seed a = CornerScalar.joint a (seed (1,0)) ∧
    middle a = CornerScalar.joint a (middle (1,0)) ∧
    packet a = CornerScalar.joint a (packet (1,0)) := by
  rcases a with ⟨x,y⟩
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;> apply Num4.ext <;>
    norm_num [seed,middle,packet,PrewriteReference.formatRef,CornerScalar.joint,CornerScalar.num,
      TwoWays.cmul,TwoWays.singlet] <;> ring

theorem samples (a : Amp) :
    sample site mid false (seed a) = middle a ∧
    sample mid port true (middle a) = packet a := by
  obtain ⟨s,m,p⟩ := scaled_packets a
  constructor
  · rw [s,m,scaled_sample]
    rfl
  · rw [m,p,scaled_sample]
    rfl

private theorem present (a : Amp) (nz : a ≠ (0,0)) :
    middle a ≠ zeroJ ∧ packet a ≠ zeroJ := by
  obtain ⟨x,y⟩ := a
  constructor
  · intro bad
    have xx := congrArg (fun j : TwoWays.Joint2 => j.2.r) bad
    have yy := congrArg (fun j : TwoWays.Joint2 => j.2.x) bad
    change -2*x = 0 at xx
    change -2*y = 0 at yy
    exact nz (Prod.ext (by omega) (by omega))
  · intro bad
    have xx := congrArg (fun j : TwoWays.Joint2 => j.1.r) bad
    have yy := congrArg (fun j : TwoWays.Joint2 => j.1.x) bad
    change 2*x = 0 at xx
    change 2*y = 0 at yy
    exact nz (Prod.ext (by omega) (by omega))

-- Native first-way writer after three ticks on any point source.
theorem native_chunk (b : Book) (m : Marks) (src dst : V3) (s : Bool) (j k : TwoWays.Joint2)
    (atSite : sample src dst s j = k) (nz : k ≠ zeroJ) :
    Executes step (chunk dst s) (pose b m src j) (pose (put b dst s) m dst k) := by
  let F := TicksBeforePair.lap (onlyAtJ src site j)
  let x : St gTwo := ((b,F),m)
  have flown : Executes step TicksBeforePair.ticks (pose b m src j) x :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have exactHere : TwoWays.gainFirst s (F dst site) = k := atSite
  have nzRow : TwoWays.gainFirst s (F dst site) ≠ zeroJ := fun e => nz (exactHere.symm.trans e)
  have active : runs (ReferenceEmitter.make dst s) x := by
    change ∃ q, TwoWays.firstOpen s (F dst q)
    refine ⟨site,?_⟩
    cases s <;> intro eq <;> apply nzRow <;> simp [TwoWays.gainFirst,eq,zeroJ]
  have shape : madeFirstF dst s F = onlyAtJ dst site k := by
    funext p q
    by_cases hp : p = dst
    · subst p
      by_cases hq : q = site
      · subst q
        calc madeFirstF dst s F dst site = TwoWays.gainFirst s (F dst site) := by simp [madeFirstF]
             _ = k := exactHere
             _ = onlyAtJ dst site k dst site := by simp [onlyAtJ]
      · have empty : F dst q = zeroJ := by
          simp [F,TicksBeforePair.lap,tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,onlyAtJ,hq,zeroJ]
        rw [show madeFirstF dst s F dst q = TwoWays.gainFirst s (F dst q) by simp [madeFirstF],empty]
        cases s <;> simp [onlyAtJ,hq,TwoWays.gainFirst,zeroJ]
    · simp [madeFirstF,onlyAtJ,hp]
  have written : step gTwo gTwo (ReferenceEmitter.make dst s) x (pose (put b dst s) m dst k) :=
    ⟨active,Prod.ext (Prod.ext rfl shape.symm) rfl⟩
  exact (executes_append step _ _ _ _).mpr ⟨_,flown,_,written,rfl⟩

/-- Two native filters give the complete reference field, on the donor owner. -/
theorem emit (b : Book) (m : Marks) (a : Amp) (nz : a ≠ (0,0)) :
    Executes step DonorCalibration.loop (pose b m site (seed a)) (pose (finalBook b) m port (packet a)) := by
  obtain ⟨one,two⟩ := samples a
  obtain ⟨midLive,portLive⟩ := present a nz
  exact (executes_append step _ _ _ _).mpr
    ⟨_,native_chunk b m site mid false _ _ one midLive,
      native_chunk (put b mid false) m mid port true _ _ two portLive⟩

theorem output (b : Book) (m : Marks) (a : Amp) :
    (pose (finalBook b) m port (packet a)).1.2 =
        onlyAtJ port site (PrewriteReference.formatRef (2*a.1,2*a.2)) ∧
    (pose (finalBook b) m port (packet a)).2 = m ∧
    finalBook b (key mid false) = true ∧ finalBook b (key port true) = true ∧
    (∀ k, k ≠ key mid false → k ≠ key port true → finalBook b k = b k) := by
  have dif : key mid false ≠ key port true := by decide +kernel
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · simp [finalBook,ReferenceEmitter.put,Function.update_of_ne dif]
  · simp [finalBook,ReferenceEmitter.put]
  · intro k d1 d2
    simp [finalBook,ReferenceEmitter.put,Function.update_of_ne d1,Function.update_of_ne d2]

def writerEmitter : Word Fr gTwo gTwo := .cons (writer site) DonorCalibration.loop

theorem after_writer (b : Book) (m : Marks) (a : Amp) (nz : a ≠ (0,0)) (x : St gTwo)
    (wrote : step gTwo gTwo (writer site) x (pose b m site (seed a))) :
    Executes step writerEmitter x (pose (finalBook b) m port (packet a)) :=
  ⟨_,wrote,emit b m a nz⟩

theorem bill :
    charge DonorCalibration.loop = {address mid false,address port true} ∧
    charge writerEmitter = {Sum.inl (pairKey site),address mid false,address port true} ∧
    (charge writerEmitter).card = 3 := by
  have one : keptFrag gTwo gTwo gTwo (writer site) = {Sum.inl (pairKey site)} := by
    change Finset.map (inlE gTwo) {pairKey site} = _
    simp [inlE]
  have three : charge writerEmitter = {Sum.inl (pairKey site),address mid false,address port true} := by
    change keptFrag gTwo gTwo gTwo (writer site) ∪ charge DonorCalibration.loop = _
    rw [one,DonorCalibration.loop_charge]
    decide +kernel
  refine ⟨DonorCalibration.loop_charge,three,?_⟩
  rw [three]
  decide +kernel

theorem physical_amplitude :
    seed (1,1) = CornerScalar.joint (2,-2) TwoWays.singlet ∧
    packet (1,1) = SpatialReceiver.reference := ⟨rfl,rfl⟩

#print axioms samples
#print axioms emit
#print axioms output
#print axioms after_writer
#print axioms bill
#print axioms physical_amplitude
end APFOne.RemoteEmitter
