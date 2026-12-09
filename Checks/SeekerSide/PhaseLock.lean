import SpatialReceiver

set_option autoImplicit false
set_option maxRecDepth 18000
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid
open APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.SpatialReceiver (signal reference output ports receiver)

namespace APFOne.PhaseLock

private def plus (F G : JField) : JField := fun p q => TwoWays.jadd (F p q) (G p q)

private theorem tick_sum (i : Fin 3) (F G : JField) :
    tickFirst i (plus F G) = plus (tickFirst i F) (tickFirst i G) := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [tickFirst,swapJ,MarkGrid.tickField,MarkWorld.relay,plus,TwoWays.jadd,nadd] <;> ring

private theorem lap_sum (F G : JField) :
    TicksBeforePair.lap (plus F G) = plus (TicksBeforePair.lap F) (TicksBeforePair.lap G) := by
  simp only [TicksBeforePair.lap,tick_sum]

private theorem lap_scaled (c : ℤ × ℤ) (F : JField) :
    TicksBeforePair.lap (CornerScalar.field c F) = CornerScalar.field c (TicksBeforePair.lap F) := by
  have t (k : Fin 3) (G : JField) := (CornerScalar.tick c k G).1
  simp only [TicksBeforePair.lap,t]

private theorem split (g k : ℤ × ℤ) (s u : TwoWays.Joint2) :
    ports (CornerScalar.joint g s) (CornerScalar.joint k u) =
      plus (CornerScalar.field g (ports s zeroJ)) (CornerScalar.field k (ports zeroJ u)) := by
  have separated : SpatialReceiver.port ≠ site := by decide +kernel
  funext p q
  by_cases h : q = site <;> by_cases j : p = site <;> by_cases l : p = SpatialReceiver.port <;>
    apply Prod.ext <;> apply Num4.ext <;>
    simp [ports,h,j,l,separated,CornerScalar.field,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,zeroJ,plus,TwoWays.jadd,nadd]

/-- The native receiver acts linearly on its two separated raw packets. -/
theorem row_transfer (g k : ℤ × ℤ) (s u : TwoWays.Joint2) (q : V3) :
    output (CornerScalar.joint g s) (CornerScalar.joint k u) q =
      nadd (CornerScalar.num g (output s zeroJ q)) (CornerScalar.num k (output zeroJ u q)) := by
  unfold output
  rw [split,lap_sum,lap_scaled,lap_scaled]
  rfl

def row (r : Bool) (g k : ℤ × ℤ) :=
  output (CornerScalar.joint g (signal r)) (CornerScalar.joint k reference) site

abbrev empty : Num4 := ⟨0,0,0,0⟩

/-- Absolute Gaussian-integer amplitudes in the selected heading after three ticks. -/
theorem rows (r : Bool) (a b x y : ℤ) :
    row r (a,b) (x,y) = if r then
      ⟨2*(a-x-y), 2*(b+x-y), 2*(-b-x+y), 2*(a-x-y)⟩ else
      ⟨2*(a+b-x-y), 2*(-a+b+x-y), 2*(a-b-x+y), 2*(a+b-x-y)⟩ := by
  obtain ⟨_,_,s0,s1,ref⟩ := SpatialReceiver.receiver_values
  unfold row
  rw [row_transfer,ref]
  cases r
  · rw [s0]
    apply Num4.ext <;> simp [nadd,CornerScalar.num,TwoWays.cmul] <;> ring
  · rw [s1]
    apply Num4.ext <;> simp [nadd,CornerScalar.num,TwoWays.cmul] <;> ring

theorem dark_iff (r : Bool) (a b x y : ℤ) :
    row r (a,b) (x,y) = empty ↔
      if r then 2*x = a-b ∧ 2*y = a+b else (x,y) = (a,b) := by
  rw [rows]
  cases r <;> simp only [Bool.false_eq_true, ↓reduceIte,empty,Num4.mk.injEq,Prod.mk.injEq] <;> omega

/-- With the existing unscaled signal, only the specified reference cancels
the reference route. The rotated route has no cancelling Gaussian integer. -/
theorem calibrated (k : ℤ × ℤ) :
    (row false (1,0) k = empty ↔ k = (1,0)) ∧ row true (1,0) k ≠ empty := by
  obtain ⟨x,y⟩ := k
  refine ⟨(dark_iff false 1 0 x y).trans Iff.rfl,?_⟩
  intro h
  have eq := (dark_iff true 1 0 x y).mp h
  change 2*x = 1-0 ∧ 2*y = 1+0 at eq
  omega

/-- A change of relative phase by one quarter lights both actual routes. -/
theorem relative_quarter :
    row false (1,0) (0,1) = ⟨0,-4,4,0⟩ ∧ row true (1,0) (0,1) = ⟨0,-2,2,0⟩ := by
  constructor <;> rw [rows] <;> decide +kernel

/-- The bound on the rotated route uses the original signal scale: at
signal gain two, the reference gain 1+i cancels it inside the same integer world. -/
theorem scaled_turn_can_cancel : row true (2,0) (1,1) = empty := by
  apply (dark_iff true 2 0 1 1).mpr
  decide

def incoming (r setting : Bool) (g k : ℤ × ℤ) : St gTwo :=
  (((SpatialReceiver.loaded r setting).1.1,ports (CornerScalar.joint g (signal r)) (CornerScalar.joint k reference)),
    (SpatialReceiver.loaded r setting).2)

def arrived (r setting : Bool) (g k : ℤ × ℤ) : St gTwo :=
  (((incoming r setting g k).1.1,TicksBeforePair.lap (incoming r setting g k).1.2),(incoming r setting g k).2)

/-- The actual guard examines the entire row. Every other q vanishes. -/
theorem guard (r setting : Bool) (g k : ℤ × ℤ) :
    runs SpatialReceiver.make (arrived r setting g k) ↔ row r g k ≠ empty := by
  change (∃ q, output (CornerScalar.joint g (signal r)) (CornerScalar.joint k reference) q ≠ empty) ↔ _
  constructor
  · rintro ⟨q,lit⟩
    by_cases h : q = site
    · subst q
      exact lit
    · exact (lit (SpatialReceiver.away q h _ _)).elim
  · intro lit
    exact ⟨site,lit⟩

theorem common_gain (r setting : Bool) (g : ℤ × ℤ) (nz : g ≠ (0,0)) :
    runs SpatialReceiver.make (arrived r setting g g) ↔ r = true := by
  rw [guard]
  obtain ⟨a,b⟩ := g
  cases r
  · have zero := (dark_iff false a b a b).mpr rfl
    simp [zero]
  · simp only [iff_true]
    intro h
    have e := (dark_iff true a b a b).mp h
    change 2*a = a-b ∧ 2*b = a+b at e
    apply nz
    apply Prod.ext <;> dsimp <;> omega

/-- On the specified incoming packet pair, the literal three-tick receiver
forms and reads its fresh way record exactly when the computed row is nonzero. -/
theorem actual_read_iff (r setting : Bool) (g k : ℤ × ℤ) :
    let z := incoming r setting g k
    let t := arrived r setting g k
    let y := act SpatialReceiver.make t
    (Executes step SpatialReceiver.word z y ↔ row r g k ≠ empty) ∧
    t.1.1 SpatialReceiver.key = false ∧
    (row r g k ≠ empty → y.1.1 SpatialReceiver.key = true ∧ step gTwo gTwo SpatialReceiver.readOut y y) := by
  dsimp only
  have flight : Executes step TicksBeforePair.ticks (incoming r setting g k) (arrived r setting g k) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have key : (act SpatialReceiver.make (arrived r setting g k)).1.1 SpatialReceiver.key = true := by
    change Function.update (arrived r setting g k).1.1 SpatialReceiver.key true SpatialReceiver.key = true
    rw [Function.update_self]
  refine ⟨⟨?_,?_⟩,rfl,fun _ => ⟨key,⟨key,rfl⟩⟩⟩
  · rintro ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,_,make,_⟩
    exact (guard r setting g k).mp make.1
  · intro good
    exact (executes_append step _ _ _ _).mpr
      ⟨_,flight,_,⟨(guard r setting g k).mpr good,rfl⟩,_,⟨key,rfl⟩,rfl⟩

/-- Exact calibration test in terms of successful complete receiver words.
For the original signal, this truth table identifies the actual reference gain. -/
theorem correct_pattern_iff (setting : Bool) (k : ℤ × ℤ) :
    (∀ r : Bool, Executes step SpatialReceiver.word (incoming r setting (1,0) k)
      (act SpatialReceiver.make (arrived r setting (1,0) k)) ↔ r = true) ↔ k = (1,0) := by
  constructor
  · intro pattern
    apply (calibrated k).1.mp
    by_contra lit
    exact Bool.false_ne_true ((pattern false).mp ((actual_read_iff false setting (1,0) k).1.mpr lit))
  · rintro rfl r
    exact (actual_read_iff r setting (1,0) (1,0)).1.trans ((guard r setting _ _).symm.trans
      (common_gain r setting (1,0) (by decide +kernel)))

#print axioms correct_pattern_iff
#print axioms row_transfer
#print axioms rows
#print axioms dark_iff
#print axioms calibrated
#print axioms relative_quarter
#print axioms scaled_turn_can_cancel
#print axioms common_gain
#print axioms actual_read_iff
end APFOne.PhaseLock
