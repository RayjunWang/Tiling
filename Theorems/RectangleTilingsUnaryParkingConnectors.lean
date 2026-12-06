import Theorems.RectangleTilingsUnaryParkingOrder
import Theorems.RectangleTilingsRecodedStreamBridges
import Theorems.RectangleTilingsCollectorResidualAssembly

/-! Connect every original event port to its own unary parking slot
and then to its actual parked arrival. Each connection keeps its
original normal support and is positively tiled. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}

structure UnaryParkingConnectors
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
    (arrival : ℤ) (minWidth : ℕ) where
  before : ↥I → ℕ
  after : ↥I → ℕ
  finalWidth : ↥I → ℕ
  widths : ∀ p, minWidth ≤ before p ∧ before p < minWidth + (M : ℕ) ∧
    minWidth ≤ after p ∧ after p < minWidth + (M : ℕ) ∧
    minWidth ≤ finalWidth p ∧ finalWidth p < minWidth + (M : ℕ)
  slotWidth : ∀ p, before p + after p ≤ (C.cell (unaryOrder I p.val)).width
  pairPeriod : ∀ p, (M : ℕ) ∣ before p + after p
  X : ↥I → StraightMovieBridge M movie
  Y : ↥I → StraightMovieBridge M movie
  sourceExact : ∀ p, (X p).outgoing = source p.val
  arrivalExact : ∀ p, (X p).incoming = (source p.val).atFace (C.cell (unaryOrder I p.val)).lower (before p)
  departingExact : ∀ p, (Y p).outgoing = (R.parked p.val).atFace
    ((C.cell (unaryOrder I p.val)).lower + ((C.cell (unaryOrder I p.val)).width : ℤ) - (after p : ℤ)) (after p)
  parkedExact : ∀ p, (Y p).incoming = (R.parked p.val).atFace arrival (finalWidth p)
  afterCut : ∀ p, (Y p).cut = (C.cell (unaryOrder I p.val)).upper
  beforeCut : ∀ p, (X p).cut ≤ start
  finalCut : ∀ p, finish ≤ (Y p).arrival
  Xpositive : ∀ p, FiniteRegionTiling P (X p).cells
  Ypositive : ∀ p, FiniteRegionTiling P (Y p).cells

theorem exists_unaryParkingConnectors (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {ι κ : Type} {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
      {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie ambient I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (arrival : ℤ) (minWidth : ℕ),
      (∀ p ∈ I, (source p).start + ((source p).width : ℤ) ≤ start ∧
        (source p).start + ((source p).width : ℤ) ≡ start [ZMOD (M : ℤ)]) →
      finish ≤ arrival → finish ≡ arrival [ZMOD (M : ℤ)] →
      (∀ k < C.count, 2 * (minWidth + (M : ℕ)) ≤ (C.cell k).width) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal, (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
      Nonempty (UnaryParkingConnectors (P := P) R C hCount arrival minWidth) := by
  classical
  obtain ⟨transverse, hPositive, bridgeFill⟩ := StraightMovieBridge.exists_uniform_positive hP movie
  refine ⟨transverse, hPositive, ?_⟩
  intro M hM ι κ ambient I source J obstacle gap margin start finish R C hCount arrival minWidth
    hStart hFinish hPhase hSizes hWidths
  choose before after finalWidth hBL hBU hAL hAU hFL hFU hFirst hPair hLast _ using
    fun p : ↥I => (source p.val).exists_recodeAndCollect_widths minWidth
  have hIndex (p : ↥I) : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hCutPhase : finish ≡ start [ZMOD (M : ℤ)] := C.final ▸ C.phase C.count le_rfl
  have data (p : ↥I) :=
    let S := source p.val
    let W := C.cell (unaryOrder I p.val)
    let h := hIndex p
    have hUpper : W.lower + (W.width : ℤ) = W.upper := by
      have hw := W.width_cast
      omega
    have hEntry : W.lower ≡ start [ZMOD (M : ℤ)] := by
      rw [C.cell_lower h]
      exact C.phase _ h.le
    have hExit : W.upper ≡ start [ZMOD (M : ℤ)] := by
      rw [C.cell_upper h]
      exact C.phase _ (by omega)
    S.exists_recodeAndCollect_bridges (R.shift p.val) (R.normal_fixed p.val p.property) W.lower W.width
      arrival (before p) (after p) (finalWidth p)
      ((hStart p.val p.property).1.trans (C.cell_bounds h).1)
      ((hStart p.val p.property).2.trans hEntry.symm)
      (hUpper.symm ▸ (C.cell_bounds h).2.trans hFinish)
      (hUpper.symm ▸ hExit.trans (hCutPhase.symm.trans hPhase))
      (hFirst p) (hLast p)
  choose X Y hX hArrival hOut hParked hCut _ _ _ using data
  have hSlotWidth (p : ↥I) : before p + after p ≤ (C.cell (unaryOrder I p.val)).width := by
    have hb := hBU p
    have ha := hAU p
    have hc := hSizes _ (hIndex p)
    omega
  refine ⟨⟨before, after, finalWidth, (fun p => ⟨hBL p, hBU p, hAL p, hAU p, hFL p, hFU p⟩),
    hSlotWidth, hPair, X, Y, hX, hArrival, hOut, hParked,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p
    rw [hCut p]
    have h := (C.cell (unaryOrder I p.val)).width_cast
    omega
  · intro p
    change (X p).outgoing.start + ((X p).outgoing.width : ℤ) ≤ start
    rw [hX p]
    exact (hStart p.val p.property).1
  · intro p
    have h := congrArg PeriodicMovieClip.start (hParked p)
    change (Y p).arrival = arrival at h
    exact h.symm ▸ hFinish
  · intro p
    apply bridgeFill M hM (X p)
    rw [hX p]
    exact hWidths p.val p.property
  · intro p
    apply bridgeFill M hM (Y p)
    rw [hOut p]
    intro j hj
    change (transverse : ℤ) ≤ (R.parked p.val).footprint.upper j - (R.parked p.val).footprint.lower j
    rw [R.parked_width p.val j]
    exact hWidths p.val p.property j hj

end ContinuousRectangleTilings.FixedRunParking
