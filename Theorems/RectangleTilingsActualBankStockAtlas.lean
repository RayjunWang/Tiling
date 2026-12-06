import Theorems.RectangleTilingsFixedParkingBankAtlas
import Theorems.RectangleTilingsExactBankOccupancy
import Theorems.RectangleTilingsPreselectedBatchParking
import Theorems.RectangleTilingsStationaryUnaryRod
import Theorems.RectangleTilingsOutsideCellFromParkingPlan

/-! Keep both literal short-side margins of every occupied parking slot
and tile its positive projected complement around the actual clip. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

def PeriodicMovieClip.BankInset {M : ℕ+} {movie : Fin 4} (X : PeriodicMovieClip M movie)
    (slot : HalfOpenLatticeBox 3) (slack : ℕ) : Prop :=
  ∀ j ≠ X.normal,
    slot.lower j + (slack : ℤ) ≤ X.footprint.lower j ∧
    X.footprint.upper j + (slack : ℤ) ≤ slot.upper j

theorem PeriodicMovieClip.BankInset.lower_bound {M : ℕ+} {movie : Fin 4} {X : PeriodicMovieClip M movie}
    {slot : HalfOpenLatticeBox 3} {slack floor : ℕ} (h : X.BankInset slot slack) (hFloor : floor ≤ slack) :
    X.BankInset slot floor := by
  intro j hj
  obtain ⟨hl, hu⟩ := h j hj
  have hf := Int.ofNat_le.mpr hFloor
  exact ⟨by omega, by omega⟩

theorem PeriodicMovieClip.BankInset.transport {M : ℕ+} {movie : Fin 4} {X Y : PeriodicMovieClip M movie}
    {slot : HalfOpenLatticeBox 3} {slack : ℕ} (h : X.BankInset slot slack)
    (hAxis : Y.normal = X.normal) (hShape : Y.footprint = X.footprint) :
    Y.BankInset slot slack := by
  intro j hj
  rw [hShape]
  exact h j (hAxis ▸ hj)

namespace PreselectedTransverseLanes

open LiteralCohortTags
open scoped Classical

theorem parked_transverseInset_of_selected_shift
    {τ κ ν : Type} [Fintype ν] {M : ℕ+} {movie : Fin 4}
    {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
    {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (L : PreselectedTransverseLanes mesh phase B I J O side gap margin)
    (key : ν ↪ τ) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
    (F : FixedRunParking M movie B (Finset.univ : Finset ν) source J O gap margin)
    (slack width : ℕ) (hRoom : width + (M : ℕ) + 2 * slack ≤ side)
    (hNest : ∀ p, (source p).footprint.IsNestedIn B)
    (hWidth : ∀ p j, j ≠ (source p).normal →
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (width : ℤ))
    (hShift : ∀ p, F.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p)
    (p : ν) : (F.parked p).BankInset (L.box (key p, (F.parked p).normal)) slack := by
  let pull := L.pullbackKeys Finset.univ key (fun q _ => hKey q)
  intro j hj
  have h := (pull.sourceShift_geometry slack width source hRoom (fun q _ => hNest q)
    (fun q _ => hWidth q) p (Finset.mem_univ _)).2 j hj
  change (L.box (key p, (source p).normal)).lower j + (slack : ℤ) ≤
    ((source p).translateFootprint (F.shift p)).footprint.lower j ∧
    ((source p).translateFootprint (F.shift p)).footprint.upper j + (slack : ℤ) ≤
      (L.box (key p, (source p).normal)).upper j
  rw [hShift]
  exact h

theorem exists_positiveFixedParkingBankAtlas_from_stock_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ ν : Type} {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin)
      (fat slack stockMinimum stockBound stockClearance : ℕ) (key : ν → τ)
      (source parked : ν → PeriodicMovieClip M movie)
      (occupied : ↥(I.product (Finset.univ : Finset (Fin 3))) → Option (PeriodicMovieClip M movie)),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    minimum ≤ stockMinimum → minimum ≤ stockClearance →
    (∀ p, StationaryUnaryRod B (source p) stockMinimum stockBound stockClearance) →
    (∀ p, ∃ shift : Site 3, shift (source p).normal = 0 ∧
      (parked p).normal = (source p).normal ∧ (parked p).footprint = ((source p).translateFootprint shift).footprint) →
    (∀ p, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal))) →
    (∀ p, (parked p).BankInset (L.box (key p, (parked p).normal)) slack) →
    (∀ s X, occupied s = some X → ∃ p, s.val = (key p, (parked p).normal) ∧ X = parked p) →
    ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
      (fun p => occupiedFootprint (occupied p)) (fun p : slot => p.val.2),
      E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hMin, assemble⟩ := exists_positiveFixedParkingBankAtlas_three hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM τ κ ν mesh phase B I J O side guard margin L fat slack stockMinimum stockBound stockClearance
    key source parked occupied slot hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear
    stock hShape hNest hInset hOccupied
  apply assemble M hM L fat slack occupied hSide hSlack hFat hMargin hGuard hPeriod hWide
  intro s X hX
  obtain ⟨p, hSlot, rfl⟩ := hOccupied s X hX
  obtain ⟨shift, hFix, hNormal, hMoved⟩ := hShape p
  have hLow : (parked p).footprint.lower (parked p).normal = (source p).footprint.lower (source p).normal := by
    rw [hNormal, hMoved]
    change shift (source p).normal + (source p).footprint.lower (source p).normal = _
    rw [hFix, zero_add]
  have hUp : (parked p).footprint.upper (parked p).normal = (source p).footprint.upper (source p).normal := by
    rw [hNormal, hMoved]
    change shift (source p).normal + (source p).footprint.upper (source p).normal = _
    rw [hFix, zero_add]
  have hSize (j : Fin 3) : (minimum : ℤ) ≤ (parked p).footprint.upper j - (parked p).footprint.lower j := by
    rw [hMoved]
    change (minimum : ℤ) ≤ shift j + (source p).footprint.upper j - (shift j + (source p).footprint.lower j)
    have hw := (Int.ofNat_le.mpr hStockMin).trans ((stock p).minWidth j)
    omega
  dsimp only
  rw [hSlot]
  refine ⟨rfl, hNest p, hSize, ?_, ?_, hInset p⟩
  · rw [hLow, hNormal]
    exact (stock p).normal.1.imp id ((Int.ofNat_le.mpr hStockClear).trans ·)
  · rw [hUp, hNormal]
    exact (stock p).normal.2.imp id ((Int.ofNat_le.mpr hStockClear).trans ·)

theorem exists_positiveFixedParkingBankAtlas_forExactKeys_three {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
      {τ κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {B : HalfOpenLatticeBox 3}
      {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side guard margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase B I J O side guard margin)
      (fat slack stockMinimum stockBound stockClearance : ℕ) (key : ν ↪ τ)
      (hKey : ∀ p, key p ∈ I) (source parked : ν → PeriodicMovieClip M movie),
    let slot := ↥(I.product (Finset.univ : Finset (Fin 3)))
    let address (p : ν) : slot := ⟨(key p, (parked p).normal), Finset.mem_product.mpr ⟨hKey p, Finset.mem_univ _⟩⟩
    minimum ≤ side → minimum ≤ slack → fat ≤ margin → 0 < margin → 0 < guard → (M : ℕ) ∣ side →
    (∀ j, (minimum : ℤ) ≤ B.upper j - B.lower j) →
    minimum ≤ stockMinimum → minimum ≤ stockClearance →
    (∀ p, StationaryUnaryRod B (source p) stockMinimum stockBound stockClearance) →
    (∀ p, ∃ shift : Site 3, shift (source p).normal = 0 ∧
      (parked p).normal = (source p).normal ∧ (parked p).footprint = ((source p).translateFootprint shift).footprint) →
    (∀ p, (parked p).footprint.IsNestedIn (L.box (key p, (parked p).normal))) →
    (∀ p, (parked p).BankInset (L.box (key p, (parked p).normal)) slack) →
    ∃ occupied : slot → Option (PeriodicMovieClip M movie),
      (∀ p, occupied (address p) = some (parked p)) ∧
      (∀ s X, occupied s = some X ↔ ∃ p, s = address p ∧ X = parked p) ∧
      Finset.univ.biUnion (fun s => occupiedFootprint (occupied s)) =
        Finset.univ.biUnion (fun p => (parked p).footprint.finsetCells) ∧
      ∃ E : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (side + 2)
        (fun p => occupiedFootprint (occupied p)) (fun p : slot => p.val.2),
        E.box = fun p => L.box p.val := by
  obtain ⟨minimum, hMin, assemble⟩ := exists_positiveFixedParkingBankAtlas_from_stock_three hP movie
  refine ⟨minimum, hMin, ?_⟩
  intro M hM τ κ ν _ mesh phase B I J O side guard margin L fat slack stockMinimum stockBound stockClearance
    key hKey source parked slot address hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear
    stock hShape hNest hInset
  obtain ⟨occupied, hRead, hOwned, hUnion⟩ := exists_exact_bankOccupancy key hKey parked
  refine ⟨occupied, hRead, ?_, hUnion, ?_⟩
  · intro s X
    refine ⟨hOwned s X, ?_⟩
    rintro ⟨p, rfl, rfl⟩
    exact hRead p
  · apply assemble M hM L fat slack stockMinimum stockBound stockClearance key source parked occupied
      hSide hSlack hFat hMargin hGuard hPeriod hWide hStockMin hStockClear stock hShape hNest hInset
    intro s X hX
    obtain ⟨p, hSlot, hRead⟩ := hOwned s X hX
    exact ⟨p, congrArg Subtype.val hSlot, hRead⟩

end PreselectedTransverseLanes

namespace FixedRunParking.UnaryParkingConnectors

theorem outgoing_bankInset {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    (p : ↥I) (slot : Fin 3 → HalfOpenLatticeBox 3) (slack : ℕ)
    (h : (R.parked p.val).BankInset (slot (R.parked p.val).normal) slack) :
    (D.Y p).outgoing.BankInset (slot (D.Y p).outgoing.normal) slack := by
  rw [D.departingExact]
  exact h

end FixedRunParking.UnaryParkingConnectors

namespace ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

theorem toOutsideCellBatch_parkedInset
    {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {T : LiteralMoviePorts M movie face upper countBound forward U}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper) (hArrival : hi ≤ arrival)
    (slot : Fin T.count → Fin 3 → HalfOpenLatticeBox 3) (slack : ℕ)
    (hInset : ∀ p, (Q.parking.parked p).BankInset (slot p (Q.parking.parked p).normal) slack) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    ∀ p, (batch.parked p).outgoing.BankInset (slot p (batch.parked p).outgoing.normal) slack := by
  intro batch p
  exact Q.steps.outgoing_bankInset ⟨p, Finset.mem_univ _⟩ (slot p) slack (hInset p)

end ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings
