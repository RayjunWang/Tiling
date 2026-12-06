import Theorems.RectangleTilingsOrdinaryBridgeOwnership
import Theorems.RectangleTilingsOrdinaryParkingCertificates
import Theorems.RectangleTilingsExtendLocalParking

/-! A genuine short recoding collar retains its certified bank destination
when its parked connector is extended to the half's literal center cut. -/
set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open OutsideCellBatch
open scoped Classical

variable {τ κ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J O W W.upper gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {ports : ℕ}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  (hCount : T.count ≤ ports)

def extended_fixedBankCertificate
    (hTime : W.upper ≤ hi) (hPhase : W.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (hDest : ∀ p : Fin T.count, (Q.parking.parked p).footprint.IsNestedIn
      (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)))
    (hInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hAway : ∀ p q, q ∈ I → ∀ n,
      Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hPair : Pairwise fun p q => Disjoint (T.orientedParkingClip p).footprint.finsetCells
      (T.orientedParkingClip q).footprint.finsetCells) :
    FixedBankCertificate (P := P) L address
      ((Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hSource hStart hEnd le_rfl) := by
  let R := Q.extendArrival hi hTime hPhase hPositive
  apply FixedBankCertificate.ofParkingPlan L address k T hCount R hSource hStart hEnd le_rfl
    hPhase hP hM hKey _ hInside hAway hPair
  intro p
  rw [R.steps.departingExact]
  change (Q.parking.parked p).footprint.IsNestedIn
    (L.box (address (k, p.castLE hCount), (Q.parking.parked p).normal))
  exact hDest p


theorem extended_batch_owned
    (hTime : W.upper ≤ hi) (hPhase : W.upper ≡ hi [ZMOD (M : ℤ)])
    (hPositive : ∀ p, FiniteRegionTiling P (Q.steps.laterBridge hi hTime hPhase p).cells)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (physical : Finset (Site 4)) (native : Finset (Site 3))
    (hPark : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells = extrudedRegion movie W.lower W.width native)
    (hInside : ∀ p : Fin T.count, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hNative : ∀ p : Fin T.count, Disjoint (T.orientedParkingClip p).footprint.finsetCells native)
    (hParked : ∀ p, Disjoint (Q.steps.laterBridge hi hTime hPhase p).cells physical) :
    let batch := (Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch k hSource hStart hEnd le_rfl
    (Finset.univ.biUnion (fun p => (batch.original p).cells ∪ (batch.parked p).cells)) ∩ physical =
      Finset.univ.biUnion (fun p : Fin T.count => (T.orientedParkingClip p).movieCells ∩ physical) := by
  intro batch
  apply (StraightMovieBridge.family_owned_cells_of_original_clips
    (Finset.univ : Finset (Fin T.count)) batch.original batch.parked physical ?_ ?_).trans
  · apply Finset.biUnion_congr rfl
    intro p _
    rw [(Q.extendArrival hi hTime hPhase hPositive).toOutsideCellBatch_source k hSource hStart hEnd le_rfl p]
  · intro p _
    let X := Q.steps.X ⟨p, Finset.mem_univ _⟩
    have hClip : X.outgoing = T.orientedParkingClip p := Q.steps.sourceExact _
    have hCut : X.cut = W.lower := by rw [StraightMovieBridge.cut, hClip]; exact Q.source_end p
    exact X.owned_cells_eq_original_clip W A.finsetCells native physical hCut
      (Q.steps.temporal_bounds ⟨p, Finset.mem_univ _⟩).2.1
      (hClip.symm ▸ hInside p) (hClip.symm ▸ hNative p) hPark
  · exact fun p _ => hParked ⟨p, Finset.mem_univ _⟩

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

