import Theorems.RectangleTilingsSelectInwardOrdinaryParking
import Theorems.RectangleTilingsActualOrdinaryMixedSourceGeometry
import Theorems.RectangleTilingsOrdinaryTaggedRecodingRegistry

/-! Reveal the local geometry to the actual timed bank and positive
stationary-aware collar compilers. The collar receives the exact store
chosen by the birth stage and uses the already fixed shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection

open LiteralMoviePorts
open scoped Classical

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin ports : ℕ}
  (L : PreselectedTransverseLanes mesh phase A I J obs side gap margin)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
  (address : Fin C.count × Fin ports ↪ τ) (k : Fin C.count)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  (T : LiteralMoviePorts M movie face upper countBound forward U) (hCount : T.count ≤ ports)
  {birth park : EventInterval} {physical : Finset (Site 4)} {native prior released : Finset (Site 3)}
  (clock : InwardOrdinaryCellShape (movie := movie) C k A.finsetCells birth park physical native released)
  {scale : ℕ} (born held : ArrayBoundary P movie scale)

theorem exists_from_actual_nativeStock
    {terminal slot transverse slotNeed bridgeFloor minimumPort minimumPhysical rodMinimum rawBound
      pad clearance separation physicalBound nativeCount sourceCount nativeGuard sourceGap room far : ℕ}
    (build : ActualCapTimedBankCompiler P M movie terminal slot transverse) (hSlot : slotNeed ≤ slot)
    (fill : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      terminal pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room)
    (buildBridge : ∀ X : StraightMovieBridge M movie,
      (∀ j, j ≠ X.outgoing.normal →
        (bridgeFloor : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) →
      FiniteRegionTiling P X.cells)
    (hKey : ∀ p : Fin T.count, address (k, p.castLE hCount) ∈ I)
    (slack : ℕ) (hSome : 0 < T.count) (hTime : T.count * slot ≤ park.width)
    (hFace : park.lower = if forward then face else -face)
    (hSide : upper + (M : ℕ) + 2 * slack ≤ side) (hGap : gap ≤ slack)
    (hWide : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      ((max transverse bridgeFloor : ℕ) : ℤ) ≤
        (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hAway : ∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (avoidsPhysical : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (L.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (residue : Site 3)
    (hMargin : clearance ≤ margin) (hSolverGap : sourceGap ≤ gap)
    (geometry : StationaryUnaryBatchGeometry A T.orientedParkingClip rodMinimum rawBound clearance pad minimumPort separation far)
    (nativeKeys : Finset ι) (nativeBox : ι → HalfOpenLatticeBox 3)
    (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie) (before : σ → τ)
    (hCountStock : T.count + fixed.card ≤ sourceCount)
    (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (nativeBox q).IsNestedIn (obs j))
    (hFixed : ∀ q ∈ fixed, before q ∈ I ∧ (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
    (hCausal : ∀ (p : Fin T.count) (q : σ), q ∈ fixed → before q ≠ address (k, p.castLE hCount))
    (hNativeFixed : nativeKeys.biUnion (fun q => (nativeBox q).finsetCells) ∪
      fixed.biUnion (fun q => (clip q).footprint.finsetCells) = native ∪ prior)
    (hSourceNative : ∀ p q, q ∈ nativeKeys →
      (T.orientedParkingClip p).footprint.SeparatedBy (nativeBox q) (sourceGap : ℤ))
    (hSourceFixed : ∀ p q, q ∈ fixed →
      (T.orientedParkingClip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedRod : ∀ q ∈ fixed, StationaryUnaryRod A (clip q) rodMinimum rawBound clearance)
    (hFixedContact : ∀ q ∈ fixed, (clip q).footprint.NormalContactWidth A (clip q).normal (pad + (M : ℕ)))
    (hFixedPair : (fixed : Set σ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedNative : ∀ p ∈ fixed, ∀ q ∈ nativeKeys, (clip p).footprint.SeparatedBy (nativeBox q) (sourceGap : ℤ))
    (hRoom : ∀ j, (room : ℤ) ≤ A.upper j - A.lower j)
    (storeGeometry : ∀ store : ArrayBoundary P movie scale,
      store.carriers = held.carriers ∪ born.carriers →
      nativeKeys.card + store.carriers.card ≤ nativeCount ∧
      (∀ q ∈ store.carriers, ∃ j ∈ J, (arrayFootprint movie (store.atom q) scale).IsNestedIn (obs j)) ∧
      (∀ p q, q ∈ store.carriers → (T.orientedParkingClip p).footprint.SeparatedBy
        (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ)) ∧
      (∀ p ∈ fixed, ∀ q ∈ store.carriers,
        (clip p).footprint.SeparatedBy (arrayFootprint movie (store.atom q) scale) (sourceGap : ℤ)) ∧
      OrdinaryRecodingActiveGeometry A nativeKeys nativeBox store minimumPhysical physicalBound nativeGuard) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) L address k T hCount (prior := prior)
      (terminal := terminal) (slotNeed := slotNeed) (inset := slack) clock born held) := by
  refine exists_from_timedBank L address k T hCount clock born held build hSlot buildBridge hKey slack hSome hTime hFace
    hSide hGap (fun p => (geometry.rod p).nested) hWide hAway avoidsPhysical ?_
  intro plan hDest store hStore _ hHeight hZero
  obtain ⟨hNativeCount, hHeld, hSourceHeld, hFixedHeld, hActive⟩ := storeGeometry store hStore
  have hClock : (M : ℕ) ≤ plan.chronology.height := by
    rw [plan.chronology_height_eq]
    exact Nat.le_of_dvd clock.park_pos clock.park_period
  have hFill := plan.positive_withBankRecodingRegistry L (fun p => address (k, p.castLE hCount)) hKey hDest
    nativeKeys nativeBox store fixed clip before hNative hHeld hFixed hCausal fill residue hMargin hSolverGap
    hCountStock hNativeCount geometry.rod geometry.contact geometry.width geometry.pair hSourceNative hSourceHeld
    hSourceFixed hFixedRod hFixedContact hFixedPair hFixedNative hFixedHeld hClock hHeight hRoom hActive
  dsimp only at hFill
  rw [hNativeFixed] at hFill
  exact hFill hZero

end ContinuousRectangleTilings.ProjectedArray.InwardOrdinaryParkingSelection
