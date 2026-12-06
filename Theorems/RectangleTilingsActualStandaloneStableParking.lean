import Theorems.RectangleTilingsActualCapFirstParking
import Theorems.RectangleTilingsGeneralStandaloneCapRegistry
import Theorems.RectangleTilingsNativeBankCoverage
import Theorems.RectangleTilingsStandaloneCapParkedPrefix

/-! The isolated upper cap parks from its literal emission face into the
fixed bank, using exactly the final physical columns and held cap arrays. -/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem actualStandaloneStableParking (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {scale arrayBound portBound : ℕ}
    {rows cols n : ℕ} {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin U.arrayGap reserveGap n row col)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      U.nativeGuard U.sourceGap U.positiveRoom)
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {wide bankSide bankGap bankMargin : ℕ}
    (outer : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) (Finset.univ : Finset Unit)
      (bankObstacleKeys I) (W.bankObstacle G.machine) wide bankGap bankMargin)
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
    (hNested : ∀ p : τ × Fin 3, (L.box p).IsNestedIn (outer.box ((), p.2)))
    (key : Fin Z.ports.count ↪ τ) (hKey : ∀ p, key p ∈ keys) (slack : ℕ)
    (hLength : 0 < length) (hPorts : 0 < Z.ports.count) (hTop : 0 < top)
    (hFace : T.window.upper = A.upper movie - (top : ℤ))
    (hLocation : ∀ c ∈ S.clusters, (S.band c).upper ≤ T.window.lower)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {g0 B0 clearance : ℕ} (hG0 : 0 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hOriginal : ∀ p ∈ I, ∃ q ∈ J, obstacle q = projectedLatticeBox (B p) movie)
    (hHeld : ∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn G.machine)
    (hHeldPair : (Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale)
        (U.arrayGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ Z.array.carriers →
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (U.space : ℤ))
    (hSourceBank : ∀ p j, (Z.ports.footprint p).SeparatedBy (outer.box ((), j)) 0)
    (hAperture : 0 < E.aperture) (hRodPos : 0 < E.rodMinimum)
    (hRodWidth : E.rodMinimum ≤ E.aperture)
    (hWidths : max E.transverse E.minimumPort ≤ E.aperture)
    (hCapPad : max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad)
    (hCapGuard : max E.clearance E.separation ≤ E.capGuard)
    (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound)
    (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    (hTime : Z.ports.count * E.slot ≤ T.window.width) (hPeriod : (M : ℕ) ∣ T.window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hMargin : E.clearance ≤ bankMargin) (hBankGap : U.sourceGap ≤ bankGap)
    (hMinimum : E.minimumPhysical ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ physicalBound)
    (hNatGuard : U.nativeGuard ≤ clearance) (hArrayGuard : U.nativeGuard ≤ U.arrayGap)
    (hNativeWall : U.nativeGuard ≤ outerMargin) (hNativeReserve : U.nativeGuard ≤ reserveGap)
    (hSourceSpace : U.sourceGap ≤ U.space)
    (hNativeCount : I.card + arrayBound ≤ nativeCount) (hSourceCount : portBound ≤ sourceCount)
    (hRoom : ∀ j, (U.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j) :
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    let srcs := (Finset.univ : Finset (Fin Z.ports.count))
    let held := Z.array.waitingDual M
    ∃ R : FixedRunParking M movie base srcs source (bankObstacleKeys I) (W.bankObstacle G.machine) bankGap bankMargin,
    ∃ C : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M, ∃ hCount : C.count = srcs.card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount (-T.window.lower) E.minWidth,
      0 < C.height ∧ S.finalOutsideCut ≤ T.window.lower ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-T.window.upper) C.height S.finalPhysicalBase ∪
          D.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
        (-T.window.upper) C.height := by
  intro base source srcs held
  have hLeft := T.finalOutsideCut_le_standalone_start hLength hLocation
  have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have hw := T.window.width_cast
    have ht := Int.ofNat_lt.mpr (Nat.mul_pos hPorts (M.pos.trans_le (hSlotM.trans hSlot)))
    have htime : (Z.ports.count * E.slot : ℕ) ≤ (T.window.width : ℤ) := Int.ofNat_le.mpr hTime
    omega
  have hClearPad : E.clearance ≤ E.capPad :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hCapPad
  have hContactPad : E.phasePad + (M : ℕ) ≤ E.capPad :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hCapPad
  have hPosPad : 0 < E.capPad := hAperture.trans_le ((le_max_left _ _).trans hCapPad)
  have hRodPad : E.rodMinimum ≤ E.capPad := hRodWidth.trans ((le_max_left _ _).trans hCapPad)
  obtain ⟨hNestSrc, hMinSrc, hContact, hShort, hTrans, hNormal, hSpan, hPair⟩ :=
    Z.oriented_parking_geometry E.rodMinimum (max E.transverse E.minimumPort) E.rawBound E.clearance E.phasePad E.separation
      hRodWidth hWidths hRaw hRodPad hContactPad hClearPad (Int.ofNat_le.mpr ((le_max_left _ _).trans hCapGuard))
      (Int.ofNat_le.mpr ((le_max_right _ _).trans hCapGuard)) hPosPad
  have hRod (p : Fin Z.ports.count) : StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance :=
    ⟨hNestSrc p, hMinSrc p, fun j hj => (hShort p j hj).2, hTrans p, hNormal p, hSpan p⟩
  obtain ⟨hCountN, hNativeNest, hNativeSize, hNativeWalls, hNativePair, hClear, hRead, hDis, hZero⟩ :=
    Z.standalone_originalParkingRegistry J obstacle G hGap hTop hM g0 B0 clearance E.minimumPhysical physicalBound
      nativeCount U.nativeGuard U.sourceGap hG0 hGeom hSep (hMinimum.trans (min_le_left _ _))
      (hMinimum.trans (min_le_right _ _)) hBound hNatGuard hNativeWall ((Nat.add_le_add_left Z.array_count _).trans hNativeCount)
      hOriginal hHeld (fun p hp q hq hn => (hHeldPair hp hq hn).lower_gap (Int.ofNat_le.mpr hArrayGuard))
      hSourceHeld (Int.ofNat_le.mpr hSourceSpace) hNativeReserve
  have hCoverage := W.finalColumns_coveredBy_bankObstacles held G.machine (fun p hp => (hGeom p hp).nested) hHeld
  let window := T.window.movieOriented false
  have hEnd (p : Fin Z.ports.count) : (source p).start + ((source p).width : ℤ) = window.lower := by
    rw [Z.ports.orientedParkingClip_end p]
    change -(A.upper movie - (top : ℤ)) = -T.window.upper
    rw [hFace]
  have hAvoid (p q) (_hq : q ∈ keys) (j : Fin 3) : Disjoint (L.box (q, j)).finsetCells (source p).footprint.finsetCells :=
    ((outer.clearFine_of_clearCompartments L hNested (hSourceBank p) (q, j)).disjoint_finsetCells le_rfl).symm
  have hHeldTime (p : ArrayCarrier P) (_hp : p ∈ held.carriers) : held.height p ≤ (M : ℕ) := by
    change (M : ℕ) - Z.array.height p % (M : ℕ) ≤ (M : ℕ)
    exact Nat.sub_le _ _
  obtain ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hStage⟩ := actualCapFirstParking_onStableBank E U hTimed hPositive
    hSlot hSlotM L key source hKey window slack (by simpa using hPorts)
    (by simpa only [Fintype.card_fin, window, EventInterval.movieOriented_width] using hTime)
    (by simpa only [window, EventInterval.movieOriented_width] using hPeriod) hSide hSlack
    (fun p => (hEnd p).symm ▸ ⟨le_rfl, Int.ModEq.refl _⟩) hRod
    (fun p j => lt_of_sub_pos ((Int.ofNat_lt.mpr hRodPos).trans_le (hMinSrc p j)))
    (fun p j hj => (hShort p j hj).1) hContact hAvoid hPair hMargin hBankGap (Fintype.card_fin _ ▸ Z.ports.count_le.trans hSourceCount)
    (S.finalPhysicalKeys.disjSum held.carriers)
    (Sum.elim (fun q => projectedLatticeBox (B q) movie) (fun q => arrayFootprint movie (held.atom q) scale))
    S.finalPhysicalBase hCountN hCoverage hClear hRoom hNativeNest hNativeSize hNativeWalls hNativePair held hHeldTime hRead hDis hZero
  exact ⟨R, C, hCount, D, hC, hLeft, hPark, hShift, hSlots, hStage⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
