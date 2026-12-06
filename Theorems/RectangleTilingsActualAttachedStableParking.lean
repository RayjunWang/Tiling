import Theorems.RectangleTilingsActualCapFirstParking
import Theorems.RectangleTilingsAttachedCapParkingRegistry
import Theorems.RectangleTilingsAttachedCapTimedSources
import Theorems.RectangleTilingsNativeBankCoverage

/-! The actual cap and first ordinary event park together at distinct,
preassigned bank addresses. Both native source times stay literal. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

structure ActualStartupPortGeometry {M : ℕ+} {movie : Fin 4} (E : ActualCapStartupScalars M)
    (base : HalfOpenLatticeBox 3) {ι : Type} (source : ι → PeriodicMovieClip M movie) : Prop where
  rod : ∀ p, StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance
  width : ∀ p j, j ≠ (source p).normal →
    ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j
  contact : ∀ p, let j := (source p).normal
    ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
    ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j

namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S}

theorem actualCapStartupPortGeometry (E : ActualCapStartupScalars M)
    {coarse capWidth : ℕ} {space : ℤ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius space} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {scale arrayBound portBound rows cols width depth side margin arrayGap reserveGap n : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin arrayGap reserveGap n row col)
    (hAperture : 0 < E.aperture) (hRodWidth : E.rodMinimum ≤ E.aperture)
    (hWidths : max E.transverse E.minimumPort ≤ E.aperture)
    (hPad : max E.aperture (max E.clearance (E.phasePad + (M : ℕ))) ≤ E.capPad)
    (hGuard : E.clearance ≤ E.capGuard) (hRaw : E.aperture + (M : ℕ) ≤ E.rawBound) :
    ActualStartupPortGeometry E (projectedLatticeBox A movie) Z.ports.orientedParkingClip := by
  have hA := (le_max_left _ _).trans hPad
  have hClear := ((le_max_left _ _).trans (le_max_right _ _)).trans hPad
  have hP := ((le_max_right _ _).trans (le_max_right _ _)).trans hPad
  obtain ⟨hNest, hMin, hContact, hShort, hTrans, hNormal, hSpan, _⟩ :=
    Z.oriented_parking_geometry E.rodMinimum (max E.transverse E.minimumPort) E.rawBound E.clearance E.phasePad 0
      hRodWidth hWidths hRaw (hRodWidth.trans hA) hP hClear (Int.ofNat_le.mpr hGuard) (Int.natCast_nonneg _)
      (hAperture.trans_le hA)
  exact ⟨fun p => ⟨hNest p, hMin p, fun j hj => (hShort p j hj).2, hTrans p, hNormal p, hSpan p⟩,
    fun p j hj => (hShort p j hj).1, hContact⟩

theorem actualAttachedStableParking (E : ActualCapStartupScalars M) (U : ActualCapLateScalars M)
    {coarse capWidth : ℕ}
    {X : UpperCapCollars W E.capPad coarse capWidth E.radius (U.space : ℤ)} {T : UpperCapRecodingWindow S}
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
    {scale arrayBound portBound rows cols width depth side margin reserveGap n : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {row : Fin n → Fin rows} {col : Fin n → Fin cols}
    (Z : UpperCapMachineOutput Y scale E.aperture arrayBound portBound (E.capGuard : ℤ) obstacle J
      rows cols width depth side margin U.arrayGap reserveGap n row col)
    (hTimed : ActualCapTimedBankCompiler P M movie E.minWidth E.slot E.transverse)
    {physicalBound nativeCount sourceCount : ℕ}
    (hPositive : ActualCapPositiveParkingCompiler P M movie E.minimumPort E.minimumPhysical E.rodMinimum
      E.rawBound E.minWidth E.phasePad E.clearance E.separation E.slotNeed physicalBound nativeCount sourceCount
      U.nativeGuard U.sourceGap U.positiveRoom)
    (g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : 0 < S.recodingHeight) (hTop : top + 1 < g0)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind T.window.lower S.recodingHeight)
    {eventWidth eventBound : ℕ} {ports : Finset (Site 4)}
    (event : LiteralMoviePorts M movie T.window.upper eventWidth eventBound false ports)
    (hCapGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) Z.ports.orientedParkingClip)
    (hEventGeo : ActualStartupPortGeometry E (projectedLatticeBox A movie) event.orientedParkingClip)
    (hCapPair : E.separation ≤ E.capGuard)
    (hEventPair : Pairwise fun p q => (event.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    (hCross : ∀ p q, (Z.ports.footprint p).SeparatedBy (event.footprint q) (E.separation : ℤ))
    {τ : Type} {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
    {registryMachine : HalfOpenLatticeBox 3}
    (L : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys
      (bankObstacleKeys I) (W.bankObstacle registryMachine) bankSide bankGap bankMargin)
    (key : (Fin Z.ports.count ⊕ Fin event.count) ↪ τ) (hKey : ∀ p, key p ∈ keys) (slack : ℕ)
    (hAvoid : ∀ p q, q ∈ keys → ∀ j,
      Disjoint (L.box (q, j)).finsetCells (backwardCapEventSource Z.ports event p).footprint.finsetCells)
    (hPortCount : 0 < Z.ports.count) (hBoundCount : portBound + eventBound ≤ sourceCount)
    (hRodPos : 0 < E.rodMinimum) (hSlot : E.slotNeed ≤ E.slot) (hSlotM : (M : ℕ) ≤ E.slotNeed)
    (hTime : (Z.ports.count + event.count) * E.slot ≤ T.window.width) (hPeriod : (M : ℕ) ∣ T.window.width)
    (hSide : E.rawBound + (M : ℕ) + 2 * slack ≤ bankSide) (hSlack : bankGap ≤ slack)
    (hMargin : E.clearance ≤ bankMargin) (hBankGap : U.sourceGap ≤ bankGap)
    (held : ArrayBoundary P movie scale) (hHeld : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hMinimum : E.minimumPhysical ≤ min g0 scale) (hBound : max B0 (scale * (M : ℕ)) ≤ physicalBound)
    (hCount : I.card + held.carriers.card ≤ nativeCount)
    (hNatGuard : U.nativeGuard ≤ G) (hSrcSpace : (U.sourceGap : ℤ) ≤ min (U.space : ℤ) (lookWidth : ℤ))
    (hMachine : Z.machine.IsNestedIn (projectedLatticeBox A movie))
    (hWall : ∀ j, (projectedLatticeBox A movie).lower j + (U.nativeGuard : ℤ) ≤ Z.machine.lower j ∧
      Z.machine.upper j + (U.nativeGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hNativeRoom : ∀ p ∈ V.active, Z.machine.SeparatedBy (projectedLatticeBox (W.physicalBox p) movie) (U.nativeGuard : ℤ))
    (hArray : ∀ p ∈ held.carriers, (arrayFootprint movie (held.atom p) scale).IsNestedIn Z.machine)
    (hPair : (held.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (held.atom p) scale).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.nativeGuard : ℤ))
    (hCapArray : ∀ p : Fin Z.ports.count, ∀ q ∈ held.carriers,
      (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventArray : ∀ p : Fin event.count, ∀ q ∈ held.carriers,
      (event.footprint p).SeparatedBy (arrayFootprint movie (held.atom q) scale) (U.sourceGap : ℤ))
    (hEventNative : ∀ p : Fin event.count, ∀ q ∈ V.active,
      (event.footprint p).SeparatedBy (projectedLatticeBox (B q) movie) (U.sourceGap : ℤ))
    (hRoom : ∀ j, (U.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hRegistryMachine : Z.machine = registryMachine := by rfl) :
    let base := projectedLatticeBox A movie
    let source := backwardCapEventSource Z.ports event
    let srcs := backwardCapEventKeys Z.ports event
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    ∃ R : FixedRunParking M movie base srcs source (bankObstacleKeys I) (W.bankObstacle registryMachine) bankGap bankMargin,
    ∃ C : LiteralMovieChronology (-T.window.upper) (-T.window.lower) M, ∃ hCount : C.count = srcs.card,
    ∃ D : R.UnaryParkingConnectors (P := P) C hCount (-T.window.lower) E.minWidth,
      0 < C.height ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, E.slot ≤ (C.cell k).width) ∧
      extrudedRegion movie T.window.lower C.height physical =
        W.wrappedPhysical ∩ extrudedRegion movie T.window.lower C.height base.finsetCells ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-T.window.upper) C.height physical ∪
          D.literalBridgeCells.filter (fun u => -T.window.upper ≤ u movie ∧ u movie < -T.window.lower))
        (-T.window.upper) C.height := by
  subst registryMachine
  intro base source srcs physical
  let window := T.window.movieOriented false
  let active := V.active.disjSum held.carriers
  let box := Sum.elim (fun q => projectedLatticeBox (B q) movie) (fun q => arrayFootprint movie (held.atom q) scale)
  have hAll : srcs = Finset.univ := backwardCapEventKeys_eq_univ Z.ports event
  have hEnd (p : Fin Z.ports.count ⊕ Fin event.count) :
      (source p).start + ((source p).width : ℤ) ≤ window.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ window.lower [ZMOD (M : ℤ)] := by
    rcases p with p | p
    · change (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) ≤ -T.window.upper ∧
        (Z.ports.orientedParkingClip p).start + ((Z.ports.orientedParkingClip p).width : ℤ) ≡ -T.window.upper [ZMOD (M : ℤ)]
      rw [Z.ports.orientedParkingClip_end p]
      exact ⟨neg_le_neg T.inside.2, T.phase.symm.neg⟩
    · change (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≤ -T.window.upper ∧
        (event.orientedParkingClip p).start + ((event.orientedParkingClip p).width : ℤ) ≡ -T.window.upper [ZMOD (M : ℤ)]
      rw [event.orientedParkingClip_end p]
      exact ⟨le_rfl, Int.ModEq.refl _⟩
  have hRod (p : Fin Z.ports.count ⊕ Fin event.count) : StationaryUnaryRod base (source p) E.rodMinimum E.rawBound E.clearance :=
    Sum.rec hCapGeo.rod hEventGeo.rod p
  have hWidths (p : Fin Z.ports.count ⊕ Fin event.count) (j : Fin 3) :
      j ≠ (source p).normal → ((max E.transverse E.minimumPort : ℕ) : ℤ) ≤
        (source p).footprint.upper j - (source p).footprint.lower j := by
    rcases p with p | p
    · exact hCapGeo.width p j
    · exact hEventGeo.width p j
  have hContact (p : Fin Z.ports.count ⊕ Fin event.count) : let j := (source p).normal
      ((source p).footprint.lower j = base.lower j ∨ (source p).footprint.upper j = base.upper j) →
      ((E.phasePad + (M : ℕ) : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j :=
    Sum.rec hCapGeo.contact hEventGeo.contact p
  have hSources := backwardCapEventSource_pairwise Z.ports event
    (fun _ _ hn => (Z.port_pair hn).lower_gap (Int.ofNat_le.mpr hCapPair)) hEventPair hCross
  rw [← show srcs = backwardCapEventKeys Z.ports event from rfl, hAll, Finset.coe_univ] at hSources
  obtain ⟨hN, hRead, hNest, hSize, hWalls, hNativePair, hCapClear, hDis, hZero, hPhysical⟩ :=
    Z.attachedCap_nativeParkingRegistry held hM hHeight hTop hGeom V hMinimum hBound hCount hNatGuard hSrcSpace
      hMachine hWall hNativeRoom hArray hPair hCapArray
  have hCoverage := W.waitingColumns_coveredBy_bankObstacles V held Z.machine hArray
  have hClear (p : Fin Z.ports.count ⊕ Fin event.count) (q) (hq : q ∈ active) :
      (source p).footprint.SeparatedBy (box q) (U.sourceGap : ℤ) := by
    rcases p with p | p
    · exact hCapClear p q hq
    · rcases q with q | q
      · exact hEventNative p q (Finset.inl_mem_disjSum.mp hq)
      · exact hEventArray p q (Finset.inr_mem_disjSum.mp hq)
  have hCard : Fintype.card (Fin Z.ports.count ⊕ Fin event.count) = Z.ports.count + event.count := by simp
  have hSrcCount : Fintype.card (Fin Z.ports.count ⊕ Fin event.count) ≤ sourceCount := by
    rw [hCard]
    exact (Nat.add_le_add Z.ports.count_le event.count_le).trans hBoundCount
  rw [hAll]
  obtain ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hStage⟩ := actualCapFirstParking_onStableBank E U hTimed hPositive
    hSlot hSlotM L key source hKey window slack (by rw [hCard]; omega)
    (by simpa only [hCard, window, EventInterval.movieOriented_width] using hTime)
    (by simpa only [window, EventInterval.movieOriented_width] using hPeriod) hSide hSlack hEnd hRod
    (fun p j => lt_of_sub_pos ((Int.ofNat_lt.mpr hRodPos).trans_le ((hRod p).minWidth j)))
    hWidths hContact hAvoid (fun p q hn => hSources (Set.mem_univ p) (Set.mem_univ q) hn)
    hMargin hBankGap hSrcCount active box physical hN hCoverage hClear hRoom
    hNest hSize hWalls hNativePair held hHeld hRead hDis hZero
  have hTime' : T.window.lower + (C.height : ℤ) = T.window.upper := by
    have hc := C.height_cast
    change (C.height : ℤ) = -T.window.lower - -T.window.upper at hc
    omega
  exact ⟨R, C, hCount, D, hC, hPark, hShift, hSlots, hPhysical _ hTime', hStage⟩

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings
