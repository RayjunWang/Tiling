import Theorems.RectangleTilingsPreparedOrdinarySourceBatch
import Theorems.RectangleTilingsActualOrdinaryNativeStockRecoding

/-! Park the actual mixed source family at its fixed causal addresses and
fill the precise recoding mask against the actual native and held stock. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 16500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

theorem exists_literalOrdinaryParking
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M}
    (address : Fin C.count × Fin (forwardPorts (L := L)) ↪ L.BankKey) (k : Fin C.count)
    {face : ℤ} {countBound : ℕ} {forward : Bool} {region : Finset (Site 4)}
    (T : LiteralMoviePorts M movie face U.machine.rawBound countBound forward region)
    (hCount : T.count ≤ forwardPorts (L := L))
    {birth park : EventInterval} {physical : Finset (Site 4)} {prior native released fixedRegion : Finset (Site 3)}
    (clock : InwardOrdinaryCellShape (movie := movie) C k (projectedLatticeBox A movie).finsetCells
      birth park physical native released)
    {g0 : ℤ} (N : ScheduledWaitingInventory P A I B movie U.early.minimum B0 clearance kind g0 S.recodingHeight)
    (H : PriorBankStock V.localBank L.machine.spatial.slack (L.sourceStock U.bankMinimum (projectedLatticeBox A movie)) fixedRegion)
    (held born : ArrayBoundary P movie U.scale)
    (buildBridge : ∀ X : StraightMovieBridge M movie, (∀ j, j ≠ X.outgoing.normal →
      (U.bridgeMinimum : ℤ) ≤ X.outgoing.footprint.upper j - X.outgoing.footprint.lower j) → FiniteRegionTiling P X.cells)
    (hSome : 0 < T.count) (hHeight : park.width = S.recodingHeight)
    (hFace : park.lower = if forward then face else -face)
    (hAway : ∀ p q, q ∈ (Finset.univ : Finset L.BankKey) → ∀ n,
      Disjoint (V.localBank.box (q, n)).finsetCells (T.orientedParkingClip p).footprint.finsetCells)
    (hAvoid : ∀ p : Fin T.count, ∀ X : StraightMovieBridge M movie,
      X.outgoing.footprint.IsNestedIn (V.localBank.box (address (k, p.castLE hCount), (T.orientedParkingClip p).normal)) →
      Disjoint X.cells physical)
    (G : StationaryUnaryBatchGeometry (projectedLatticeBox A movie) T.orientedParkingClip
      (stockRodMinimum U U.bankMinimum) U.machine.rawBound (stockRodClearance U U.bankMinimum)
      U.cap.phasePad U.machine.terminalWidth U.cap.separation L.machine.budget.numerics.sourceGuard)
    (hCountStock : T.count + Fintype.card H.Key ≤ (L.D.sizing R K).bankCount U.early K)
    (hCausal : ∀ p : Fin T.count, ∀ q : H.Key, H.address q ≠ address (k, p.castLE hCount))
    (hNative : N.active.biUnion (fun q => (projectedLatticeBox (B q) movie).finsetCells) ∪ fixedRegion = native ∪ prior)
    (hSourceNative : ∀ p q, q ∈ N.active → (T.orientedParkingClip p).footprint.SeparatedBy
      (projectedLatticeBox (B q) movie) (L.cap.sourceGap : ℤ))
    (hSourceFixed : ∀ p (q : H.Key), (T.orientedParkingClip p).footprint.SeparatedBy (H.parked q).footprint (L.cap.sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers ∪ born.carriers → (T.orientedParkingClip p).footprint.SeparatedBy
      (arrayFootprint movie (held.atom q) U.scale) (L.cap.sourceGap : ℤ))
    (hStockMargin : stockRodClearance U U.bankMinimum ≤ L.machine.spatial.bankMargin)
    (hMinPort : U.cap.minimumPort ≤ U.machine.terminalWidth)
    (hNativeMargin : L.cap.nativeGuard ≤ L.rooms.roomMarginNeed L.machine.arrayGap)
    (hArrayGuard : L.cap.nativeGuard ≤ L.ordinary.arrayGap)
    (hRoom : ∀ j, (L.cap.positiveRoom : ℤ) ≤ (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (tagStore : ∀ store : ArrayBoundary P movie U.scale, store.carriers = held.carriers ∪ born.carriers →
      store.carriers.card ≤ (L.D.sizing R K).arrayCount K + R.extraCapNative ∧
      ∃ tag : ArrayCarrier P → MovieEndpointTag M (ActualOutsideMovieScalars.eventSlots K),
        (∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) U.scale).IsNestedIn (V.grid.room (tag p))) ∧
        ((store.carriers : Set (ArrayCarrier P)).Pairwise fun p q => tag p = tag q →
          (arrayFootprint movie (store.atom p) U.scale).SeparatedBy (arrayFootprint movie (store.atom q) U.scale)
            (L.ordinary.arrayGap : ℤ))) :
    Nonempty (InwardOrdinaryParkingSelection (P := P) V.localBank address k T hCount (prior := prior)
      (terminal := U.machine.terminalWidth) (slotNeed := U.cap.slotNeed) (inset := L.machine.spatial.slack)
      clock born held) := by
  let base := projectedLatticeBox A movie
  let nativeBox (q : ι) := projectedLatticeBox (B q) movie
  let bound := max L.runExpansion (U.scale * (M : ℕ))
  have hRaw : U.machine.rawBound ≤ U.cap.rawBound := U.raw_agree.le
  have hTime : T.count * U.cap.slot ≤ park.width := by
    rw [hHeight, V.recoding, RealizedMovieSizing.collar, ← L.machine.scheduleSources]
    exact Nat.mul_le_mul (hCount.trans (le_max_right _ _)) U.cap_slot
  have hNativeOb (q : ι) (hq : q ∈ N.active) :
      (nativeBox q).IsNestedIn (W.bankObstacle V.grid.machine (.inl q)) := by
    change (nativeBox q).IsNestedIn (projectedLatticeBox (W.physicalBox q) movie)
    rw [W.physicalBox_eq_native q (N.nonrun q hq)]
    exact fun j => ⟨le_rfl, (N.nested q hq j).2.1, le_rfl⟩
  have hNativeReg (q : ι) (hq : q ∈ N.active) : ∃ p ∈ I,
      (nativeBox q).IsNestedIn (projectedLatticeBox (W.physicalBox p) movie) :=
    ⟨q, N.subset hq, hNativeOb q hq⟩
  have hGuard : L.cap.nativeGuard ≤ clearance := L.cap_native_clear.trans V.clear
  have hPort : StationaryUnaryBatchGeometry base T.orientedParkingClip U.cap.rodMinimum U.cap.rawBound
      U.cap.clearance U.cap.phasePad U.cap.minimumPort U.cap.separation L.machine.budget.numerics.sourceGuard :=
    ⟨fun p => (G.rod p).weaken_thresholds ((le_max_left _ _).trans (le_max_right _ _)) hRaw
        ((le_max_left _ _).trans (le_max_right _ _)), G.contact,
      fun p j hj => (Int.ofNat_le.mpr hMinPort).trans (G.width p j hj), G.pair, G.farEnd⟩
  have hTimed : ActualCapTimedBankCompiler P M movie U.machine.terminalWidth U.cap.slot U.cap.transverse := by
    rw [← U.terminal_cap]
    exact U.cap_timed
  have hFill : ActualCapPositiveParkingCompilerWithFixed P M movie U.cap.minimumPort U.cap.minimumPhysical U.cap.rodMinimum
      U.cap.rawBound U.machine.terminalWidth U.cap.phasePad U.cap.clearance U.cap.separation U.cap.slotNeed bound
      (K + (L.D.sizing R K).arrayCount K + R.extraCapNative) ((L.D.sizing R K).bankCount U.early K)
      L.cap.nativeGuard L.cap.sourceGap L.cap.positiveRoom := by
    rw [← U.terminal_cap]
    exact L.capParkFixed
  refine InwardOrdinaryParkingSelection.exists_from_actual_nativeStock V.localBank address k T hCount clock born held
    hTimed U.cap_needs hFill buildBridge (fun _ => Finset.mem_univ _) L.machine.spatial.slack hSome hTime hFace
    L.park_width L.park_slack (fun p j hj => (Int.ofNat_le.mpr (max_le U.cap_transverse U.bridge_terminal)).trans (G.width p j hj))
    hAway hAvoid phase L.cap_clear_bank L.cap_local_gap hPort N.active nativeBox Finset.univ H.parked H.address
    (by simpa only [Finset.card_univ] using hCountStock)
    (fun q hq => ⟨.inl q, Finset.inl_mem_disjSum.mpr (N.subset hq), hNativeOb q hq⟩)
    (fun q _ => ⟨H.key_mem q, H.nested q⟩) (fun p q _ => hCausal p q) (by rw [H.cover]; exact hNative)
    hSourceNative (fun p q _ => hSourceFixed p q)
    (fun q _ => L.sourceStock_for_collar hRaw (H.parked_geometry hStockMargin q))
    (fun q _ => L.sourceStock_for_collar_contact (H.parked_geometry hStockMargin q))
    (fun _ _ _ _ hn => (H.parked_pairwise hn).lower_gap (Int.ofNat_le.mpr L.cap_local_gap))
    (fun p _ q hq => (W.bankFootprint_separated_native V.localBank (H.key_mem p) (H.parked p).footprint
      (H.nested p) q (N.subset hq) (N.nonrun q hq)).lower_gap (Int.ofNat_le.mpr L.cap_local_gap)) hRoom ?_
  intro store hStore
  obtain ⟨hCount, tag, hTagged, hPair⟩ := tagStore store hStore
  have hNativeWidth (q : ι) (hq : q ∈ N.active) (j : Fin 3) :
      (U.cap.minimumPhysical : ℤ) ≤ (nativeBox q).upper j - (nativeBox q).lower j ∧
      (nativeBox q).upper j - (nativeBox q).lower j ≤ (bound : ℤ) :=
    ⟨(Int.ofNat_le.mpr U.min_cap).trans (N.width q hq j).1,
      (N.width q hq j).2.trans (Int.ofNat_le.mpr (L.physicalB0.trans (le_max_left _ _)))⟩
  have hNativeWall (q : ι) (hq : q ∈ N.active) (j : Fin 3) :
      ((nativeBox q).lower j = base.lower j ∨ (L.cap.nativeGuard : ℤ) ≤ (nativeBox q).lower j - base.lower j) ∧
      ((nativeBox q).upper j = base.upper j ∨ (L.cap.nativeGuard : ℤ) ≤ base.upper j - (nativeBox q).upper j) :=
    ⟨(N.lower q hq j).imp id (Int.ofNat_le.mpr hGuard).trans, (N.upper q hq j).imp id (Int.ofNat_le.mpr hGuard).trans⟩
  have hNativePair : (N.active : Set ι).Pairwise fun p q => (nativeBox p).SeparatedBy (nativeBox q) (L.cap.nativeGuard : ℤ) :=
    fun _ hp _ hq hn => (N.separated hp hq hn).lower_gap (Int.ofNat_le.mpr hGuard)
  obtain ⟨hActive, hFixedHeld⟩ := OrdinaryRecodingActiveGeometry.of_taggedArrays V.grid N.active nativeBox store tag
    U.cap.minimumPhysical bound L.cap.nativeGuard L.ordinary.arrayGap U.scale_cap (le_max_right _ _) L.cap_native_wall
    L.cap_native_reserve hNativeMargin hArrayGuard hM N.nested hNativeWidth hNativeWall hNativePair hNativeReg hTagged
    hPair Finset.univ H.parked L.cap.sourceGap (fun q _ =>
      (W.bankFootprint_separated_machine V.localBank (H.key_mem q) (H.parked q).footprint (H.nested q)).lower_gap
        (Int.ofNat_le.mpr L.cap_local_gap))
  refine ⟨?_, ?_, ?_, hFixedHeld, hActive⟩
  · have hNativeCount := N.count_le.trans V.card_le
    omega
  · exact fun q hq => ⟨.inr (), Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self ()), fun j =>
      ⟨(V.grid.roomNested (tag q) j).1.trans (hTagged q hq j).1, (hTagged q hq j).2.1,
        (hTagged q hq j).2.2.trans (V.grid.roomNested (tag q) j).2.2⟩⟩
  · exact fun p q hq => hSourceHeld p q (hStore ▸ hq)

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
