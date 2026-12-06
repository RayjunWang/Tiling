import Theorems.RectangleTilingsFixedStandaloneCapPark

/-! Park the actual isolated cap clips along the reflected cap chronology. -/

set_option autoImplicit false
set_option maxHeartbeats 20000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

/-- The native registry contains exactly the unshifted physical columns and
held cap arrays. The tiling is constructed by the positive unary processor. -/
theorem TwoAxisCondition.exists_uniform_actualStandaloneCapParking_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ floor minimumPhysical minimumPort : ℕ, 0 < floor ∧ 0 < minimumPhysical ∧ 0 < minimumPort ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth phasePad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ phasePad →
    ∃ clearance separation slot : ℕ, 0 < slot ∧ (M : ℕ) ∣ slot ∧
    ∀ (physicalBound nativeCount sourceCount : ℕ),
    ∃ nativeGuard sourceGap : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧
    ∀ destinationCount destinationBound destinationGap : ℕ, sourceGap ≤ destinationGap →
    ∃ room : ℕ, 0 < room ∧
    ∀ {ι κ ζ ψ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      {W : ScheduledMovieRealization S} {capPad coarse capWidth : ℕ} {radius space : ℤ}
      {X : ScheduledMovieRealization.UpperCapCollars W capPad coarse capWidth radius space}
      {Rcap : UpperCapRecodingWindow S} {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      {Y : ScheduledMovieRealization.UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
      {scale aperture arrayBound portBound : ℕ} {capGuard : ℤ}
      {obstacle : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
      {rows cols width depth side margin arrayGap machineGap n : ℕ}
      {row : Fin n → Fin rows} {col : Fin n → Fin cols}
      (Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound capGuard
        obstacle obstacles rows cols width depth side margin arrayGap machineGap n row col)
      (J : Finset ζ) (raw : ζ → HalfOpenLatticeBox 3) (_residue : Site 3)
      (extra : Finset ψ) (forbidden : ψ → HalfOpenLatticeBox 3),
    let base := projectedLatticeBox A movie
    let source := Z.ports.orientedParkingClip
    let srcs := (Finset.univ : Finset (Fin Z.ports.count))
    let held := Z.array.waitingDual M
    let physical := S.finalPhysicalBase
    S.clusters = ∅ → 0 < Z.ports.count → portBound ≤ sourceCount → J.card ≤ nativeCount →
    extra.card ≤ destinationCount →
    (∀ p ∈ extra, ∃ j : Fin 3, ∀ k ≠ j, (forbidden p).upper k - (forbidden p).lower k ≤ (destinationBound : ℤ)) →
    floor ≤ aperture → aperture + (M : ℕ) ≤ rawBound →
    max floor (max clearance (phasePad + (M : ℕ))) ≤ capPad →
    (max clearance separation : ℕ) ≤ capGuard →
    sourceCount * slot ≤ Rcap.window.width → (M : ℕ) ∣ Rcap.window.width →
    (∀ j, (room : ℤ) ≤ base.upper j - base.lower j) →
    (∀ q ∈ J, (raw q).IsNestedIn base) →
    (∀ q ∈ J, ∀ j, (minimumPhysical : ℤ) ≤ (raw q).upper j - (raw q).lower j ∧
      (raw q).upper j - (raw q).lower j ≤ (physicalBound : ℤ)) →
    (∀ q ∈ J, ∀ j, ((raw q).lower j = base.lower j ∨ (nativeGuard : ℤ) ≤ (raw q).lower j - base.lower j) ∧
      ((raw q).upper j = base.upper j ∨ (nativeGuard : ℤ) ≤ base.upper j - (raw q).upper j)) →
    ((J : Set ζ).Pairwise fun p q => (raw p).SeparatedBy (raw q) (nativeGuard : ℤ)) →
    (∀ p q, q ∈ J → (source p).footprint.SeparatedBy (raw q) (sourceGap : ℤ)) →
    (J.biUnion fun q => (raw q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (base.finsetCells \ (physical ∪ held.footprintSupport)) = 0 →
    ∃ F : FixedRunParking M movie base srcs source J raw destinationGap clearance,
    ∃ C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M,
    ∃ hCount : C.count = srcs.card,
    ∃ E : F.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth,
      0 < C.height ∧
      (∀ p q, q ∈ extra → (F.parked p).footprint.SeparatedBy (forbidden q) (destinationGap : ℤ)) ∧
      PositiveArrayStage base.finsetCells held held
        (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪
          E.literalBridgeCells.filter (fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower))
        (-Rcap.window.upper) C.height := by
  obtain ⟨D, hD, solve⟩ := hP.exists_uniform_positiveStandaloneCapParkOnFixed_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨floor, minimumPhysical, minimumPort, hFloorPos, hPhysicalPos, hPortPos, solve⟩ := solve M hM hDM
  refine ⟨floor, minimumPhysical, minimumPort, hFloorPos, hPhysicalPos, hPortPos, ?_⟩
  intro a ha haM
  obtain ⟨minimumPad, hPadPos, solve⟩ := solve a ha haM
  refine ⟨minimumPad, hPadPos, ?_⟩
  intro rawBound minWidth phasePad hMinWidth hMinPad
  obtain ⟨clearance, separation, slot, hSlot, hSlotM, solve⟩ := solve rawBound minWidth phasePad hMinWidth hMinPad
  refine ⟨clearance, separation, slot, hSlot, hSlotM, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨nativeGuard, sourceGap, collarRoom, hNG, hSG, _, solve⟩ := solve physicalBound nativeCount sourceCount
  refine ⟨nativeGuard, sourceGap, hNG, hSG, ?_⟩
  intro destinationCount destinationBound destinationGap hDestGap
  obtain ⟨parkRoom, hParkRoom, park⟩ := exists_uniform_fixedRunParking M movie sourceCount (nativeCount + destinationCount)
    rawBound (max physicalBound destinationBound) destinationGap clearance
  let room := max parkRoom collarRoom
  refine ⟨room, hParkRoom.trans_le (le_max_left _ _), ?_⟩
  intro ι κ ζ ψ _ A I B kind bottom top length gap countBound maxWidth expansion K S W capPad coarse capWidth radius space
    X Rcap regularGuard lookWidth lookReach Y scale aperture arrayBound portBound capGuard obstacle obstacles rows cols width depth
    side margin arrayGap machineGap n row col Z J raw residue extra forbidden base source srcs held physical none hCountPos hBound hJ
    hExtra hExtraWidth hFloor hRaw hPad hGuard hTime hPeriod hRoom hNest hSize hWalls hPair hSourceRaw hRead hDis hCharge
  have hCap : floor ≤ capPad := (le_max_left _ _).trans hPad
  have hContact : (M : ℕ) ≤ capPad :=
    (Nat.le_add_left _ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hPad)
  have hGuard0 : 0 ≤ capGuard := (Int.natCast_nonneg (max clearance separation)).trans hGuard
  have hSourceNest := (Z.oriented_parking_geometry 0 0 rawBound 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hRaw (Nat.zero_le _)
    (by simpa only [Nat.zero_add] using hContact) (Nat.zero_le _) (by simpa using hGuard0)
    (by simpa using hGuard0) (hFloorPos.trans_le hCap)).1
  have hSrcCount : srcs.card ≤ sourceCount := by
    simpa only [srcs, Finset.card_univ, Fintype.card_fin] using Z.ports.count_le.trans hBound
  let full := J.disjSum extra
  let allBox := Sum.elim raw forbidden
  have hAll : full.card ≤ nativeCount + destinationCount := by
    rw [show full = J.disjSum extra from rfl, Finset.card_disjSum]
    exact Nat.add_le_add hJ hExtra
  have hThin (q : ζ ⊕ ψ) (hq : q ∈ full) :
      ∃ j : Fin 3, ∀ k ≠ j, (allBox q).upper k - (allBox q).lower k ≤ (max physicalBound destinationBound : ℕ) := by
    rcases q with q | q
    · exact ⟨0, fun j _ => (hSize q (Finset.inl_mem_disjSum.mp hq) j).2.trans (Int.ofNat_le.mpr (le_max_left _ _))⟩
    · obtain ⟨j, hj⟩ := hExtraWidth q (Finset.inr_mem_disjSum.mp hq)
      exact ⟨j, fun k hk => (hj k hk).trans (Int.ofNat_le.mpr (le_max_right _ _))⟩
  obtain ⟨F0⟩ := park base srcs source full allBox hSrcCount hAll (fun p _ => hSourceNest p)
    (fun p _ j hj => (Z.ports.orientedParkingClip_transverse p j hj).2.trans (Int.ofNat_le.mpr hRaw)) hThin
    (fun j => (Int.ofNat_le.mpr (le_max_left _ _)).trans (hRoom j))
  let F : FixedRunParking M movie base srcs source J raw destinationGap clearance :=
    { F0 with clears_obstacles := fun p hp q hq => F0.clears_obstacles p hp (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq) }
  have hDest (p : Fin Z.ports.count) (q : ψ) (hq : q ∈ extra) :
      (F.parked p).footprint.SeparatedBy (forbidden q) (destinationGap : ℤ) :=
    F0.clears_obstacles p (Finset.mem_univ _) (Sum.inr q) (Finset.inr_mem_disjSum.mpr hq)
  obtain ⟨C, hCount, E, hCPos, hStage⟩ := solve Z J J raw residue F le_rfl hDestGap
    (Rcap.no_clusters_standalone none).1 hCountPos hBound hJ (fun _ h => h) hFloor hRaw hPad hGuard hTime hPeriod
    (fun j => (Int.ofNat_le.mpr (le_max_right _ _)).trans (hRoom j)) hNest hSize hWalls hPair hSourceRaw hRead hDis hCharge
  exact ⟨F, C, hCount, E, hCPos, hDest, hStage⟩

end ContinuousRectangleTilings
