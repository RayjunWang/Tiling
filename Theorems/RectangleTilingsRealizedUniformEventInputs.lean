import Theorems.RectangleTilingsUniformActualGuardedEvent
import Theorems.RectangleTilingsRealizedEventSubbandReadback
import Theorems.RectangleTilingsEventStationaryHistoryCharge
import Theorems.RectangleTilingsNativeEventCarrierReadback

/-! Apply the uniform event charge inputs to the actual scheduled band and held state. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open LiteralCohortTags ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- The original scheduled subband supplies the exact charge of every
native slot group and the final available region. Already held arrays
and previously placed periodic lanes retain their literal footprints. -/
theorem uniformEventInputs_from_actualSubband {scale : ℕ} {κ : Type}
    (R : ScheduledMovieRealization S) (hP : ContinuousRectangleTilings.TwoAxisCondition P)
    (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (hRaw : (I : Set ι).PairwiseDisjoint fun p => (B p).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ R.rawPhysical) = 0)
    (C : Finset (PhysicalMovieEvent ι)) (hC : C ∈ S.ordered)
    (sub : EventInterval) (hSub : (S.band C).lower ≤ sub.lower ∧ sub.upper ≤ (S.band C).upper)
    (hSubPos : sub.lower < sub.upper)
    (minimum clearance : ℕ)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M minimum maxWidth clearance (kind i))
    (held : ArrayBoundary P movie scale) (clipIndex : Finset κ) (clips : κ → PeriodicMovieClip M movie)
    (side : ι → Fin 3 → Bool) (L : ι → Fin 3 → ℕ) :
    let J := regularPhysicalMovieBandInventory I B movie kind sub
    let level (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let Fbox (p : ι) := projectedLatticeBox (B p) movie
    let f (p : ι) (j : Fin 3) := ((Fbox p).upper j - (Fbox p).lower j).toNat
    let anchor (p : ι) := openCornerAnchor (Fbox p) (side p)
    let arena (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (arena p).footprint.finsetCells
    let carrier (p : ι) := (arena p).carrier.finsetCells
    let base := (projectedLatticeBox A movie).finsetCells
    let lanes := clipIndex.biUnion (fun p => (clips p).footprint.finsetCells)
    let station := R.eventRunStationary C ∪ (held.footprintSupport ∪ lanes)
    let parked := (parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ station
    (∀ p ∈ J, ∀ j, f p j ≤ L p j ∧ (M : ℕ) ∣ L p j) →
    (J : Set ι).PairwiseDisjoint carrier →
    (clipIndex : Set κ).PairwiseDisjoint (fun p => (clips p).footprint.finsetCells) →
    Disjoint held.footprintSupport lanes →
    held.footprintSupport ∪ lanes ⊆ base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪
      R.eventRunStationary C) →
    (∀ p ∈ J, F p = (Fbox p).finsetCells) ∧
    (∀ p ∈ J, (arena p).Partitions) ∧
    (∀ p ∈ J, 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧ sub.lower < level p + (len p : ℤ)) ∧
    finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 ∧
    (∀ z : Cut J level len sub.lower (sub.lower + (sub.width : ℤ)),
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase J level len sub.lower (sub.lower + (sub.width : ℤ)) F carrier z) = 0) ∧
    (physicalBandPunctures J movie sub.lower sub.width level len F ∪
      extrudedRegion movie sub.lower sub.width station) =
      (R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base) ∪
        extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
  classical
  intro J level len Fbox f anchor arena F carrier base lanes station parked hPer hCarrier hClipPair hHistoryDis hHistory
  have hNest : ∀ p ∈ I, (B p).IsNestedIn A := fun p hp => (hGeom p hp).nested
  have hJI (p : ι) (hp : p ∈ J) : p ∈ I := ((mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp).1.1
  have hFoot (p : ι) (hp : p ∈ J) : F p = (Fbox p).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint _ _ _ _ (fun j =>
      (Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) (movie.succAbove j)).2.1))).symm)
  have hParts (p : ι) (hp : p ∈ J) : (arena p).Partitions :=
    openCornerArenas_partitions _ _ _ _ (fun j => (hPer p hp j).1)
  have ht : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; ring
  have hMeet (p : ι) (hp : p ∈ J) : 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧
      sub.lower < level p + (len p : ℤ) := by
    obtain ⟨⟨_, z, hz, hB⟩, _⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
    have hLen : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
      Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) movie).2.1))
    change (B p).lower movie ≤ z ∧ z < (B p).upper movie at hB
    change sub.lower ≤ z ∧ z < sub.upper at hz
    dsimp only [level]
    omega
  have hFinSet :
      (parkedBandPorts J sub.lower sub.width level len).biUnion F =
        (parkedBandPorts J sub.lower sub.width level len).biUnion (fun p => (Fbox p).finsetCells) :=
    Finset.biUnion_congr rfl (fun p hp => hFoot p (Finset.mem_filter.mp hp).1)
  have hZeroRaw := R.eventSubbandAvailable_projectedCharge_zero hP hM hRaw hNest hZero C hC sub hSub hSubPos
  have hCharge :
      finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 := by
    have h : finiteRegionCharge (deleteAxisPalette P movie)
        (base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
      rw [hFinSet]
      exact hZeroRaw
    have q := eventAvailable_projectedCharge_zero_with_history hP hM held clipIndex clips base
      ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)
      h hClipPair hHistoryDis hHistory
    simpa only [parked, station, lanes, Finset.union_assoc] using q
  have hQM : ∀ T ∈ deleteAxisPalette P movie, ∀ j, (T j : ℕ) ∣ (M : ℕ) := by
    intro T hT j
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  have hCCharge (p : ι) (hp : p ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0 :=
    openCornerCarrier_charge_zero_for_periodic_lengths (hP.deleteAxisPalette movie) M hQM
      (anchor p) (side p) (f p) (L p) (hPer p hp 1).2
  have hmC : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hBL, _, hBU, _⟩ := S.band_bounds C hmC
  have hBound : A.lower movie ≤ sub.lower ∧ sub.upper ≤ A.upper movie := by
    have hbot := Int.natCast_nonneg bottom
    have htop := Int.natCast_nonneg top
    exact ⟨by omega, by omega⟩
  have hGroup (z : Cut J level len sub.lower sub.upper) :
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase J level len sub.lower sub.upper F carrier z) = 0 := by
    have h := actualCohortPrefixBase_charge_zero hP (M : ℕ) minimum maxWidth clearance hM
      A I B movie kind sub hBound hGeom hRaw hZero carrier
      (fun p hp => by
        change (Fbox p).finsetCells ⊆ carrier p
        rw [← hFoot p hp]
        exact (hParts p hp).footprint_inCarrier) hCCharge hCarrier z
    have hEq :
        cohortPrefixBase J level len sub.lower sub.upper F carrier z =
        cohortPrefixBase J level len sub.lower sub.upper (fun p => (Fbox p).finsetCells) carrier z := by
      apply Finset.biUnion_congr rfl
      intro t _
      rw [hFoot _ (mem_tags.mp t.property).1]
    rw [hEq]
    exact h
  refine ⟨hFoot, hParts, hMeet, hCharge, ?_, ?_⟩
  · have hLift (u : ℤ) (he : u = sub.upper) (z : Cut J level len sub.lower u) :
        finiteRegionCharge (deleteAxisPalette P movie)
          (cohortPrefixBase J level len sub.lower u F carrier z) = 0 := by
      subst u
      exact hGroup z
    exact hLift _ ht
  · have hr := R.eventSubbandWrapped_readback C hC sub hSub hNest
    have he : physicalBandPunctures J movie sub.lower sub.width level len F =
        physicalBandPunctures J movie sub.lower sub.width level len (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [hFoot p hp]
    have hEx : extrudedRegion movie sub.lower sub.width station =
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) ∪
          extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
      ext x
      simp only [station, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [he, hr, hEx]
    ac_rfl

end ContinuousRectangleTilings.ScheduledMovieRealization

