import Theorems.RectangleTilingsRealizedUniformEventInputs
import Theorems.RectangleTilingsReflectedCohortPortOrigins
import Theorems.RectangleTilingsReflectedEventCompiler

/-! Read the reflected event from the same actual scheduled realization. -/
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings

theorem projectedRegionSlice_reflect_movie (movie : Fin 4) (center z : ℤ) (U : Finset (Site 4)) :
    projectedRegionSlice movie z (reflectRegion movie center U) =
      projectedRegionSlice movie (center - 1 - z) U := by
  ext x
  rw [mem_projectedRegionSlice, mem_reflectRegion, mem_projectedRegionSlice]
  have e : reflectSite movie center (movie.insertNth z x) = movie.insertNth (center - 1 - z) x := by
    funext j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simp [reflectSite]
    · simp [reflectSite]
  rw [e]

namespace ScheduledMovieRealization

open LiteralCohortTags ProjectedArray

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth oldExpansion oldA oldK : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth oldExpansion oldA oldK}

/-- The same realization supplies reflected literal slot charges and
the true physical mask for the reverse event. The reflected coordinates
are based on the two exact endpoints of this original subband. -/
theorem uniformEventInputs_from_reflectedActualSubband {scale : ℕ} {κ : Type}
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
    let center := sub.lower + sub.upper
    let oldLevel (p : ι) := (B p).lower movie
    let len (p : ι) := ((B p).upper movie - (B p).lower movie).toNat
    let level (p : ι) := center - (oldLevel p + (len p : ℤ))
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
      reflectRegion movie center ((R.wrappedPhysical ∩ extrudedRegion movie sub.lower sub.width base) ∪
        extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes)) := by
  classical
  intro J center oldLevel len level Fbox f anchor arena F carrier base lanes station parked
    hPer hCarrier hClipPair hHistoryDis hHistory
  have hNest : ∀ p ∈ I, (B p).IsNestedIn A := fun p hp => (hGeom p hp).nested
  have hJI (p : ι) (hp : p ∈ J) : p ∈ I := ((mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp).1.1
  have hFoot (p : ι) (hp : p ∈ J) : F p = (Fbox p).finsetCells := by
    apply congrArg HalfOpenLatticeBox.finsetCells
    exact openCornerArenas_recovers_footprint _ _ _ _ (fun j =>
      (Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) (movie.succAbove j)).2.1))).symm)
  have hParts (p : ι) (hp : p ∈ J) : (arena p).Partitions :=
    openCornerArenas_partitions _ _ _ _ (fun j => (hPer p hp j).1)
  have ht : sub.lower + (sub.width : ℤ) = sub.upper := by rw [sub.width_cast]; ring
  have hCenter : center - (sub.lower + (sub.width : ℤ)) = sub.lower := by dsimp [center]; omega
  have hLen (p : ι) (hp : p ∈ J) : (len p : ℤ) = (B p).upper movie - (B p).lower movie :=
    Int.toNat_of_nonneg (sub_nonneg.mpr ((hNest p (hJI p hp) movie).2.1))
  have hMeet (p : ι) (hp : p ∈ J) : 0 < len p ∧ level p < sub.lower + (sub.width : ℤ) ∧
      sub.lower < level p + (len p : ℤ) := by
    obtain ⟨⟨_, z, hz, hB⟩, _⟩ := (mem_regularPhysicalMovieBandInventory I B movie kind sub p).mp hp
    change (B p).lower movie ≤ z ∧ z < (B p).upper movie at hB
    change sub.lower ≤ z ∧ z < sub.upper at hz
    have h := hLen p hp
    dsimp only [level, oldLevel, center]
    omega
  have hmC : C ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hC
  obtain ⟨hBL, _, hBU, _⟩ := S.band_bounds C hmC
  have hBound : A.lower movie ≤ sub.lower ∧ sub.upper ≤ A.upper movie := by
    have hbot := Int.natCast_nonneg bottom
    have htop := Int.natCast_nonneg top
    exact ⟨by omega, by omega⟩
  have hClip : reflectRegion movie center R.wrappedPhysical ∩
      extrudedRegion movie sub.lower sub.width base =
      physicalBandPunctures J movie sub.lower sub.width level len F ∪
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
    have old := R.eventSubbandWrapped_readback C hC sub hSub hNest
    dsimp only at old
    have hPhysical :
        physicalBandPunctures J movie sub.lower sub.width oldLevel len (fun p => (Fbox p).finsetCells) =
        physicalBandPunctures J movie sub.lower sub.width oldLevel len F := by
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [hFoot p hp]
    rw [hPhysical] at old
    have hInter (U V : Finset (Site 4)) :
        reflectRegion movie center (U ∩ V) = reflectRegion movie center U ∩ reflectRegion movie center V := by
      ext x
      simp only [mem_reflectRegion, Finset.mem_inter]
    have hEq := congrArg (reflectRegion movie center) old
    rw [hInter, reflectRegion_union, physicalBandPunctures_reflect, reflectRegion_movie_extruded,
      reflectRegion_movie_extruded, hCenter] at hEq
    exact hEq
  have hLast : finiteRegionCharge (deleteAxisPalette P movie)
      (base \ ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)) = 0 := by
    let z := sub.lower + (sub.width : ℤ) - 1
    have hPos : 0 < sub.width := by omega
    have hAmbient : (A.reflect movie center).lower movie ≤ z ∧ z < (A.reflect movie center).upper movie := by
      simp only [HalfOpenLatticeBox.reflect, Function.update_self, center, z]
      omega
    have hc : reflectRegion movie center R.wrappedPhysical ∩
        extrudedRegion movie sub.lower sub.width (projectedLatticeBox (A.reflect movie center) movie).finsetCells =
        physicalBandPunctures J movie sub.lower sub.width level len F ∪
          extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) := by
      simpa only [projectedLatticeBox_reflect_movie] using hClip
    have hSlice := finalBandResidual_slice_eq movie (A.reflect movie center) (reflectRegion movie center R.wrappedPhysical)
      J sub.lower sub.width hPos level len F (R.eventRunStationary C) hAmbient hc
    rw [projectedLatticeBox_reflect_movie, ← reflectRegion_box, ← reflectRegion_sdiff,
      projectedRegionSlice_reflect_movie] at hSlice
    rw [← hSlice]
    exact R.projectedSlice_wrappedResidual_charge_zero hP hM hRaw hNest hZero _
  have hCharge : finiteRegionCharge (deleteAxisPalette P movie) (base \ parked) = 0 := by
    have q := eventAvailable_projectedCharge_zero_with_history hP hM held clipIndex clips base
      ((parkedBandPorts J sub.lower sub.width level len).biUnion F ∪ R.eventRunStationary C)
      hLast hClipPair hHistoryDis hHistory
    simpa only [parked, station, lanes, Finset.union_assoc] using q
  have hQM : ∀ T ∈ deleteAxisPalette P movie, ∀ j, (T j : ℕ) ∣ (M : ℕ) := by
    intro T hT j
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (movie.succAbove j)
  have hCCharge (p : ι) (hp : p ∈ J) :
      finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0 :=
    openCornerCarrier_charge_zero_for_periodic_lengths (hP.deleteAxisPalette movie) M hQM
      (anchor p) (side p) (f p) (L p) (hPer p hp 1).2
  have hAt (z : ℤ) (hz : sub.lower ≤ z ∧ z < sub.lower + (sub.width : ℤ)) :
      finiteRegionCharge (deleteAxisPalette P movie) ((activeProjectedPorts J level len z).biUnion F) =
        finiteRegionCharge (deleteAxisPalette P movie) base := by
    let old := center - 1 - z
    have ho : sub.lower ≤ old ∧ old < sub.upper := by dsimp [old, center]; omega
    have hRawSlice := actualNativeSlice_charge_eq_ambient hP (M : ℕ) minimum maxWidth clearance hM
      A I B movie kind sub old ⟨hBound.1.trans ho.1, ho.2.trans_le hBound.2⟩ ho hGeom hRaw hZero
    dsimp only at hRawSlice
    rw [projectedRegionSlice_extrudedRegion_biUnion] at hRawSlice
    have hActive : activeProjectedPorts J level len z = activeProjectedPorts J oldLevel len old := by
      ext p
      simp only [activeProjectedPorts, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hl, hu⟩
        refine ⟨hp, ?_, ?_⟩ <;> dsimp only [level, old] at hl hu ⊢ <;> omega
      · rintro ⟨hp, hl, hu⟩
        refine ⟨hp, ?_, ?_⟩ <;> dsimp only [level, old] at hl hu ⊢ <;> omega
    have hActiveFoot : (activeProjectedPorts J oldLevel len old).biUnion F =
        (activeProjectedPorts J oldLevel len old).biUnion (fun p => (Fbox p).finsetCells) := by
      apply Finset.biUnion_congr rfl
      intro p hp
      exact hFoot p (Finset.mem_filter.mp hp).1
    rw [hActive, hActiveFoot]
    exact hRawSlice
  refine ⟨hFoot, hParts, hMeet, hCharge, ?_, ?_⟩
  · intro z
    have hz := cut_inside J level len sub.lower (sub.lower + (sub.width : ℤ)) z
    exact cohortPrefixBase_charge_zero_of_adjacentSlices J level len sub.lower (sub.lower + (sub.width : ℤ))
      F carrier z (fun p hp => (hParts p hp).footprint_inCarrier) hCCharge hCarrier
      ((hAt (z.val - 1) ⟨by omega, by omega⟩).trans ((hAt z.val ⟨by omega, hz.2⟩).symm))
  · have hInter (U V : Finset (Site 4)) :
        reflectRegion movie center (U ∩ V) = reflectRegion movie center U ∩ reflectRegion movie center V := by
      ext x
      simp only [mem_reflectRegion, Finset.mem_inter]
    have hEx : extrudedRegion movie sub.lower sub.width station =
        extrudedRegion movie sub.lower sub.width (R.eventRunStationary C) ∪
          extrudedRegion movie sub.lower sub.width (held.footprintSupport ∪ lanes) := by
      ext x
      simp only [station, mem_extrudedRegion, Finset.mem_union]
      tauto
    rw [reflectRegion_union, hInter, reflectRegion_movie_extruded, reflectRegion_movie_extruded, hCenter, hClip, hEx]
    ac_rfl

end ScheduledMovieRealization

end ContinuousRectangleTilings

