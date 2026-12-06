import Theorems.RectangleTilingsStartingCollarStage
import Theorems.RectangleTilingsWallStartingUpper

/-! Compile the two physical starting collars with their real wall bounds intact. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

private def certifyDirectCut {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    (C : StartingColumnCollar) (upper scale height : ℕ) (start cut : ℤ)
    (hCut : start ≤ cut ∧ cut ≤ start + (height : ℤ))
    (ports : Finset (Site 4)) (S : LiteralMoviePorts M movie (start + (height : ℤ)) upper 2 true ports)
    (hPorts : ports ⊆ literalTailRegion movie cut (start + (height : ℤ)) C.directBase)
    (hBelow : FiniteRegionTiling P (literalPrefixRegion movie start cut C.directCore))
    (hAbove : FiniteRegionTiling P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase \ ports)) :
    LiteralCohortStageCertificate P M movie scale upper 2 start cut height C.directBase C.directInput
      (Fin.elim0 : Fin 0 → Atom P) := by
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hF : (front : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.1)
  have hR : (rear : ℤ) = start + (height : ℤ) - cut := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.2)
  have hCut' : start + (front : ℤ) = cut := by omega
  have hSum : front + rear = height := by omega
  have hCore : C.directBase \ C.directInput = C.directCore := by
    change C.directBase \ (C.directBase \ C.directCore) = _
    rw [sdiff_sdiff_right_self]
    exact Finset.inter_eq_right.mpr C.directCore_subset
  have hRow : arrayRowBase movie scale (Fin.elim0 : Fin 0 → Atom P) = ∅ := by
    simp [arrayRowBase]
  have hUpper : FiniteRegionTiling P (extrudedRegion movie (start + (front : ℤ)) rear (C.directBase \ ∅) \ ports) := by
    rw [hCut', Finset.sdiff_empty]
    exact hAbove
  have hLower : FiniteRegionTiling P (extrudedRegion movie start front (C.directBase \ C.directInput)) := by
    rw [hCore]
    exact hBelow
  have hPort' : ports ⊆ extrudedRegion movie (start + (front : ℤ)) rear (C.directBase \ ∅) := by
    rw [hCut', Finset.sdiff_empty]
    exact hPorts
  have hOuter : FiniteRegionTiling P (extrudedRegion movie start (front + rear) (C.directBase \ C.directBase)) := by
    rw [sdiff_self]
    change FiniteRegionTiling P (extrudedRegion movie start (front + rear) ∅)
    have hEmpty : extrudedRegion movie start (front + rear) ∅ = ∅ := by
      ext x
      simp [mem_extrudedRegion]
    rw [hEmpty]
    exact FiniteRegionTiling.empty _
  have hTile := networkPrefix_assemble_with_exports movie start front rear C.directBase C.directBase
    C.directInput ∅ ports Finset.Subset.rfl Finset.sdiff_subset (Finset.empty_subset _) hPort' hOuter hLower hUpper
  rw [hSum, hCut'] at hTile
  refine ⟨hCut, Finset.sdiff_subset, by rw [hRow]; exact Finset.empty_subset _, fun j => Fin.elim0 j,
    fun j => Fin.elim0 j, ports, S, ?_, ?_⟩
  · simpa only [hRow, Finset.sdiff_empty] using hPorts
  · simpa only [hRow] using hTile

/-- The two independent face collars compile as one actual local
certificate. The directly tiled corner remains closed, and the two
real streams retain normal intervals and own-column clearance. -/
theorem exists_wallDirectStartingStage_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ lower minimum upper : ℕ, ∃ radius : ℤ, 0 < lower ∧ 0 < minimum ∧ 0 < upper ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start cut : ℤ) (height scale : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, (M : ℕ) ∣ C.extensionWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) →
      (∀ k j, (lower : ℤ) ≤ (C.extension k).upper j - (C.extension k).lower j) →
      start + (lower : ℤ) ≤ cut → cut + (upper : ℤ) ≤ start + (height : ℤ) →
      ∃ X : LiteralCohortStageCertificate P M movie scale (width + M) 2 start cut height C.directBase C.directInput
        (Fin.elim0 : Fin 0 → Atom P),
        X.streams.count = 2 ∧
        (∀ t j, j ≠ X.streams.normal t → (width : ℤ) ≤ (X.streams.box t).upper j - (X.streams.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, X.streams.normal t = movie.succAbove (normal k) ∧
          (X.streams.box t).lower (X.streams.normal t) = (C.face k).lower (normal k) ∧
          (X.streams.box t).upper (X.streams.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + margin ≤ (X.streams.box t).lower (X.streams.normal t) ∧
          (X.streams.box t).upper (X.streams.normal t) + margin ≤ B.upper (normal k)) ∧
        (∀ t, (X.streams.footprint t).SeparatedBy C.original.footprint clearance) ∧
        (Pairwise fun t u => (X.streams.footprint t).SeparatedBy (X.streams.footprint u) guard) ∧
        finiteRegionCharge P X.ports =
          finiteRegionCharge P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase) ∧
        (∀ t, if C.reflected 0 then (X.streams.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + clearance ≤ (X.streams.footprint t).lower 0) ∧
        (∀ t j, movie.succAbove j ≠ X.streams.normal t →
          guard ≤ (X.streams.box t).lower (movie.succAbove j) - B.lower j ∧
          guard ≤ B.upper j - (X.streams.box t).upper (movie.succAbove j)) := by
  obtain ⟨lower, hL, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨minimum, radius, hMin, hRad, fillUpper⟩ :=
    exists_wallPositiveUpperCollar_four hP M hM width hWidth retile guard hGuard
  let upper := max minimum (2 * width + (M : ℕ))
  refine ⟨lower, minimum, upper, radius, hL, hMin, hMin.trans_le (le_max_left _ _), hRad, ?_⟩
  intro C B clearance margin movie start cut height scale hClear hB hFaceNest hNear hFar hPeriod hExt hFree hFoot hCorner
    hFat hBefore hAfter
  let front := (cut - start).toNat
  let rear := (start + (height : ℤ) - cut).toNat
  have hCut : start ≤ cut ∧ cut ≤ start + (height : ℤ) := by
    have hl := Int.natCast_nonneg lower
    have hu := Int.natCast_nonneg upper
    omega
  have hF : (front : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.1)
  have hR : (rear : ℤ) = start + (height : ℤ) - cut := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.2)
  have hFront : lower ≤ front := by omega
  have hRear : upper ≤ rear := by omega
  have ht : cut + (rear : ℤ) = start + (height : ℤ) := by omega
  have hLow : FiniteRegionTiling P (literalPrefixRegion movie start cut C.directCore) :=
    fillLower M hM C.directCore (C.extensionsCoreCover M lower hExt (fun k => (hPeriod k).2) hFat)
      movie start front hFront
  obtain ⟨ports, S, hCount, hWidth', hEnds, hOwn, hApart, hPorts, hPositive, hCharge, hX, hInset⟩ :=
    fillUpper C B clearance margin movie cut rear hClear hB hFaceNest hNear hFar hPeriod hFree hFoot hCorner hRear
  -- Transport the full tuple at once to preserve the stream indices.
  have hFinal : ∃ V : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports,
      V.count = 2 ∧
      (∀ t j, j ≠ V.normal t → (width : ℤ) ≤ (V.box t).upper j - (V.box t).lower j) ∧
      (∀ t, ∃ k : Fin 2, V.normal t = movie.succAbove (normal k) ∧
        (V.box t).lower (V.normal t) = (C.face k).lower (normal k) ∧
        (V.box t).upper (V.normal t) = (C.face k).upper (normal k) ∧
        B.lower (normal k) + margin ≤ (V.box t).lower (V.normal t) ∧
        (V.box t).upper (V.normal t) + margin ≤ B.upper (normal k)) ∧
      (∀ t, (V.footprint t).SeparatedBy C.original.footprint clearance) ∧
      (Pairwise fun t u => (V.footprint t).SeparatedBy (V.footprint u) guard) ∧
      (∀ t, if C.reflected 0 then (V.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
        else C.original.footprint.upper 0 + clearance ≤ (V.footprint t).lower 0) ∧
      (∀ t j, movie.succAbove j ≠ V.normal t →
        guard ≤ (V.box t).lower (movie.succAbove j) - B.lower j ∧
        guard ≤ B.upper j - (V.box t).upper (movie.succAbove j)) := by
    rw [← ht]
    exact ⟨S, hCount, hWidth', hEnds, hOwn, hApart, hX, hInset⟩
  obtain ⟨V, h1, h2, h3, h4, h5, h6, h7⟩ := hFinal
  let X := C.certifyDirectCut (width + M) scale height start cut hCut ports V hPorts hLow hPositive
  exact ⟨X, h1, h2, h3, h4, h5, hCharge, h6, h7⟩

end ContinuousRectangleTilings.StartingColumnCollar
