import Theorems.RectangleTilingsStartingColumnCollarUpper
import Theorems.RectangleTilingsWallStartingFaceExports
import Theorems.RectangleTilingsStartingColumnCollarExports
import Theorems.RectangleTilingsLiteralMoviePortFootprints
import Theorems.RectangleTilingsRefineStageReserves

/-! The positive literal starting-column collar, including its directly tiled corner. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

private theorem upperExtrudedUnion (movie : Fin 4) (start : ℤ) (height : ℕ)
    (A B : Finset (Site 3)) :
    extrudedRegion movie start height (A ∪ B) =
      extrudedRegion movie start height A ∪ extrudedRegion movie start height B := by
  ext x
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

/-- The two collar prisms and the periodic corner form one exact
positive upper patch with just the two protected outgoing streams.
The corner contributes no stream. -/
theorem exists_wallPositiveUpperCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < minimum ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) →
      max minimum (2 * width + (M : ℕ)) ≤ height →
      let full := extrudedRegion movie start height (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells)
      ∃ (ports : Finset (Site 4)) (S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports),
        S.count = 2 ∧
        (∀ t j, j ≠ S.normal t → (width : ℤ) ≤ (S.box t).upper j - (S.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, S.normal t = movie.succAbove (normal k) ∧
          (S.box t).lower (S.normal t) = (C.face k).lower (normal k) ∧
          (S.box t).upper (S.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + margin ≤ (S.box t).lower (S.normal t) ∧
          (S.box t).upper (S.normal t) + margin ≤ B.upper (normal k)) ∧
        (∀ t, (S.footprint t).SeparatedBy C.original.footprint clearance) ∧
        (Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
         finiteRegionCharge P ports = finiteRegionCharge P full ∧
         (∀ t, if C.reflected 0 then (S.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
           else C.original.footprint.upper 0 + clearance ≤ (S.footprint t).lower 0) ∧
         (∀ t j, movie.succAbove j ≠ S.normal t →
           guard ≤ (S.box t).lower (movie.succAbove j) - B.lower j ∧
           guard ≤ B.upper j - (S.box t).upper (movie.succAbove j)) := by
  obtain ⟨minimum, hMin, fillCore⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨radius, hRad, fillFace⟩ := exists_wallProtectedFaceExports_four_with_x M width hWidth retile guard hGuard
  refine ⟨minimum, radius, hMin, hRad, ?_⟩
  intro C B clearance margin movie start height hClear hNest hFaceNest hNear hFar hPeriod hExt hFoot hCorner hHeight full
  obtain ⟨Q, hQ, hApart, hX, hInset⟩ := fillFace C B clearance margin movie start height hClear hNest hFaceNest hNear hFar
    hPeriod hExt hFoot ((le_max_right _ _).trans hHeight)
  let face (k : Fin 2) := extrudedRegion movie start height (C.face k).finsetCells
  let patch := extrudedRegion movie start height C.corner.finsetCells
  let ports := Finset.univ.biUnion fun k => (Q k).finsetCells
  have hFaceDisj : Pairwise fun k l => Disjoint (face k) (face l) :=
    fun _ _ h => extrudedRegion_disjoint movie start height (C.faces_disjoint h)
  have hSub (k : Fin 2) : (Q k).finsetCells ⊆ face k := (hQ k).2.2.2.2.2.2.2.1
  have hTile (k : Fin 2) : FiniteRegionTiling P (face k \ (Q k).finsetCells) := (hQ k).2.2.2.2.2.2.2.2.1
  have hFaces : FiniteRegionTiling P ((Finset.univ.biUnion face) \ ports) := by
    exact FiniteRegionTiling.biUnion_relative Finset.univ face (fun k => (Q k).finsetCells)
      (fun _ _ _ _ h => hFaceDisj h) (fun k _ => hSub k) (fun k _ => hTile k)
  have hFillCorner : FiniteRegionTiling P patch :=
    fillCore M hM _ (C.cornerCoreCover M minimum (fun k => (hPeriod k).2) hCorner)
      movie start height ((le_max_left _ _).trans hHeight)
  have hD (k : Fin 2) : Disjoint (face k) patch := by
    exact extrudedRegion_disjoint movie start height (C.face_corner_disjoint k)
  have hPatch : Disjoint (Finset.univ.biUnion face) patch := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨k, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hD k) hu hv
  have hAll : (Finset.univ.biUnion face) ∪ patch = full := by
    have hTwo : Finset.univ.biUnion face = face 0 ∪ face 1 := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨k, hk⟩
        fin_cases k
        · exact Or.inl hk
        · exact Or.inr hk
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    rw [hTwo]
    change (extrudedRegion movie start height (C.face 0).finsetCells ∪
      extrudedRegion movie start height (C.face 1).finsetCells) ∪
      extrudedRegion movie start height C.corner.finsetCells =
      extrudedRegion movie start height (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells)
    exact ((upperExtrudedUnion movie start height _ _).trans
      (congrArg (fun p => p ∪ patch) (upperExtrudedUnion movie start height _ _))).symm
  have hPortSub : ports ⊆ Finset.univ.biUnion face := by
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨k, hk, hSub k hu⟩
  have hPortFull : ports ⊆ full := hPortSub.trans (hAll ▸ Finset.subset_union_left)
  have hActual := hFaces.union hFillCorner (hPatch.mono_left Finset.sdiff_subset)
  have hExact : ((Finset.univ.biUnion face) \ ports) ∪ patch = full \ ports := by
    rw [← hAll]
    ext u
    have hn : u ∈ patch → u ∉ ports := fun hu hv => Finset.disjoint_left.mp hPatch (hPortSub hv) hu
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hExact] at hActual
  let S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports :=
    { count := 2
      count_le := le_rfl
      box := Q
      normal := fun k => movie.succAbove (normal k)
      normal_ne := fun k => Fin.succAbove_ne _ _
      normal_pos := by
        intro k
        rw [(hQ k).1, (hQ k).2.1, ← sub_pos, C.face_normal_width]
        exact Int.natCast_pos.mpr (hPeriod k).1
      periodic := by
        intro k
        rw [(hQ k).1, (hQ k).2.1, C.face_normal_width]
        exact Int.natCast_dvd_natCast.mpr (hPeriod k).2
      transverse := by
        intro k j hj
        obtain ⟨hl, hu⟩ := (hQ k).2.2.2.1 j hj
        exact ⟨(Int.natCast_pos.mpr hWidth).trans_le hl, by simpa only [Nat.cast_add] using hu.le⟩
      on_face := fun k => (hQ k).2.2.1
      disjoint := fun k l h => (hFaceDisj h).mono (hSub k) (hSub l)
      cover := rfl }
  refine ⟨ports, S, rfl, fun k j hj => ((hQ k).2.2.2.1 j hj).1, ?_,
    fun k => (hQ k).2.2.2.2.2.2.1, hApart, hPortFull, hActual, ?_, hX, ?_⟩
  · intro k
    exact ⟨k, rfl, (hQ k).1, (hQ k).2.1, (hQ k).2.2.2.2.1, (hQ k).2.2.2.2.2.1⟩
  · have hCharge := finiteRegionCharge_sdiff_of_subset P full ports hPortFull
    rw [hActual.charge_eq_zero] at hCharge
    exact (sub_eq_zero.mp hCharge.symm).symm
  · intro k j hj
    exact hInset k j (fun h => hj (congrArg movie.succAbove h))

end ContinuousRectangleTilings.StartingColumnCollar
