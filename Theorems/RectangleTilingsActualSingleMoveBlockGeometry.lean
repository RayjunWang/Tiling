import Theorems.RectangleTilingsConnectedPlaneGridChart
import Theorems.RectangleTilingsSingleMovePhase
import Theorems.RectangleTilingsActualPhaseFrameGuards

/-! Actual W/E masks and unchanged endpoint boxes supply the one-move
geometry. All chart and owner indices are constructed; normal fits,
widths, source separation and literal grid avoidance remain physical data. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actualSingleMove_stationaryMask_movieFirst {ι ρ : Type}
    (movie : Fin 4) (axis : Fin 3) (e : Fin 3 ≃ Fin 3)
    (hMovie : (movie.succAbove axis).succAbove (e 0) = movie)
    (time : ℤ) (height : ℕ) (A : HalfOpenLatticeBox 3)
    (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) :
    let target := movie.succAbove axis
    let f := phaseLateralEquiv movie axis e hMovie
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let rib := Sum.elim (fun p => phaseLateralBox (W p) axis f) (fun p => phaseLateralBox (E p) axis f)
    reindexRegion e ((projectedLatticeBox (extrudedBox movie time height A) target).finsetCells \
      ((I.biUnion fun p => lateral (W p)) ∪ J.biUnion (fun p => lateral (E p)))) =
      cohortCommonExterior (tailPrismBox time height (phaseLateralBox A axis f)) (I.disjSum J)
        (fun p => tailPrismBox time height (rib p)) := by
  intro target f lateral rib
  have hProjected (B : HalfOpenLatticeBox 3) : reindexRegion e (lateral B) =
      (tailPrismBox time height (phaseLateralBox B axis f)).finsetCells := by
    rw [show lateral B = (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells from rfl,
      ← HalfOpenLatticeBox.reindex_finsetCells, projected_stationary_phase_movieFirst movie axis e hMovie]
  rw [reindexRegion_sdiff, reindexRegion_union, reindexRegion_biUnion, reindexRegion_biUnion]
  change reindexRegion e (lateral A) \ _ = _
  rw [hProjected]
  simp_rw [hProjected]
  ext u
  simp only [cohortCommonExterior, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_disjSum]
  constructor
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), hp⟩
    · exact hNo (Or.inl ⟨q, hq, hp⟩)
    · exact hNo (Or.inr ⟨q, hq, hp⟩)
  · rintro ⟨hu, hNo⟩
    refine ⟨hu, ?_⟩
    rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
    · exact hNo ⟨Sum.inl p, Or.inl ⟨p, hp, rfl⟩, hu⟩
    · exact hNo ⟨Sum.inr p, Or.inr ⟨p, hp, rfl⟩, hu⟩

theorem singleMoveBlockGeometry_of_planeChart
    {minimum bound gap depth mesh height : ℕ} {time : ℤ} {region : Finset (Site 3)}
    (hMinimum : 0 < minimum) (A : ExteriorFatChart (mesh : ℤ) region)
    (lateral : Fin 2 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell (fullHeightPlaneLevels time height lateral))
    (input output : HalfOpenLatticeBox 3) (active : Prop)
    (hSep : input.SeparatedBy output (gap : ℤ))
    (hEndpoint : ∀ b : Bool, active → let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      Fin.cons time (tailLatticeBox H).lower ∈ region ∧
      ∀ j : Fin 2, ∀ q, q ∈ lateral j →
        q ≤ H.lower j.succ - (depth : ℤ) ∨ H.upper j.succ + (depth : ℤ) ≤ q) :
    Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height region input output active) := by
  classical
  let H (b : Bool) := if b then output else input
  have hFull (v : Fin A.count) : (A.cell v).lower 0 = time ∧ (A.cell v).upper 0 = time + (height : ℤ) :=
    fullHeightPlaneLevels_movie (hGrid v)
  have hOwner (b : Bool) (ha : active) : ∃ v, (H b).IsNestedIn (A.cell v) ∧
      ∀ j : Fin 2, (depth : ℤ) ≤ (H b).lower j.succ - (A.cell v).lower j.succ ∧
        (depth : ℤ) ≤ (A.cell v).upper j.succ - (H b).upper j.succ := by
    obtain ⟨hNormal, hWidths, _, hSeed, hAvoid⟩ := hEndpoint b ha
    exact A.literalEndpointWindow_owner lateral hGrid (H b) depth hNormal
      (fun j => by
        have hw := (hWidths j.succ).1
        change (minimum : ℤ) ≤ (H b).upper j.succ - (H b).lower j.succ at hw
        have hm := Int.natCast_pos.mpr hMinimum
        omega) hSeed hAvoid
  let owner (b : Bool) : Fin A.count := if ha : active then (hOwner b ha).choose else A.root
  have hOwnerData (b : Bool) (ha : active) : (H b).IsNestedIn (A.cell (owner b)) ∧
      ∀ j : Fin 2, (depth : ℤ) ≤ (H b).lower j.succ - (A.cell (owner b)).lower j.succ ∧
        (depth : ℤ) ≤ (A.cell (owner b)).upper j.succ - (H b).upper j.succ := by
    simpa only [owner, dif_pos ha] using (hOwner b ha).choose_spec
  refine ⟨{
    chart := A
    start := owner false
    finish := owner true
    full := hFull
    terminalSep := hSep
    terminal := ?_
  }⟩
  intro b ha B H'
  have hIndex : (if b then owner true else owner false) = owner b := by cases b <;> rfl
  have hB : B = A.cell (owner b) := congrArg A.cell hIndex
  have hH : H' = H b := rfl
  rw [hB, hH]
  obtain ⟨hn, hw, ht, _⟩ := hEndpoint b ha
  refine ⟨(hOwnerData b ha).1, hw, ?_, ?_⟩
  · rw [(hFull _).1, (hFull _).2]
    exact ht
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have hm := (hOwnerData b ha).2 k
    exact ⟨by omega, by omega⟩

theorem singleMoveBlockGeometry_from_connectedPlaneGrid {ι : Type}
    (minimum bound gap depth mesh height : ℕ) (hMinimum : 0 < minimum)
    (hHeight : mesh ≤ height) (time : ℤ) (B : HalfOpenLatticeBox 2)
    (I : Finset ι) (rib : ι → HalfOpenLatticeBox 2) (lateral : Fin 2 → Finset ℤ)
    (hWall : ∀ j, B.lower j ∈ lateral j ∧ B.upper j ∈ lateral j)
    (hRib : ∀ p ∈ I, ∀ j, (rib p).lower j ∈ lateral j ∧ (rib p).upper j ∈ lateral j)
    (hGap : ∀ j x y, x ∈ lateral j → y ∈ lateral j → x < y → (mesh : ℤ) ≤ y - x)
    (input output : HalfOpenLatticeBox 3) (active : Prop)
    (hSep : input.SeparatedBy output (gap : ℤ)) :
    let region := cohortCommonExterior (tailPrismBox time height B) I (fun p => tailPrismBox time height (rib p))
    RegionPathConnected WireGridAdjacent (region : Set (Site 3)) → region.Nonempty →
    (∀ b : Bool, active → let H := if b then output else input
      (time ≤ H.lower 0 ∧ H.lower 0 ≤ H.upper 0 ∧ H.upper 0 ≤ time + (height : ℤ)) ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = time ∨ (gap : ℤ) ≤ H.lower 0 - time) ∧
        (H.upper 0 = time + (height : ℤ) ∨ (gap : ℤ) ≤ time + (height : ℤ) - H.upper 0)) ∧
      Fin.cons time (tailLatticeBox H).lower ∈ region ∧
      ∀ j : Fin 2, ∀ q, q ∈ lateral j →
        q ≤ H.lower j.succ - (depth : ℤ) ∨ H.upper j.succ + (depth : ℤ) ≤ q) →
    Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height region input output active) := by
  intro region hConnected hNE hEndpoint
  obtain ⟨A, hGrid, _⟩ := exists_fixedGapPlaneChart_of_connected mesh height hHeight time B I rib lateral
    hWall hRib hGap hConnected hNE
  exact singleMoveBlockGeometry_of_planeChart hMinimum A lateral hGrid input output active hSep hEndpoint

end ContinuousRectangleTilings
