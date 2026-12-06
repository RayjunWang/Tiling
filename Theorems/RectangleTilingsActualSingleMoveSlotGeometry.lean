import Theorems.RectangleTilingsMixedNativePlaneGridChart
import Theorems.RectangleTilingsSingleMoveMovieFirstEndpoints

/-! Render every literal normal block of one selected phase window.
The W/E activity masks are the same masks consumed by SingleMovePhase.
All source owners and the exact stationary atlas are constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry
    {M : ℕ+} {movie : Fin 4} {r : CollectorPhaseGroup M} {pad : ℕ}
    (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
    (source : PeriodicMovieClip M movie) (shift : Site 3) (hPhase : source.phaseGroup = r)
    (time : ℤ) (height before after minimum bound gap depth mesh gridMesh : ℕ)
    (hMinimum : 0 < minimum) (hMesh : 0 < mesh) (hMeshGrid : mesh ≤ gridMesh) (hHeight : mesh ≤ height)
    (hTime : before + after + gap ≤ height)
    (hBefore : minimum ≤ before ∧ before ≤ bound) (hAfter : minimum ≤ after ∧ after ≤ bound)
    (hWidth : ∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ))
    (hMargin : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth : ℤ) ≤ A.upper j)
    (hMoved : ∀ j ≠ source.normal, A.lower j + (depth : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth : ℤ) ≤ A.upper j)
    (hKeep : shift source.normal = 0) (gridPhase : Site 2)
    {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) :
    let axis := r.1
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    let cuts := fun j => wallTrimmedGridCuts (plane.lower j) (plane.upper j) (gridPhase j) gridMesh
    let ambient := tailPrismBox time height plane
    let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
    let foreign := fun p => tailPrismBox time height (phaseLateralBox (E p) axis f)
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE := fun k => J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let active := fun k => source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    let projected := fun B : HalfOpenLatticeBox 3 => (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    (∀ j, (gridMesh : ℤ) ≤ plane.upper j - plane.lower j) →
    (∀ p ∈ I, ∀ j, (phaseLateralBox (W p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (W p) axis f).upper j ∈ cuts j) →
    (∀ p ∈ J, ∀ j, (phaseLateralBox (E p) axis f).lower j ∈ cuts j ∧ (phaseLateralBox (E p) axis f).upper j ∈ cuts j) →
    (∀ b j q, q ∈ cuts j → q ≤ (phaseLateralBox (sourceFoot b) axis f).lower j - (depth : ℤ) ∨
      (phaseLateralBox (sourceFoot b) axis f).upper j + (depth : ℤ) ≤ q) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b p, p ∈ I → Disjoint (sourceFoot b).finsetCells (W p).finsetCells) →
    (∀ b p, p ∈ J → Disjoint (sourceFoot b).finsetCells (E p).finsetCells) →
    (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
    (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient ∧ (∀ j, (foreign p).lower j < (foreign p).upper j) ∧
      ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
    ∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e ((projectedLatticeBox (extrudedBox movie time height A) target).finsetCells \
        (((activeW k).biUnion fun p => projected (W p)) ∪ (activeE k).biUnion (fun p => projected (E p)))))
      input output (active k)) := by
  intro axis target e f plane cuts ambient native foreign sourceFoot z activeW activeE active L R input output projected
    hSpan hWGrid hEGrid hCutAvoid hSourceNest hSourceW hSourceE hNativePath hNativeNE hForeign hPair hClear k hk
  have hAxis : source.normal = axis := congrArg Prod.fst hPhase
  have hMovie : target.succAbove (e 0) = movie := phaseMovieFirstEquiv_spec movie axis
  have hTerminal := source.singleMove_movieFirstEndpoints shift A time height before after minimum bound gap depth
    hTime hBefore hAfter hWidth hMargin hMoved
  dsimp only at hTerminal
  simp only [PeriodicMovieClip.axis, hAxis] at hTerminal
  obtain ⟨hTerminalSep, hTerminalData⟩ := hTerminal
  have active_bounds (p : ι) (hp : p ∈ activeW k) :
      (W p).lower axis ≤ z k ∧ z k < (W p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    exact ⟨h.1, by omega⟩
  have hEW (p : ρ) (hp : p ∈ activeE k) : (E p).lower axis ≤ z k ∧ z k < (E p).upper axis := by
    have h := (Finset.mem_filter.mp hp).2
    have hm : (0 : ℤ) < M := Int.natCast_pos.mpr M.pos
    exact ⟨h.1, by omega⟩
  have hEsep : ((activeE k : Finset ρ) : Set ρ).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) 1 := by
    intro p hp q hq hne
    obtain ⟨j, hj⟩ := (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne).phaseLateral_of_common_axis
      (by omega) (z k) (hEW p hp) (hEW q hq) f
    exact ⟨j.succ, hj⟩
  have hEclear (p : ρ) (hp : p ∈ activeE k) (q : ι) (hq : q ∈ activeW k) :
      (foreign p).SeparatedBy (native q) 1 := by
    obtain ⟨j, hj⟩ := (hClear p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1).phaseLateral_of_common_axis
      (by omega) (z k) (hEW p hp) (active_bounds q hq) f
    exact ⟨j.succ, hj⟩
  obtain ⟨chart, hGrid, _⟩ := exists_mixedNativePlaneGridChart mesh height hHeight time plane
    (activeW k) (fun p => phaseLateralBox (W p) axis f) (activeE k) (fun p => phaseLateralBox (E p) axis f) cuts
    (hNativePath k hk) (hNativeNE k hk)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).2.1)
    (fun p hp => (hForeign p (Finset.mem_filter.mp hp).1).2.2) hEsep hEclear
    (fun j => wallTrimmedGridCuts_walls _ _ _ _)
    (fun p hp => hWGrid p (Finset.mem_filter.mp hp).1)
    (fun p hp => hEGrid p (Finset.mem_filter.mp hp).1)
    (fun j x y hx hy hxy => (Int.ofNat_le.mpr hMeshGrid).trans (wallTrimmedGridCuts_gap _ _ _ _ (hSpan j) x y hx hy hxy))
  have hTail (b : Bool) : tailLatticeBox (if b then output else input) = phaseLateralBox (sourceFoot b) axis f := by
    cases b
    · exact phaseLateralBox_eq_stationary_tail movie axis e hMovie time before source.footprint
    · exact phaseLateralBox_eq_stationary_tail movie axis e hMovie _ after (source.footprint.translate shift)
  have hSeed (b : Bool) (ha : active k) : Fin.cons time (tailLatticeBox (if b then output else input)).lower ∈
      ambient.finsetCells \ (((activeW k).biUnion fun p => (native p).finsetCells) ∪ (activeE k).biUnion (fun p => (foreign p).finsetCells)) := by
    rw [hTail]
    have hSourceActive : (sourceFoot b).lower axis ≤ z k ∧ z k < (sourceFoot b).upper axis := by
      have hn := source.normalLength_cast
      have hs : source.normalStart = source.footprint.lower axis := by simp only [PeriodicMovieClip.normalStart, hAxis]
      rw [hAxis, hs] at hn
      change source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ) at ha
      cases b
      · change source.footprint.lower axis ≤ z k ∧ z k < source.footprint.upper axis
        omega
      · have ht : shift axis = 0 := hAxis ▸ hKeep
        change shift axis + source.footprint.lower axis ≤ z k ∧ z k < shift axis + source.footprint.upper axis
        rw [ht]
        omega
    have hPos (j : Fin 3) (hj : j ≠ axis) : (sourceFoot b).lower j < (sourceFoot b).upper j := by
      have hj' : j ≠ source.normal := by simpa only [hAxis] using hj
      have hw := (hWidth j hj').1
      have hm := Int.natCast_pos.mpr hMinimum
      cases b
      · change source.footprint.lower j < source.footprint.upper j
        omega
      · change shift j + source.footprint.lower j < shift j + source.footprint.upper j
        omega
    have hs := actualSingleMove_endpoint_seed A (sourceFoot b) ((activeW k).disjSum (activeE k)) (Sum.elim W E)
      axis f (z k) time height (hMesh.trans_le hHeight) (hSourceNest b) hSourceActive hPos
      (by rintro (p | p) hp
          · exact active_bounds p (Finset.inl_mem_disjSum.mp hp)
          · exact hEW p (Finset.inr_mem_disjSum.mp hp))
      (by rintro (p | p) hp
          · exact hSourceW b p (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1
          · exact hSourceE b p (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1)
    have hCombined : (fun p => tailPrismBox time height (phaseLateralBox ((Sum.elim W E) p) axis f)) = Sum.elim native foreign := by
      funext p; cases p <;> rfl
    rw [hCombined, cohortCommonExterior_disjSum] at hs
    exact hs
  have hGeometry := singleMoveBlockGeometry_of_planeChart (bound := bound) (gap := gap) (depth := depth)
    hMinimum chart cuts hGrid input output (active k)
    hTerminalSep (fun b ha => by
      obtain ⟨hn, hw, hc, _⟩ := hTerminalData b
      refine ⟨hn, hw, hc, hSeed b ha, ?_⟩
      change ∀ j : Fin 2, ∀ q, q ∈ cuts j →
        q ≤ (tailLatticeBox (if b then output else input)).lower j - (depth : ℤ) ∨
          (tailLatticeBox (if b then output else input)).upper j + (depth : ℤ) ≤ q
      rw [hTail b]
      exact hCutAvoid b)
  have hMask := actualSingleMove_stationaryMask_movieFirst movie axis e hMovie time height A (activeW k) W (activeE k) E
  dsimp only at hMask
  have hCombined : (fun p => tailPrismBox time height
      ((Sum.elim (fun p => phaseLateralBox (W p) axis f) (fun p => phaseLateralBox (E p) axis f)) p)) =
      Sum.elim native foreign := by
    funext p
    cases p <;> rfl
  rw [hCombined, cohortCommonExterior_disjSum] at hMask
  rw [hMask]
  exact hGeometry

end ContinuousRectangleTilings
