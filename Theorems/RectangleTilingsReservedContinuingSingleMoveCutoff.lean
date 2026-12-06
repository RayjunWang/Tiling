import Theorems.RectangleTilingsConstructedPositiveSingleMove
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Choose the actual padded continuing rods before constructing the
native wrapper. The same rods are used in the final unary move. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_constructedPositiveSingleMove_withReservedContinuingCutoff_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum C : ℕ, 0 < minimum ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ bound rawBound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, ∃ gridMesh : ℕ,
    (∀ i, 0 < mesh i) ∧ 0 < gridMesh ∧ (M : ℕ) ∣ gridMesh ∧
    (∀ i, mesh i ≤ gridMesh ∧ twoWindowGridPhaseWidth M bound (depth i) ≤ gridMesh) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ} (A : HalfOpenLatticeBox 3)
      (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ) (height : ℕ)
      (source : PeriodicMovieClip M movie) (shift : Site 3) (before after : ℕ) (residue : Site 3),
    let axis := r.1
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip := fun b : Bool => if b then R else L
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let plane := phaseLateralBox A axis f
    C ≤ height → mesh axis ≤ height → (M : ℕ) ∣ height →
    (∀ j, A.lower j ≤ A.upper j) → source.phaseGroup = r →
    (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 → (M : ℕ) ∣ before + after →
    before + after + gap axis ≤ height →
    (minimum ≤ before ∧ before ≤ bound) → (minimum ≤ after ∧ after ≤ bound) →
    (∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ j ≠ source.normal, A.lower j + (depth axis : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth axis : ℤ) ≤ A.upper j) →
    (∀ b, (sourceFoot b).IsNestedIn A) →
    (∀ b, (clip b).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ j ≠ axis, (gridMesh : ℤ) ≤ A.upper j - A.lower j) →
    ∃ planePhase : Site 2, ∃ basePhase : Site 3,
    (∀ j : Fin 2, basePhase (axis.succAbove (f j)) = planePhase j) ∧
    (∀ j ≠ axis, 0 ≤ basePhase j ∧ basePhase j < (gridMesh : ℤ) ∧ basePhase j ≡ residue j [ZMOD (M : ℤ)]) ∧
    (∀ b : Bool, ∀ j ≠ axis, ∀ cut,
      cut ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh →
      cut ≤ (sourceFoot b).lower j - (depth axis : ℤ) ∨ (sourceFoot b).upper j + (depth axis : ℤ) ≤ cut) ∧
    let growth := C + 2 * gridMesh
    ∀ {ρ : Type} (J : Finset ρ) (rawRod : ρ → HalfOpenLatticeBox 3) (own helper : ρ → Fin 3),
    let raw := J.biUnion fun p => (rawRod p).finsetCells
    (∀ p ∈ J, (rawRod p).IsNestedIn A) →
    (∀ p ∈ J, ∀ j, (C : ℤ) ≤ (rawRod p).upper j - (rawRod p).lower j) →
    (∀ p ∈ J, (M : ℤ) ∣ (rawRod p).upper (own p) - (rawRod p).lower (own p)) →
    (∀ p ∈ J, ∀ j ≠ own p, (rawRod p).upper j - (rawRod p).lower j ≤ (rawBound : ℤ)) →
    (∀ p ∈ J, helper p ≠ own p ∧ helper p ≠ axis ∧
      A.lower (helper p) < (rawRod p).lower (helper p) ∧ (rawRod p).upper (helper p) < A.upper (helper p)) →
    (∀ p ∈ J, ∀ j ≠ axis, A.lower j < (rawRod p).lower j ∨ (rawRod p).upper j < A.upper j) →
    (∀ p ∈ J, ∀ j ≠ axis,
      ((rawRod p).lower j = A.lower j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ (rawRod p).lower j - A.lower j) ∧
      ((rawRod p).upper j = A.upper j ∨ ((C + 3 * gridMesh : ℕ) : ℤ) ≤ A.upper j - (rawRod p).upper j)) →
    (∀ p ∈ J, (rawRod p).lower axis < window.finish ∧ window.start < (rawRod p).upper axis) →
    (∀ p ∈ J, (rawRod p).lower axis ≤ window.start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ (rawRod p).lower axis - window.start) →
    (∀ p ∈ J, window.finish ≤ (rawRod p).upper axis ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ window.finish - (rawRod p).upper axis) →
    ((J : Set ρ).Pairwise fun p q => (rawRod p).SeparatedBy (rawRod q) ((1 + growth + growth : ℕ) : ℤ)) →
    (∀ p ∈ J, (rawRod p).SeparatedBy source.footprint ((1 + growth : ℕ) : ℤ) ∧
      (rawRod p).SeparatedBy (source.footprint.translate shift) ((1 + growth : ℕ) : ℤ)) →
    ∃ E : ρ → HalfOpenLatticeBox 3,
      (∀ p ∈ J, (rawRod p).IsNestedIn (E p) ∧ (E p).IsNestedIn A ∧
        max window.start ((E p).lower axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        min window.finish ((E p).upper axis) ≡ window.start [ZMOD (M : ℤ)] ∧
        ((E p).lower axis < window.start → (E p).lower axis = (rawRod p).lower axis) ∧
        (window.finish < (E p).upper axis → (E p).upper axis = (rawRod p).upper axis) ∧
        (M : ℤ) ∣ (E p).upper (helper p) - (E p).lower (helper p)) ∧
      (∀ p ∈ J, ∀ j,
        (rawRod p).lower j - (E p).lower j < (growth : ℤ) ∧ (E p).upper j - (rawRod p).upper j < (growth : ℤ)) ∧
      (∀ p ∈ J, ∀ j ≠ axis,
        (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) ∧
      (∀ p ∈ J, ∀ j ≠ own p, (E p).upper j - (E p).lower j ≤ ((rawBound + growth + growth : ℕ) : ℤ)) ∧
      ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) ∧
      (∀ p ∈ J, (E p).SeparatedBy source.footprint 1 ∧ (E p).SeparatedBy (source.footprint.translate shift) 1) ∧
      raw ⊆ (J.biUnion fun p => (E p).finsetCells) ∧
      FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw)) ∧
      (∀ {ι : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3) (physical : Finset (Site 3)),
      let middle := I.biUnion fun p => (W p).finsetCells
      let wrapper := phaseCapCells A axis window.start window.finish ∪ middle
      let ambient := tailPrismBox time height plane
      let native := fun p => tailPrismBox time height (phaseLateralBox (W p) axis f)
      let z := fun k : ℕ => window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := fun k => I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
      let padded := J.biUnion fun p => (E p).finsetCells
      (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis window.start window.finish) ∧
        (W p).lower axis ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ window.start [ZMOD (M : ℤ)]) →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
      physical ⊆ wrapper → physical ⊆ A.finsetCells →
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
      (∀ p ∈ I, ∀ j ≠ axis,
        (W p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh ∧
        (W p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase j) gridMesh) →
      (∀ b p, p ∈ I → (sourceFoot b).SeparatedBy (W p) 1) →
      (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
        (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
      (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
      (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
      Disjoint physical padded →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
      FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells))) := by
  classical
  obtain ⟨D, hD, select⟩ := hP.exists_actualSingleMovePhase_four movie
  obtain ⟨C, hC, rounded⟩ := hP.exists_uniform_sourcePhasedFixedMeshContinuingFamily_four
  refine ⟨max D C, hD.trans_le (le_max_left _ _), ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM ((le_max_left _ _).trans hDM)
  refine ⟨minimum, C, hMinimum, hC, (le_max_right _ _).trans hDM, ?_⟩
  intro bound rawBound
  obtain ⟨gap, depth, mesh, hMesh, solve⟩ := select bound
  obtain ⟨gridMesh, hGridMesh, hGridPeriod, hGridBound⟩ := exists_commonPeriodicSingleMoveGrid M bound M.pos mesh depth
  refine ⟨gap, depth, mesh, gridMesh, hMesh, hGridMesh, hGridPeriod, hGridBound, ?_⟩
  intro r pad A window time height source shift before after residue axis sourceFoot L R clip e f plane
    hCHeight hHeight hPeriod hOrder hPhase hShift hKeep hEndsPeriod hTime hBefore hAfter hWidth hMargin hMoved
    hSourceNest hWall hSpan
  have hAxis : source.normal = axis := congrArg Prod.fst hPhase
  have hBounds (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      (sourceFoot b).upper j - (sourceFoot b).lower j ≤ (bound : ℤ) := by
    have hw := (hWidth j (by simpa only [hAxis] using hj)).2
    cases b
    · exact hw
    · change shift j + source.footprint.upper j - (shift j + source.footprint.lower j) ≤ (bound : ℤ)
      omega
  have hMargins (b : Bool) (j : Fin 3) (hj : j ≠ axis) :
      A.lower j + (depth axis : ℤ) ≤ (sourceFoot b).lower j ∧
        (sourceFoot b).upper j + (depth axis : ℤ) ≤ A.upper j := by
    have hj' : j ≠ source.normal := by simpa only [hAxis] using hj
    cases b
    · exact hMargin j hj'
    · exact hMoved j hj'
  obtain ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, hRead, round⟩ := rounded M hM gridMesh hGridMesh hGridPeriod
    A source.footprint (source.footprint.translate shift) movie axis residue time height window.start window.finish
    (r.2.val : ℤ) rawBound bound (depth axis) (hGridBound axis).2 hSpan hBounds hMargins
  refine ⟨planePhase, basePhase, hBase, hBasePhase, hAvoid, ?_⟩
  intro growth ρ J rawRod own helper raw hRawNest hRawWidth hOwn hRawBound hHelper hRawNS hRawWall
    hMeet hLower hUpper hApart hTargets
  obtain ⟨E, hE, hEGrid, _, hGrow, hShort, hPairs, hProtect, _, hRawSub, hShell⟩ := round
    J rawRod own helper (∅ : Finset Unit) (fun _ => A) hCHeight hPeriod window.startInside window.finishInside window.ordered
    window.startPhase window.finishPhase hRawNest hRawWidth hOwn hRawBound hHelper hRawNS hRawWall hMeet hLower hUpper
    hApart hTargets (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
  refine ⟨E, (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1,
    ((hE p hp).2.2.1).trans window.startPhase.symm, ((hE p hp).2.2.2.1).trans window.startPhase.symm,
    (hE p hp).2.2.2.2.1, (hE p hp).2.2.2.2.2.1, (hE p hp).2.2.2.2.2.2⟩),
    hGrow, hEGrid, hShort, hPairs, hProtect, hRawSub, hShell, ?_⟩
  intro ι I W physical middle wrapper ambient native z activeW padded
    hW hWQ hPhy hPhyA hCharge hWGrid hSourceW hNativePath hNativeNE hClear hPhySep hWrap
  have hEData (p : ρ) (hp : p ∈ J) : (E p).IsNestedIn A ∧
      max window.start ((E p).lower axis) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper axis) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j :=
    ⟨(hE p hp).2.1, ((hE p hp).2.2.1).trans window.startPhase.symm,
      ((hE p hp).2.2.2.1).trans window.startPhase.symm,
      helper p, (hHelper p hp).2.1, (hE p hp).2.2.2.2.2.2⟩
  have hSourceE (b : Bool) (p : ρ) (hp : p ∈ J) : (sourceFoot b).SeparatedBy (E p) 1 := by
    cases b
    · obtain ⟨j, hj⟩ := (hProtect p hp).1
      exact ⟨j, hj.symm⟩
    · obtain ⟨j, hj⟩ := (hProtect p hp).2
      exact ⟨j, hj.symm⟩
  have hWProjected := originalGrid_projectedEndpoints A axis f gridMesh basePhase planePhase hBase I W hWGrid
  have hEProjected := originalGrid_projectedEndpoints A axis f gridMesh basePhase planePhase hBase J E
    (fun p hp j hj => ⟨(hEGrid p hp j hj).1, (hEGrid p hp j hj).2.1⟩)
  have hAvoidProjected := originalGrid_projectedWindowAvoidance A source.footprint (source.footprint.translate shift)
    axis f gridMesh (depth axis) basePhase planePhase hBase hAvoid
  have hForeign := constructedContinuingPlane_geometry C height hC hCHeight time A axis f J rawRod E hRawWidth
    (fun p hp => (hE p hp).1) (fun p hp => (hE p hp).2.1) (fun p hp j hj => (hEGrid p hp j hj).2.2)
  have hClipNest (b : Bool) : (clip b).footprint.IsNestedIn A := by
    cases b
    · exact hSourceNest false
    · exact hSourceNest true
  exact solve A window time height source shift before after gridMesh planePhase I W J E physical raw
    hPeriod hOrder hPhase hShift hKeep hEndsPeriod hClipNest hWall hW hWQ hPhy hPhyA hCharge hPhySep hEData
    hWrap hRawSub hShell (hGridBound axis).1 hHeight hTime hBefore hAfter hWidth hMargin hMoved
    (fun j => hSpan (axis.succAbove (f j)) (Fin.succAbove_ne _ _)) hWProjected hEProjected hAvoidProjected
    hSourceW hSourceE hNativePath hNativeNE hForeign hPairs hClear

end ContinuousRectangleTilings
