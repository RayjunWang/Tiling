import Theorems.RectangleTilingsActualSingleMoveSlotGeometry
import Theorems.RectangleTilingsUniformSingleMovePhase

/-! Select the uniform numerical solver and construct every actual block
certificate internally. True one-unit physical separation supplies all
source and continuing disjointness. The literal Qmovie cap and middle
filling remains the separately constructed geometric interface. -/

set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

theorem TwoAxisCondition.exists_actualSingleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : Fin 3 → ℕ, (∀ i, 0 < mesh i) ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after gridMesh : ℕ) (gridPhase : Site 2)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let f := phaseLateralEquiv movie r.1 e (phaseMovieFirstEquiv_spec movie r.1)
    let plane := phaseLateralBox A r.1 f
    let cuts := fun j => wallTrimmedGridCuts (plane.lower j) (plane.upper j) (gridPhase j) gridMesh
    let ambient := tailPrismBox time height plane
    let native := fun p => tailPrismBox time height (phaseLateralBox (W p) r.1 f)
    let foreign := fun p => tailPrismBox time height (phaseLateralBox (E p) r.1 f)
    let sourceFoot := fun b : Bool => if b then source.footprint.translate shift else source.footprint
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (mesh r.1 ≤ gridMesh) → (mesh r.1 ≤ height) →
    (before + after + gap r.1 ≤ height) →
    (minimum ≤ before ∧ before ≤ bound) → (minimum ≤ after ∧ after ≤ bound) →
    (∀ j ≠ source.normal, (minimum : ℤ) ≤ source.footprint.upper j - source.footprint.lower j ∧
      source.footprint.upper j - source.footprint.lower j ≤ (bound : ℤ)) →
    (∀ j ≠ source.normal, A.lower j + (depth r.1 : ℤ) ≤ source.footprint.lower j ∧
      source.footprint.upper j + (depth r.1 : ℤ) ≤ A.upper j) →
    (∀ j ≠ source.normal, A.lower j + (depth r.1 : ℤ) ≤ (source.footprint.translate shift).lower j ∧
      (source.footprint.translate shift).upper j + (depth r.1 : ℤ) ≤ A.upper j) →
    (∀ j, (gridMesh : ℤ) ≤ plane.upper j - plane.lower j) →
    (∀ p ∈ I, ∀ j, (phaseLateralBox (W p) r.1 f).lower j ∈ cuts j ∧ (phaseLateralBox (W p) r.1 f).upper j ∈ cuts j) →
    (∀ p ∈ J, ∀ j, (phaseLateralBox (E p) r.1 f).lower j ∈ cuts j ∧ (phaseLateralBox (E p) r.1 f).upper j ∈ cuts j) →
    (∀ b j q, q ∈ cuts j → q ≤ (phaseLateralBox (sourceFoot b) r.1 f).lower j - (depth r.1 : ℤ) ∨
      (phaseLateralBox (sourceFoot b) r.1 f).upper j + (depth r.1 : ℤ) ≤ q) →
    (∀ b p, p ∈ I → (sourceFoot b).SeparatedBy (W p) 1) →
    (∀ b p, p ∈ J → (sourceFoot b).SeparatedBy (E p) 1) →
    (∀ k < window.n, RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (((activeW k).biUnion fun p => (native p).finsetCells) : Set (Site 3)))) →
    (∀ k < window.n, (ambient.finsetCells \ (activeW k).biUnion (fun p => (native p).finsetCells)).Nonempty) →
    (∀ p ∈ J, (foreign p).IsNestedIn ambient ∧ (∀ j, (foreign p).lower j < (foreign p).upper j) ∧
      ProjectedRodExterior.NonspanningTwo ambient (foreign p)) →
    ((J : Set ρ).Pairwise fun p q => (E p).SeparatedBy (E q) 1) →
    (∀ p ∈ J, ∀ q ∈ I, (E p).SeparatedBy (W q) 1) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by
  obtain ⟨D, hD, select⟩ := hP.exists_uniformSingleMovePhase_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimum, hMinimum, select⟩ := select M hM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro bound
  obtain ⟨gap, depth, mesh, hMesh, solve⟩ := select bound
  refine ⟨gap, depth, mesh, hMesh, ?_⟩
  intro r pad A window time height source shift before after gridMesh gridPhase ι ρ I W J E physical raw
    e L R clip middle padded wrapper z activeW
    f plane cuts ambient native foreign sourceFoot
    hPeriod hOrder hSource hShift hKeep hEndsPeriod hNest hWall hW hWQ hPhy hPhyA hCharge hPhySep hE hWrap hRaw hShell
    hMeshGrid hHeight hTime hBefore hAfter hWidth hMargin hMoved hSpan hWGrid hEGrid hCutAvoid hSourceW hSourceE
    hNativePath hNativeNE hForeign hPair hClear
  have read (b : Bool) : (clip b).footprint = sourceFoot b := by cases b <;> rfl
  have hSourceNest (b : Bool) : (sourceFoot b).IsNestedIn A := by rw [← read b]; exact hNest b
  have hSW (b : Bool) (p : ι) (hp : p ∈ I) : Disjoint (sourceFoot b).finsetCells (W p).finsetCells :=
    (hSourceW b p hp).disjoint_finsetCells (by omega)
  have hSE (b : Bool) (p : ρ) (hp : p ∈ J) : Disjoint (sourceFoot b).finsetCells (E p).finsetCells :=
    (hSourceE b p hp).disjoint_finsetCells (by omega)
  have hAvoid (b : Bool) : Disjoint (clip b).footprint.finsetCells middle ∧ Disjoint (clip b).footprint.finsetCells padded := by
    rw [read b]
    constructor
    · apply Finset.disjoint_left.mpr
      intro u hs hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hSW b p hp) hs hu
    · apply Finset.disjoint_left.mpr
      intro u hs hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (hSE b p hp) hs hu
  have hPairs : (J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells :=
    fun p hp q hq hne => (hPair hp hq hne).disjoint_finsetCells (by omega)
  have hMid : Disjoint middle padded := by
    apply Finset.disjoint_left.mpr
    intro u hw he
    obtain ⟨w, hw, huW⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨p, hp, huE⟩ := Finset.mem_biUnion.mp he
    exact Finset.disjoint_left.mp ((hClear p hp w hw).disjoint_finsetCells (by omega)) huE huW
  have hData := SelectedLiteralPhaseWindow.singleMove_actualBlockGeometry A window source shift hSource
    time height before after minimum bound (gap r.1) (depth r.1) (mesh r.1) gridMesh
    hMinimum (hMesh r.1) hMeshGrid hHeight hTime hBefore hAfter hWidth hMargin hMoved hKeep gridPhase I W J E
    hSpan hWGrid hEGrid hCutAvoid hSourceNest hSW hSE hNativePath hNativeNE hForeign hPair hClear
  exact solve A window time height source shift before after I W J E physical raw
    hPeriod hOrder hSource hShift hKeep hEndsPeriod (by omega) hNest hWall hAvoid hW hWQ hPhy hPhyA hCharge
    hPhySep hE hPairs hMid hWrap hRaw hShell hData

end ContinuousRectangleTilings
