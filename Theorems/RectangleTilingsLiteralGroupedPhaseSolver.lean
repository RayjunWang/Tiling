import Theorems.RectangleTilingsGroupedTargetBlockSolver
import Theorems.RectangleTilingsActualLiteralWrappedPhase
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Solve every literal target-normal M-block from grouped fixed source
geometry, then retain the exact raw/padded wrapper restoration. Coordinate
reordering is global; terminal supports are never relocated per block. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def phaseMovieFirstIndex (movie : Fin 4) (axis : Fin 3) : Fin 3 :=
  (Fin.exists_succAbove_eq (Fin.succAbove_ne movie axis).symm).choose

theorem phaseMovieFirstIndex_spec (movie : Fin 4) (axis : Fin 3) :
    (movie.succAbove axis).succAbove (phaseMovieFirstIndex movie axis) = movie :=
  (Fin.exists_succAbove_eq (Fin.succAbove_ne movie axis).symm).choose_spec

def phaseMovieFirstEquiv (movie : Fin 4) (axis : Fin 3) : Fin 3 ≃ Fin 3 :=
  Equiv.swap 0 (phaseMovieFirstIndex movie axis)

theorem phaseMovieFirstEquiv_spec (movie : Fin 4) (axis : Fin 3) :
    (movie.succAbove axis).succAbove (phaseMovieFirstEquiv movie axis 0) = movie := by
  simpa only [phaseMovieFirstEquiv, Equiv.swap_apply_left] using phaseMovieFirstIndex_spec movie axis

theorem TwoAxisCondition.exists_uniform_literalGroupedPhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (axis : Fin 3) :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount frameBound : ℕ,
    ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∃ budget : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound frameBound,
    ∀ {ι κ ρ : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
      (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
      (start : ℤ) (n : ℕ) (hStart : A.lower axis ≤ start)
      (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
      (hOrdered : ∀ j, A.lower j ≤ A.upper j)
      (middle physical : Finset (Site 3)) (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
      (S : Finset κ) (clip : κ → PeriodicMovieClip M movie),
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let foreign := J.biUnion (fun p => (E p).finsetCells)
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let oldAt (k : ℕ) := I.filter fun p => lower p ≤ z k ∧ z k + (M : ℤ) ≤ upper p
    let terminalAt (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let blocked (k : ℕ) := (oldAt k).biUnion (fun p => (projected p).finsetCells)
    let ports (k : ℕ) := (terminalAt k).biUnion (fun p => (clip p).crossSection)
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    (∀ p ∈ J, (E p).IsNestedIn A) →
    (∀ p ∈ J, ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle foreign →
    (I.biUnion fun p => (C p).finsetCells) = wrapper ∪ foreign →
    (∀ p ∈ I, lower p ≡ start [ZMOD (M : ℤ)] ∧ upper p ≡ start [ZMOD (M : ℤ)]) →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ foreign)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ foreign) →
    (∀ k < n, Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount oldCount oldBound oldClear
      budget.C budget.mesh frameBound ((projectedLatticeBox ambient target).reindex e)
        (reindexRegion e (blocked k)) (reindexRegion e (ports k)))) →
    FiniteRegionTiling P (ambient.finsetCells \
      ((terminal ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by
  intro target e
  let Q := ContinuousRectangleTilings.reindexPalette e (ContinuousRectangleTilings.deleteAxisPalette P target)
  have hQ : TwoAxisCondition Q := (hP.deleteAxisPalette target).reindexPalette e
  obtain ⟨D, hD, init⟩ := hQ.exists_uniform_groupedTargetBlockSolver_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  have hQM (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact hM U hU (target.succAbove (e j))
  obtain ⟨minimum, hMin, init⟩ := init M hQM hDM
  refine ⟨minimum, hMin, fun a ha haM oldCount oldBound => ?_⟩
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, init⟩ := init a ha haM oldCount oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, fun nativeCount carrierCount frameBound => ?_⟩
  obtain ⟨fat, clear, hFat, hClear, budget, solve⟩ := init nativeCount carrierCount frameBound
  refine ⟨fat, clear, hFat, hClear, budget, ?_⟩
  intro ι κ ρ I C A time height hHeight start n hStart hFinish hOrdered middle physical J E S clip
    finish ambient lifted lower upper projected wrapper foreign group terminal z oldAt terminalAt blocked ports
    hMid hMidQ hPhys hRaw hPF hNest hPeriod hApart hMF hCatalogue hAligned hClips hCharge hFit hWrap hData
  apply hP.tile_literalWrappedPhase_four M hM I C A movie axis time height hHeight start n hStart hFinish hOrdered
    middle physical J E S clip hMid hMidQ hPhys hRaw hPF hNest hPeriod hApart hMF hCatalogue hAligned
    hClips hCharge hFit hWrap
  intro k hk hZero
  let region := ((projectedLatticeBox ambient target).finsetCells \ blocked k) \ ports k
  have hShape : reindexRegion e region = ((projectedLatticeBox ambient target).reindex e).finsetCells \
      (reindexRegion e (blocked k) ∪ reindexRegion e (ports k)) := by
    dsimp only [region]
    rw [reindexRegion_sdiff, reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  obtain ⟨G⟩ := hData k hk
  have hz : finiteRegionCharge Q (reindexRegion e region) = 0 :=
    (finiteRegionCharge_reindex_zero_iff e (ContinuousRectangleTilings.deleteAxisPalette P target) region).mpr hZero
  rw [hShape] at hz
  have hT := solve ((projectedLatticeBox ambient target).reindex e)
    (reindexRegion e (blocked k)) (reindexRegion e (ports k)) G hz
  rw [← hShape] at hT
  have hBack := hT.reindex e.symm
  simpa only [Q, reindexPalette_symm_reindex, reindexRegion_symm_reindex] using hBack

end ContinuousRectangleTilings

