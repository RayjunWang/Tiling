import Theorems.RectangleTilingsSingletonParkedBlockReadback
import Theorems.RectangleTilingsActualGroupedPhaseAssembly

/-! An actual parked-terminal phase plan has the original finite native,
foreign and terminal keys. Its blocks contain literal singleton frames,
not a caller-supplied enumerated solver catalogue. The uniform solver is
chosen here, and the temporary continuing-lane shell is restored exactly.
Only the native cap-and-middle complement is left as a positive filling
input after a plan with its checked padding shell has been constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

structure SingletonParkedPhasePlan {ν ε τ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ)
    (start : ℤ) (n : ℕ) (I : Finset ν) (W : ν → HalfOpenLatticeBox 3)
    (J : Finset ε) (E : ε → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) : Prop where
  start_inside : A.lower axis ≤ start
  finish_inside : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis
  ordered : ∀ j, A.lower j ≤ A.upper j
  native : ∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis start (start + ((n * (M : ℕ) : ℕ) : ℤ))) ∧
    (W p).lower axis ≡ start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ start [ZMOD (M : ℤ)]
  native_charge : finiteRegionCharge (deleteAxisPalette P movie) (I.biUnion fun p => (W p).finsetCells) = 0
  physical_wrapper : physical ⊆ phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
    I.biUnion (fun p => (W p).finsetCells)
  physical_inside : physical ⊆ A.finsetCells
  ambient_charge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0
  physical_foreign : Disjoint physical (J.biUnion fun p => (E p).finsetCells)
  foreign : ∀ p ∈ J, (E p).IsNestedIn A ∧
    max start ((E p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
    min (start + ((n * (M : ℕ) : ℕ) : ℤ)) ((E p).upper axis) ≡ start [ZMOD (M : ℤ)] ∧
    ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j
  foreign_pair : (J : Set ε).PairwiseDisjoint fun p => (E p).finsetCells
  middle_foreign : Disjoint (I.biUnion fun p => (W p).finsetCells) (J.biUnion fun p => (E p).finsetCells)
  terminal_fits :
    ((S.filter fun p => (clip p).axis = movie.succAbove axis ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]).biUnion
      fun p => (clip p).movieCells) ⊆
    extrudedRegion movie time height (A.finsetCells \
      ((phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
        I.biUnion (fun p => (W p).finsetCells)) ∪ J.biUnion (fun p => (E p).finsetCells)))
  raw_subset : raw ⊆ J.biUnion (fun p => (E p).finsetCells)
  shell : FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw))
  native_count : I.card ≤ nativeCount
  carrier_count : J.card + S.card ≤ carrierCount
  blocks :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := projectedLatticeBox (extrudedBox movie time height A) target
    let projected := fun B : HalfOpenLatticeBox 3 => projectedLatticeBox (extrudedBox movie time height B) target
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    ∀ k < n,
      let z := start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := I.filter fun p => (W p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W p).upper axis
      let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
      let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
      ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
        (ambient.reindex e) activeW activeE activeS
        (fun p => (projected (W p)).reindex e) (fun p => (projected (E p)).reindex e)
        (fun p => activeS.filter fun q => q = p) packet
        (fun p => parkedTerminalFrame oldClear (packet p)) upper

namespace SingletonParkedPhasePlan

variable {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {axis : Fin 3}
  {A : HalfOpenLatticeBox 3} {time start : ℤ} {height n : ℕ}
  {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (H : SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
    minimum nativeCount carrierCount oldBound oldClear C mesh)

include H

theorem blockData :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := projectedLatticeBox (extrudedBox movie time height A) target
    let projected := fun B : HalfOpenLatticeBox 3 => projectedLatticeBox (extrudedBox movie time height B) target
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    ∀ k < n,
      let z := start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := I.filter fun p => (W p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W p).upper axis
      let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
      let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
      Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) (ambient.reindex e)
        (reindexRegion e ((activeW.biUnion fun p => (projected (W p)).finsetCells) ∪
          activeE.biUnion (fun p => (projected (E p)).finsetCells)))
        (reindexRegion e (activeS.biUnion fun p => (clip p).crossSection))) := by
  intro target e ambient projected group k hk z activeW activeE activeS
  have hNative : activeW.card ≤ nativeCount := (Finset.card_filter_le _ _).trans H.native_count
  have hCarrier : activeE.card + activeS.card ≤ carrierCount :=
    (Nat.add_le_add (Finset.card_filter_le _ _) ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))).trans H.carrier_count
  have hG := H.blocks k hk
  have hBuild := blockData_of_keyedTerminals (minimum := minimum) (nativeCount := nativeCount)
    (carrierCount := carrierCount) (oldCount := 1) (oldBound := oldBound) (oldClear := oldClear)
    (C := C) (mesh := mesh) (frameBound := oldBound + 2 * oldClear)
    ambient activeW activeE activeS (fun p => projected (W p)) (fun p => projected (E p))
    id clip e (fun p => parkedTerminalFrame oldClear ((projectedLatticeBox (clip p).box (clip p).axis).reindex e)) upper
  dsimp only at hBuild
  simp only [Finset.image_id, id_eq] at hBuild
  exact hBuild hNative hCarrier hG

theorem tile (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hHeight : (M : ℕ) ∣ height)
    (hClips : (S : Set τ).PairwiseDisjoint fun p => (clip p).movieCells)
    (hCharge : finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0)
    (solve : ∀ B : HalfOpenLatticeBox 3, ∀ stationary ports : Finset (Site 3),
      BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh
        (oldBound + 2 * oldClear) B stationary ports →
      finiteRegionCharge (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)) = 0 →
      FiniteRegionTiling (phaseTargetBlockPalette P movie axis) (B.finsetCells \ (stationary ∪ ports)))
    (hWrap : FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
        I.biUnion (fun p => (W p).finsetCells)) \ physical) \ J.biUnion (fun p => (E p).finsetCells))) :
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
      (S.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)])).biUnion (fun p => (clip p).movieCells)) := by
  exact hP.tile_actualGroupedPhase_restore_four M hM movie axis A time height hHeight start n
    H.start_inside H.finish_inside H.ordered I W J E physical raw S clip
    H.native H.native_charge H.physical_wrapper H.physical_inside H.ambient_charge H.physical_foreign
    H.foreign H.foreign_pair H.middle_foreign hClips hCharge H.terminal_fits
    hWrap H.raw_subset H.shell H.blockData (fun stationary ports => solve _ stationary ports)

end SingletonParkedPhasePlan

theorem TwoAxisCondition.exists_uniformSingletonParkedPhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (axis : Fin 3) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount : ℕ, ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∃ budget : GroupedPhaseBudget M a K oldFat oldClear fat clear oldBound (oldBound + 2 * oldClear),
    ∀ {ν ε τ : Type} (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ) (start : ℤ) (n : ℕ)
      (I : Finset ν) (W : ν → HalfOpenLatticeBox 3) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
      (physical raw : Finset (Site 3)) (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    (M : ℕ) ∣ height →
    SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
      minimum nativeCount carrierCount oldBound oldClear budget.C budget.mesh →
    (S : Set τ).PairwiseDisjoint (fun p => (clip p).movieCells) →
    finiteRegionCharge P (S.biUnion fun p => (clip p).movieCells) = 0 →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (((phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
        I.biUnion (fun p => (W p).finsetCells)) \ physical) \ J.biUnion (fun p => (E p).finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \
      (S.filter (fun p => (clip p).axis = movie.succAbove axis ∧
        (clip p).normalStart ≡ start [ZMOD (M : ℤ)])).biUnion (fun p => (clip p).movieCells)) := by
  let Q := phaseTargetBlockPalette P movie axis
  have hQ : TwoAxisCondition Q := (hP.deleteAxisPalette (movie.succAbove axis)).reindexPalette (phaseMovieFirstEquiv movie axis)
  obtain ⟨D, hD, select⟩ := hQ.exists_uniform_groupedTargetBlockSolver_three
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  have hQM (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hB
    exact hM T hT ((movie.succAbove axis).succAbove (phaseMovieFirstEquiv movie axis j))
  obtain ⟨minimum, hMinimum, select⟩ := select M hQM hDM
  refine ⟨minimum, hMinimum, ?_⟩
  intro a ha haM oldBound
  obtain ⟨K, oldFat, oldClear, hOldFat, hOldClear, select⟩ := select a ha haM 1 oldBound
  refine ⟨K, oldFat, oldClear, hOldFat, hOldClear, ?_⟩
  intro nativeCount carrierCount
  obtain ⟨fat, clear, hFat, hClear, budget, solve⟩ := select nativeCount carrierCount (oldBound + 2 * oldClear)
  refine ⟨fat, clear, hFat, hClear, budget, ?_⟩
  intro ν ε τ A time height start n I W J E physical raw S clip upper hHeight H hClips hCharge hWrap
  exact H.tile hP hM hHeight hClips hCharge solve hWrap

end ContinuousRectangleTilings
