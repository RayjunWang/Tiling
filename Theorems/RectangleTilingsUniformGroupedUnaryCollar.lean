import Theorems.RectangleTilingsUniformGroupedUnaryStationaryProcessor
import Theorems.RectangleTilingsOriginalUnaryCollarReadback

/-! Build the positive unary collar from all its actual slots and keep the entire
original stationary reserve, including earlier parked connectors. -/

set_option autoImplicit false
set_option maxHeartbeats 13000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_uniform_groupedUnaryCollar_withStationary_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C ∧ C ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → capMinimum ≤ pad →
    ∃ moveGap depth mesh : Fin 3 → ℕ, ∃ fine : ℕ+,
    (M : ℕ) ∣ (fine : ℕ) ∧
    let growth := C + 2 * (fine : ℕ)
    let rim := 3 * (fine : ℕ) + (1 + growth)
    let clearance := max (unarySlotSourceClearance M C fine pad depth) (rim + growth)
    let separation := 1 + growth + growth
    let need (axis : Fin 3) := max C (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    let srcGap := max (guard + (growth : ℤ)) (separation : ℤ)
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (R : FixedRunParking M movie A I source J obstacle gap margin)
      (chron : LiteralMovieChronology start finish M) (hCount : chron.count = I.card)
      (D : FixedRunParking.UnaryParkingConnectors (P := P) R chron hCount finish minWidth)
      (residue : Site 3) (active : Finset κ) (physical held : Finset (Site 3))
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let grouped := active.biUnion (fun i => (obstacle i).finsetCells)
    clearance ≤ margin → srcGap ≤ (gap : ℤ) →
    (∀ j, A.lower j ≤ A.upper j) →
    I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, (source q).footprint.IsNestedIn A) →
    (∀ q ∈ I, ∀ j, (C : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (source q).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper n - (source q).footprint.lower n) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j ∧
      (source q).footprint.upper j - (source q).footprint.lower j ≤ (rawBound : ℤ)) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, A.lower j + (clearance : ℤ) ≤ (source q).footprint.lower j ∧
      (source q).footprint.upper j + (clearance : ℤ) ≤ A.upper j) →
    (∀ q ∈ I, let n := (source q).normal
      ((source q).footprint.lower n = A.lower n ∨ (clearance : ℤ) ≤ (source q).footprint.lower n - A.lower n) ∧
      ((source q).footprint.upper n = A.upper n ∨ (clearance : ℤ) ≤ A.upper n - (source q).footprint.upper n)) →
    (∀ q ∈ I, let n := (source q).normal
      A.lower n < (source q).footprint.lower n ∨ (source q).footprint.upper n < A.upper n) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C rawBound clearance) →
    (∀ u ∈ fixed, let n := (fixedClip u).normal
      ((fixedClip u).footprint.lower n = A.lower n ∨ (fixedClip u).footprint.upper n = A.upper n) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper n - (fixedClip u).footprint.lower n) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint srcGap) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) srcGap) →
    (∀ p : ↥I, need (source p.val).normal ≤ (chron.cell (FixedRunParking.unaryOrder I p.val)).width) →
    (∀ axis, (height + 2 * ((pad : ℤ) + (M : ℤ))) ≤ A.upper axis - A.lower axis) →
    (∀ j, max width (fine : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ guard ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ guard ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) guard) →
    physical ∪ held ⊆ grouped →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (grouped \ (physical ∪ held)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held)) = 0 →
    ∀ (Y : ↥I → StraightMovieBridge M movie),
      (Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) →
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    FiniteRegionTiling P (extrudedRegion movie start chron.height (A.finsetCells \ held) \
      (extrudedRegion movie start chron.height (physical ∪ fixedRaw) ∪
        ((Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (Y p).cells)))) := by
  obtain ⟨threshold, hThreshold, solve⟩ := hP.exists_uniform_groupedUnaryProcessor_withStationary_four movie
  refine ⟨threshold, hThreshold, ?_⟩
  intro M hM hDM
  obtain ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, solve⟩ := solve M hM hDM
  refine ⟨minPort, minPhysical, C, hPort, hPhysicalMin, hC, hCM, ?_⟩
  intro a ha haM
  obtain ⟨capMin, fineMin, hCap, hFine, solve⟩ := solve a ha haM
  refine ⟨capMin, fineMin, hCap, hFine, ?_⟩
  intro rawBound minWidth pad hMin hPad
  obtain ⟨moveGap, depth, mesh, fine, hFinePer, solve⟩ := solve rawBound minWidth pad hMin hPad
  refine ⟨moveGap, depth, mesh, fine, hFinePer, ?_⟩
  intro growth rim clearance separation need physicalBound nativeCount sourceCount
  obtain ⟨guard, width, height, hGuard, hWidth, hHeight, solve⟩ := solve physicalBound nativeCount sourceCount
  refine ⟨guard, width, height, hGuard, hWidth, hHeight, ?_⟩
  intro srcGap ι κ σ A I source J obstacle gap margin start finish R chron hCount D residue active physical held
    fixed fixedClip registered grouped hClear hGap hOrder hSourceCount hNativeCount hActive
    hSourceNest hSourceSize hContactSource hSourceWidth hSourceWalls hNormal hNonspan hSourcePair hSourceOld
    hFixed hContactFixed hRegistered hFixedPair hFixedNative hSlot hHeightRoom hWidthRoom
    hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero Y hRead fixedRaw
  have hTile := D.tile_original_collar_withStationary fixed fixedClip physical held (fun p =>
    solve R chron hCount D p residue active (physical ∪ held) fixed fixedClip registered
      hClear hGap hOrder hSourceCount hNativeCount hActive hSourceNest hSourceSize hContactSource hSourceWidth
      hSourceWalls hNormal hNonspan hSourcePair hSourceOld hFixed hContactFixed hRegistered hFixedPair hFixedNative
      (hSlot p) (hHeightRoom _) (fun j _ => hWidthRoom j)
      hNativeNest hNativeSize hNativeWalls hNativePair hPhysical hPatch hZero)
  exact D.tile_collar_with_extendedArrivals Y (physical ∪ fixedRaw) held hRead hTile

end ContinuousRectangleTilings

