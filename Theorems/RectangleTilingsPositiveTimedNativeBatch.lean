import Theorems.RectangleTilingsUniformGroupedUnaryCollar
import Theorems.RectangleTilingsOrdinaryEventParkingChronology
import Theorems.RectangleTilingsEventRecodingProjectedCharge

/-! Compile the actual positive collar for a fixed timed batch, including mixed original emission faces. -/

set_option autoImplicit false
set_option maxHeartbeats 14500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withClearance_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C₀ : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C₀ ∧ C₀ ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ pad →
    ∃ clearance separation slotNeed : ℕ, (M : ℕ) ≤ slotNeed ∧ pad + (M : ℕ) ≤ clearance ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height := by
  obtain ⟨D, hD, build⟩ := hP.exists_uniform_groupedUnaryCollar_withStationary_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM
  obtain ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, build⟩ := build M hM hDM
  refine ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, ?_⟩
  intro a ha haPhase
  obtain ⟨minimumPad, _, hPad, _, build⟩ := build a ha haPhase
  refine ⟨minimumPad, hPad, ?_⟩
  intro rawBound minWidth pad hMinWidth hMinPad
  obtain ⟨moveGap, depth, mesh, fine, _, build⟩ := build rawBound minWidth pad hMinWidth hMinPad
  let growth := C₀ + 2 * (fine : ℕ)
  let rim := 3 * (fine : ℕ) + (1 + growth)
  let clearance := max (unarySlotSourceClearance M C₀ fine pad depth) (rim + growth)
  let separation := 1 + growth + growth
  let need (axis : Fin 3) := max C₀ (max (mesh axis) (2 * (minWidth + (M : ℕ)) + moveGap axis))
  let slotNeed := max (M : ℕ) ((Finset.univ : Finset (Fin 3)).sup need)
  have hPadClear : pad + (M : ℕ) ≤ clearance :=
    (Nat.le_add_right _ _).trans ((unarySlotSourceClearance_bounds M C₀ fine pad depth).2.2.1.trans (le_max_left _ _))
  refine ⟨clearance, separation, slotNeed, le_max_left _ _, hPadClear, ?_⟩
  intro physicalBound nativeCount sourceCount
  obtain ⟨ng, wz, hz, hng, hwz, hhz, solve⟩ := build physicalBound nativeCount sourceCount
  let srcGap := max (ng + (growth : ℤ)) (separation : ℤ)
  let nativeGuard := ng.toNat
  let sourceGap := srcGap.toNat
  let room := max (max wz.toNat (fine : ℕ)) (hz.toNat + 2 * (pad + (M : ℕ)))
  have hSG : 0 < srcGap := (by dsimp only [separation]; positivity : (0 : ℤ) < (separation : ℤ)).trans_le (le_max_right _ _)
  have hNative : (nativeGuard : ℤ) = ng := Int.toNat_of_nonneg hng.le
  have hSource : (sourceGap : ℤ) = srcGap := Int.toNat_of_nonneg hSG.le
  refine ⟨nativeGuard, sourceGap, room, Int.ofNat_lt.mp (by rw [hNative]; exact hng),
    Int.ofNat_lt.mp (by rw [hSource]; exact hSG), ?_, ?_⟩
  · have h : 0 < wz.toNat := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg hwz.le]; exact hwz)
    exact h.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  intro ι κ σ A I source J obstacle gap margin start finish F C hCount E residue active physical scale held
    fixed fixedClip registered fixedRaw hMargin hGap hCountI hCountJ hActive hRod hContact hMinPort hPair hSourceRaw
    hFixed hContactFixed hRegistered hFixedPair hFixedActive hSlots hHeight hHeldHeight hRoom
    hNest hSize hWalls hNativePair hRead hDis hZero
  have hWide (j : Fin 3) : max wz (fine : ℤ) ≤ A.upper j - A.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_left _ _) : ((max wz.toNat (fine : ℕ) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    simpa only [Nat.cast_max, Int.toNat_of_nonneg hwz.le] using h
  have hHigh (j : Fin 3) : hz + 2 * ((pad : ℤ) + (M : ℤ)) ≤ A.upper j - A.lower j := by
    have h := (Int.ofNat_le.mpr (le_max_right _ _) : ((hz.toNat + 2 * (pad + (M : ℕ)) : ℕ) : ℤ) ≤ room).trans (hRoom j)
    push_cast at h
    simpa only [Int.toNat_of_nonneg hhz.le] using h
  have hPatch : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((active.biUnion fun q => (obstacle q).finsetCells) \ (physical ∪ held.footprintSupport)) := by
    rw [hRead, Finset.sdiff_self]
    exact FiniteRegionTiling.empty _
  have hSrc (p : ι) (hp : p ∈ I) (q : κ) (hq : q ∈ J) :
      (source p).footprint.SeparatedBy (obstacle q) srcGap := by
    rw [← hSource]
    exact hSourceRaw p hp q hq
  have hFixedNative (p : σ) (hp : p ∈ fixed) :
      (fixedClip p).footprint.finsetCells ⊆ A.finsetCells \ (physical ∪ held.footprintSupport) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨(hFixed p hp).nested.finsetCells_subset hu, ?_⟩
    rw [← hRead]
    rintro h
    obtain ⟨q, hq, hq'⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp ((hFixedActive p hp q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hu hq'
  have hZero' : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ (physical ∪ held.footprintSupport)) = 0 := by
    have hBalance := finiteRegionCharge_sdiff_neutral_reserves (A.finsetCells \ (physical ∪ held.footprintSupport))
      fixed (fun p => (fixedClip p).footprint.finsetCells) hFixedNative
      (fun p hp q hq hn => (hFixedPair hp hq hn).disjoint_finsetCells (Int.natCast_nonneg _))
      (fun p _ => (fixedClip p).footprint_neutral hP hM)
    change finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      ((A.finsetCells \ (physical ∪ held.footprintSupport)) \ fixedRaw) = _ at hBalance
    rw [sdiff_sdiff] at hBalance
    change finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ held.footprintSupport) ∪ fixedRaw)) = _ at hBalance
    rw [Finset.union_assoc, Finset.union_comm held.footprintSupport, ← Finset.union_assoc, hZero] at hBalance
    exact hBalance.symm
  have hFill := solve F C hCount E residue active physical held.footprintSupport fixed fixedClip registered
    hMargin ((le_of_eq hSource.symm).trans (Int.ofNat_le.mpr hGap))
    (fun j => by have h := hRoom j; have h0 := Int.natCast_nonneg room; omega)
    hCountI hCountJ hActive
    (fun p hp => (hRod p hp).nested) (fun p hp => (hRod p hp).minWidth) hContact
    (fun p hp j hj => ⟨hMinPort p hp j hj, (hRod p hp).maxWidth j hj⟩)
    (fun p hp => (hRod p hp).transverse) (fun p hp => (hRod p hp).normal) (fun p hp => (hRod p hp).nonspan)
    hPair hSrc hFixed hContactFixed hRegistered
    (by simpa only [hSource] using hFixedPair) (by simpa only [hSource] using hFixedActive)
    (fun p => ((Finset.le_sup (f := need) (Finset.mem_univ _)).trans (le_max_right _ _)).trans
      (hSlots _ (hCount.symm ▸ FixedRunParking.unaryOrder_lt p.property)))
    hHigh hWide hNest hSize (by simpa only [hNative] using hWalls) (by simpa only [hNative] using hNativePair)
    hRead.ge hPatch hZero' E.Y rfl
  have hTile : FiniteRegionTiling P
      (extrudedRegion movie start C.height (A.finsetCells \ held.footprintSupport) \
        (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells)) := hFill
  have hBase : physical ∪ held.footprintSupport ⊆ A.finsetCells := by
    rw [← hRead]
    exact Finset.biUnion_subset.mpr (fun q hq => (hNest q hq).finsetCells_subset)
  have hFixedBase : fixedRaw ⊆ A.finsetCells \ (physical ∪ held.footprintSupport) :=
    Finset.biUnion_subset.mpr hFixedNative
  have hSafe (L : HalfOpenLatticeBox 3) (hLn : L.IsNestedIn A)
      (hClear : ∀ i ∈ J, L.SeparatedBy (obstacle i) (sourceGap : ℤ)) :
      L.finsetCells ⊆ A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport) := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨hLn.finsetCells_subset hu, ?_⟩
    have he : (physical ∪ fixedRaw) ∪ held.footprintSupport =
        (active.biUnion fun q => (obstacle q).finsetCells) ∪ fixedRaw := by rw [hRead]; ac_rfl
    rw [he]
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨q, hq, hBox⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp ((hClear q (hActive hq)).disjoint_finsetCells (Int.natCast_nonneg _)) hu hBox
    · obtain ⟨q, hq, hBox⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hr, he⟩ := hRegistered q hq
      rw [← he] at hBox
      exact Finset.disjoint_left.mp ((hClear _ hr).disjoint_finsetCells (Int.natCast_nonneg _)) hu hBox
  refine E.constantArray_of_literal_collar held (physical ∪ fixedRaw)
    (Finset.union_subset (Finset.subset_union_left.trans hBase) (hFixedBase.trans Finset.sdiff_subset)) ?_ ?_ ?_ hTile
  · intro p hp
    refine ⟨(hHeldHeight p hp).trans hHeight, ?_⟩
    intro u hu
    have hu' : u ∈ held.footprintSupport := Finset.mem_biUnion.mpr ⟨p, hp, hu⟩
    refine Finset.mem_sdiff.mpr ⟨hBase (Finset.mem_union_right _ hu'), ?_⟩
    rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hDis h hu'
    · exact (Finset.mem_sdiff.mp (hFixedBase h)).2 (Finset.mem_union_right _ hu')
  · exact fun p hp => hSafe (source p).footprint (hRod p hp).nested (hSourceRaw p hp)
  · exact fun p hp => hSafe (F.parked p).footprint (F.nested p hp)
      (fun q hq => (F.clears_obstacles p hp q hq).lower_gap (Int.ofNat_le.mpr hGap))


theorem TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_withFixed_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C₀ : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C₀ ∧ C₀ ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ pad →
    ∃ clearance separation slotNeed : ℕ, (M : ℕ) ≤ slotNeed ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height := by
  obtain ⟨D, hD, start⟩ := hP.exists_uniform_positiveTimedNativeBatch_withClearance_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨port, physical, rod, hPort, hPhysical, hRod, hPeriod, start⟩ := start M hM hDM
  refine ⟨port, physical, rod, hPort, hPhysical, hRod, hPeriod, fun a ha hPhase => ?_⟩
  obtain ⟨minimumPad, hPad, start⟩ := start a ha hPhase
  refine ⟨minimumPad, hPad, fun raw terminal pad hTerminal hPad' => ?_⟩
  obtain ⟨clearance, separation, slotNeed, hSlot, _, solve⟩ := start raw terminal pad hTerminal hPad'
  exact ⟨clearance, separation, slotNeed, hSlot, solve⟩

theorem TwoAxisCondition.exists_uniform_positiveTimedNativeBatch_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimumPort minimumPhysical C₀ : ℕ, 0 < minimumPort ∧ 0 < minimumPhysical ∧ 0 < C₀ ∧ C₀ ≤ (M : ℕ) ∧
    ∀ a : ℕ, minimumPhysical ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ minimumPad : ℕ, 0 < minimumPad ∧
    ∀ (rawBound minWidth pad : ℕ), minimumPort ≤ minWidth → minimumPad ≤ pad →
    ∃ clearance separation slotNeed : ℕ, (M : ℕ) ≤ slotNeed ∧
    ∀ physicalBound nativeCount sourceCount : ℕ,
    ∃ nativeGuard sourceGap room : ℕ, 0 < nativeGuard ∧ 0 < sourceGap ∧ 0 < room ∧
    ∀ {ι κ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale),
    clearance ≤ margin → sourceGap ≤ gap → I.Nonempty → I.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height physical ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height := by
  obtain ⟨D, hD, build⟩ := hP.exists_uniform_positiveTimedNativeBatch_withFixed_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, build⟩ := build M hM hDM
  refine ⟨minimumPort, minimumPhysical, C₀, hPort, hPhysical, hC, hCM, fun a ha haPhase => ?_⟩
  obtain ⟨minimumPad, hPad, build⟩ := build a ha haPhase
  refine ⟨minimumPad, hPad, fun rawBound minWidth pad hWidth hPad' => ?_⟩
  obtain ⟨clearance, separation, slotNeed, hSlot, build⟩ := build rawBound minWidth pad hWidth hPad'
  refine ⟨clearance, separation, slotNeed, hSlot, fun physicalBound nativeCount sourceCount => ?_⟩
  obtain ⟨nativeGuard, sourceGap, room, hNative, hSource, hRoom, solve⟩ := build physicalBound nativeCount sourceCount
  refine ⟨nativeGuard, sourceGap, room, hNative, hSource, hRoom, ?_⟩
  intro ι κ A I source J obstacle gap margin start finish F C hCount E residue active physical scale held
    hMargin hGap hSome hCounts hNativeCount hActive hRod hContact hPortWide hPair hSourceRaw
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis hZero
  obtain ⟨p, _⟩ := hSome
  let fixed : Finset κ := ∅
  let emptyClip : κ → PeriodicMovieClip M movie := fun _ => source p
  have hTile := solve F C hCount E residue active physical held fixed emptyClip id
    hMargin hGap (by simpa only [fixed, Finset.card_empty, Nat.add_zero] using hCounts) hNativeCount hActive
    hRod hContact hPortWide hPair hSourceRaw
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim)
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis
    (by simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hZero)
  simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hTile

end ContinuousRectangleTilings
