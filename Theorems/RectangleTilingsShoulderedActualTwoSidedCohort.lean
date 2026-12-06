import Theorems.RectangleTilingsUniformScaleTwoSidedCohortPayload
import Theorems.RectangleTilingsShoulderedPlacedLeadCohort

/-! Select the real regular event arrays and positive H cover with the early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray PrivateCohortComb RectilinearNetworkSkeleton

private theorem cohortNative_biUnion {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
    (z : Cut S level len start top) (U : Slot S level len start top → Finset (Site 3)) :
    (Finset.univ.biUnion fun t : CohortNative z => U t.val) = (groups S level len start top z).biUnion U := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨t, _, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨t.val, t.property, hx⟩
  · intro h
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hx⟩

private theorem castShoulderedPayload {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {U V core : Finset (Site 3)} {room B : HalfOpenLatticeBox 3}
    {a gap front arrayCount shoulder width bound reserve : ℕ}
    (h : U = V) :
    let Payload (R : Finset (Site 3)) :=
      ∃ Y : PhysicalCohortArrayPattern P M movie R room a gap front arrayCount,
      let collars (p : Fin Y.count) := paletteHalo (arrayFootprint movie (Y.array p) a) shoulder
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((R ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn room) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve)
    Payload U → Payload V := by
  cases h
  exact id

theorem exists_shoulderedActualTwoSidedCohortPayload_uniformScale_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M c d : ℕ+) (movie : Fin 4) (width coreWidth : ℕ) (hWide : 0 < width)
    (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ maxPorts : ℕ, ∃ arrayCount : ℕ,
      ∀ N nativeCount : ℕ, ∃ regularFat regularClear : ℕ, 0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ shoulder : ℕ, (period : ℕ) ≤ shoulder → (period : ℕ) ∣ shoulder →
      ∀ {ι : Type} (S : Finset ι), S.card ≤ maxPorts →
      ∀ (B : HalfOpenLatticeBox 3) (A : ι → OpenCornerArenas) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
        (C : ↥(startingCollarSlots S level len start top) → StartingColumnCollar)
        (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
        (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
          ↥(cohortCombMembers S level len start top z))
        (R : Slot S level len start top → HalfOpenLatticeBox 3)
        (fine q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
        (side : Slot S level len start top → Bool)
        (plane : Slot S level len start top → ℤ) (path : Slot S level len start top → Finset (Site 3))
        (T enlargement clearance : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (hMesh : 0 < mesh) (z : Cut S level len start top),
      let L := twoSidedCohortLayout S level len start top W order side mesh hMesh z
      let F (p : ι) := (A p).footprint.finsetCells
      let carrier (p : ι) := (A p).carrier.finsetCells
      let raw := slotRawInput S level len start top F carrier
      let input := slotTrimmedInput S level len start top F carrier C
      let lead (t : CohortNative z) := nativeWideLeadTube (R t.val) mesh (q t.val) (side t.val) true
      let late := L.innerNetwork ∪ Finset.univ.biUnion (fun t : CohortNative z => (lead t).finsetCells)
      let core := Finset.univ.biUnion (fun t : CohortNative z => path t.val) ∪ late
      let cap := L.roomCore (localCohortOutputRoom order z)
      let U := (groups S level len start top z).biUnion input
      (∀ p ∈ S, (A p).Partitions) →
      (S : Set ι).PairwiseDisjoint carrier →
      (∀ t, (C t).original.gTerminal = raw t.val) →
      (∀ t k, (M : ℕ) ∣ (C t).collarWidth k) →
      (∀ t, (C t).footprintWidth 1 + (C t).collarWidth 0 ≤ (C t).carrierWidth 1) →
      (∀ t, (C t).footprintWidth 2 + (C t).collarWidth 1 ≤ (C t).carrierWidth 2) →
      finiteRegionCharge (deleteAxisPalette P movie) ((groups S level len start top z).biUnion raw) = 0 →
      (∀ t j, (W t).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order t j).val.elim q array)) →
      coreWidth ≤ mesh → (M : ℕ) ∣ mesh →
      (∀ t : CohortNative z, CohortCoreCover M coreWidth (path t.val)) →
      ∀ (branch : ∀ t : CohortNative z, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input t.val) (path t.val)
        (nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val))),
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ t : CohortNative z, (R t.val).IsNestedIn B) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        (R t.val).lower j ≤ (placedGridRoom mesh (q t.val)).lower j ∧
        (placedGridRoom mesh (q t.val)).upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, (reserve : ℤ) < (R t.val).upper 2 - (R t.val).lower 2) →
      reserve < mesh →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) → fine t.val j = wideNativeFineLabel enlargement (q t.val j)) →
      (∀ t : CohortNative z, (R t.val).lower 2 ≤ plane t.val ∧ plane t.val ≤ (R t.val).upper 2) →
      (∀ (t : CohortNative z) j, j ≠ (2 : Fin 3) →
        let landing := nativeLandingRoom (R t.val) T wing (fine t.val) (side t.val) (plane t.val)
        (R t.val).lower j ≤ landing.lower j ∧ landing.upper j ≤ (R t.val).upper j) →
      (∀ t : CohortNative z, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if side t.val then plane t.val - (R t.val).lower 2
        else (R t.val).upper 2 - plane t.val)) →
      (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ t : CohortNative z, (max mesh (depth + 2 * reserve) : ℤ) ≤
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).2 -
        (nativeWideLeadEnds (R t.val) mesh (q t.val) (side t.val)).1) →
      regularFat + 2 * reserve ≤ mesh →
      (∀ t : CohortNative z, Disjoint L.innerNetwork (lead t).finsetCells) →
      (Pairwise fun t u : CohortNative z => Disjoint (lead t).finsetCells (lead u).finsetCells) →
      7 * Fintype.card (Room (CohortSize S level len start top z)) +
        Fintype.card (Link (CohortSize S level len start top z)) + Fintype.card (CohortNative z) ≤ N →
      Fintype.card (CohortNative z) ≤ nativeCount →
      (∀ t : CohortNative z, Disjoint (input t.val) (path t.val)) →
      (Pairwise fun t u : CohortNative z => Disjoint (input t.val ∪ path t.val) (input u.val ∪ path u.val)) →
      (∀ t : CohortNative z, input t.val ∪ path t.val ⊆ (R t.val).finsetCells) →
      (∀ t : CohortNative z, Disjoint late (R t.val).finsetCells) →
      (∀ (t : CohortNative z) j, (R t.val).lower j < (R t.val).upper j) →
      Disjoint ((groups S level len start top z).biUnion raw) core →
      (∀ j, (footprintPackingWidth (M : ℕ) a clearance arrayCount : ℤ) ≤ cap.upper j - cap.lower j) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).chart.cell v) reserve) →
      (∀ t v, EarlyWallReserve.EligibleBox B ((branch t).inputChart.box v) reserve) →
      (∀ t : CohortNative z, EarlyWallReserve.EligibleBox B (R t.val) reserve) →
      U ∪ core ⊆ B.finsetCells →
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (shoulder - (period : ℕ))) : ℤ)
        ≤ cap.upper j - cap.lower j) →
      ∃ (_core : CohortCoreCover M coreWidth core)
        (Y : PhysicalCohortArrayPattern P M movie U cap a paddingGap (z.val - start).toNat arrayCount),
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) shoulder
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((U ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn cap) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by
  classical
  obtain ⟨D, hD, upper⟩ := exists_shoulderedPlacedLeadUpperCohort_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hp hMP hDM reserve hr => ?_⟩
  obtain ⟨minimum, hMin, upper⟩ := upper period hp hMP hDM reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, upper⟩ := upper a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun maxPorts => ?_⟩
  obtain ⟨arrayCount, pack⟩ := TwoAxisCondition.exists_uniform_refinedCohortArrayPattern_four hP M movie hM maxPorts
  refine ⟨arrayCount, fun N nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hrF, hrC, upper⟩ := upper N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hrF, hrC, fun gap depth hG hRG hDepth => ?_⟩
  obtain ⟨bound, upper⟩ := upper gap depth hG hRG hDepth
  refine ⟨bound, ?_⟩
  intro shoulder hShoulder hShoulderPeriod ι S hMax B A level len start top C W order R fine q array side plane path T enlargement clearance wing mesh
    hMesh z L F carrier raw input lead late core cap U
    hParts hCarrier hReadC hPerC hCY hCZ hRaw hRead hWidth hPer hPath hBranch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR hFine hPlane hTang hDep
    hWindow hLength hRegFat hApart hPair hN hNat hIDis hIPair hIIn hLate hPos hRawCore hSize hCCut hFCut hRCut hSub paddingGap span floor keep count hShoulderSize
  let capRoom := localCohortOutputRoom order z
  have hCap : cap.finsetCells ⊆ core := by
    intro x hx
    apply Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_biUnion.mpr ⟨Sum.inl capRoom, Finset.mem_univ _, Finset.mem_union_left _ hx⟩
  have hOut (t : CohortNative z) : Disjoint (path t.val) late :=
    ((hLate t).mono_right ((Finset.subset_union_right : path t.val ⊆ input t.val ∪ path t.val).trans (hIIn t))).symm
  let cover : CohortCoreCover M coreWidth core :=
    twoSidedCohortCoreCover W order side mesh hMesh M coreWidth hWidth hPer R q path z hPath
      (fun t => (le_max_left (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))).trans (hLength t)) hApart hPair
      (fun _ _ h => (hIPair h).mono Finset.subset_union_right Finset.subset_union_right) hOut
  have hMod : Nat.ModEq (M : ℕ) a 1 := hPhase.of_dvd hMP
  obtain ⟨X⟩ := pack S hMax A level len start top z hParts hCarrier C core coreWidth a clearance cap
    hReadC hPerC hCY hCZ hRaw cover hRawCore hCap hMod hSize
  have hI : (Finset.univ.biUnion fun t : CohortNative z => input t.val) = U := cohortNative_biUnion z input
  let X' : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion fun t : CohortNative z => input t.val)
      cap a clearance (z.val - start).toNat arrayCount := hI.symm ▸ X
  have hIZ (t : CohortNative z) : Disjoint (input t.val) core := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hy
      by_cases h : t = u
      · subst u
        exact Finset.disjoint_left.mp (hIDis t) hx hu
      · exact Finset.disjoint_left.mp (hIPair h) (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hu)
    · exact Finset.disjoint_left.mp (hLate t) hy ((hIIn t) (Finset.mem_union_left _ hx))
  have hZ : Disjoint (Finset.univ.biUnion fun t : CohortNative z => input t.val) core := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hIZ t) ht hy
  have hCoh :
      ∀ t : CohortNative z, L.room (localCohortNativeRoom order z t) = placedGridRoom mesh (q t.val) ∧
        L.roomCore (localCohortNativeRoom order z t) = placedGridCore mesh (q t.val) ∧
        annularArmIndex 2 (side t.val) ∈ L.arms (localCohortNativeRoom order z t) :=
    twoSidedCohortLayout_nativeRoom W order side q array hRead mesh hMesh z
  obtain ⟨Y, H, hHoles, hPairHoles, hWall⟩ := upper shoulder hShoulder hShoulderPeriod T enlargement B L (spine 0) capRoom (fun t : CohortNative z => R t.val)
    (fun t => fine t.val) (fun t => q t.val) (fun t => side t.val) (fun t => plane t.val)
    (localCohortNativeRoom order z) (fun t => input t.val) (fun t => path t.val)
    (z.val - start).toNat clearance coreWidth X' hBranch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR (fun t => ⟨(hCoh t).1, (hCoh t).2.1⟩)
    hFine hPlane hTang hDep hWindow hLength hRegFat
    (twoSidedCohortLayout_connected S level len start top W order side mesh hMesh z)
    (fun t => (hCoh t).2.2) hApart hPair hN hNat hIDis hIPair hIIn hLate hPos cover hZ hCCut hFCut hRCut (by rwa [hI]) hShoulderSize
  exact ⟨cover, castShoulderedPayload hI ⟨Y, H, hHoles, hPairHoles, hWall⟩⟩

end ContinuousRectangleTilings.LiteralCohortTags
