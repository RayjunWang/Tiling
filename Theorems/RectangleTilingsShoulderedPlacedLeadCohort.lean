import Theorems.RectangleTilingsPlacedLeadUpperCohort
import Theorems.RectangleTilingsShoulderedActualCohortCap

/-! The placed leads and chosen array give the wall-protected positive upper cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray RectilinearNetworkSkeleton

theorem exists_shoulderedPlacedLeadUpperCohort_four {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ W : ℕ, (period : ℕ) ≤ W → (period : ℕ) ∣ W →
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E]
        (T enlargement : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (B : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E (mesh : ℤ)) (root cap : V)
        (R : κ → HalfOpenLatticeBox 3) (fine coarse : κ → Site 3) (side : κ → Bool) (plane : κ → ℤ)
        (into : κ → V) (input path : κ → Finset (Site 3))
        (front clearance coreWidth : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let landing (i : κ) := nativeLandingRoom (R i) T wing (fine i) (side i) (plane i)
      let _outer (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) false
      let lead (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) true
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      let out := L.roomCore cap
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      ∀ (branch : ∀ i, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input i) (path i) (landing i)),
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i, (R i).IsNestedIn B) →
      (∀ i j, j ≠ (2 : Fin 3) → (R i).lower j ≤ (placedGridRoom mesh (coarse i)).lower j ∧
        (placedGridRoom mesh (coarse i)).upper j ≤ (R i).upper j) →
      (∀ i, (reserve : ℤ) < (R i).upper 2 - (R i).lower 2) →
      reserve < mesh →
      (∀ i, L.room (into i) = placedGridRoom mesh (coarse i) ∧
        L.roomCore (into i) = placedGridCore mesh (coarse i)) →
      (∀ i j, j ≠ (2 : Fin 3) → fine i j = wideNativeFineLabel enlargement (coarse i j)) →
      (∀ i, (R i).lower 2 ≤ plane i ∧ plane i ≤ (R i).upper 2) →
      (∀ i j, j ≠ (2 : Fin 3) → (R i).lower j ≤ (landing i).lower j ∧ (landing i).upper j ≤ (R i).upper j) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (if side i then plane i - (R i).lower 2 else (R i).upper 2 - plane i)) →
      (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤ mesh →
      (∀ i, (max mesh (depth + 2 * reserve) : ℤ) ≤ (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).2 -
        (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).1) →
      regularFat + 2 * reserve ≤ mesh →
      (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, annularArmIndex 2 (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, Disjoint (input i) (path i)) → (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      (∀ i v, EarlyWallReserve.EligibleBox B ((branch i).chart.cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox B ((branch i).inputChart.box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox B (R i) reserve) →
      Finset.univ.biUnion input ∪ core ⊆ B.finsetCells →
      (∀ j, (capRoomTemplateWidth (period : ℕ) keep count (2 * arrayCount * (W - (period : ℕ))) : ℤ)
        ≤ out.upper j - out.lower j) →
      ∃ Y : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) out a paddingGap front arrayCount,
      let atom (p : Fin Y.count) := arrayFootprint movie (Y.array p) a
      let collars (p : Fin Y.count) := paletteHalo (atom p) W
      let holes := Finset.univ.biUnion fun p => (collars p).finsetCells
      ∃ H : AuxiliaryBasePrimitiveCover M width bound ((Finset.univ.biUnion input ∪ core) \ holes),
        (∀ p, (collars p).IsNestedIn out) ∧
        (Pairwise fun p q => Disjoint (collars p).finsetCells (collars q).finsetCells) ∧
        (∀ p, (H.box p).NormalWallMargins B (H.normal p) reserve ∧
          (H.box p).NormalContactWidth B (H.normal p) reserve) := by
  obtain ⟨D, hD, solve⟩ := exists_shoulderedActualCohortAuxiliaryCap_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hPeriod hMP hDM reserve hr => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hDM reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hrFat, hrClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hrFat, hrClear, fun gap depth hG hRG hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hG hRG hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ T enlargement wing mesh B L root cap R fine coarse side plane into input path front clearance
    coreWidth X landing outer lead region core out paddingGap span floor keep count branch hReserveRoom hArena hRN hRoomTang hRWidth hMeshR hRoom hLabel hPlane hTang hLandDepth hWide hLength
    hRF hConnected hArms hDisj hPair hN hCount hNativeDisj hNativePair hInput hRegion hPos cover hCoreDisj hCCut hFCut hRCut hSub hSize
  have hDepthMesh := le_max_left (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))
  have hDepthLead := le_max_right (mesh : ℤ) ((depth : ℤ) + 2 * (reserve : ℤ))
  have hShell (i : κ) : StraightCorridorShell (outer i) (lead i) 2 (mesh : ℤ) :=
    nativeWideLead_shell (R i) mesh (coarse i) (side i) (hDepthMesh.trans (hLength i))
  have hProfile (i : κ) :
      CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) 2 (side i) := by
    rw [(hRoom i).1, (hRoom i).2]
    exact nativeWideLead_roomProfile (R i) mesh (coarse i) (side i)
  have hLateral (i : κ) (j : Fin 3) (hj : j ≠ 2) :
      (landing i).lower j = (placedGridCore mesh (coarse i)).lower j ∧
        (landing i).upper j = (placedGridCore mesh (coarse i)).upper j :=
    nativeLandingRoom_wideGrid_tangent (R i) T enlargement (fine i) (coarse i) (side i) (plane i) j hj (hLabel i j hj)
  have hLeadIn (i : κ) : ∀ j, B.lower j + (reserve : ℤ) < (lead i).lower j ∧
      (lead i).lower j ≤ (lead i).upper j ∧ (lead i).upper j < B.upper j - (reserve : ℤ) := by
    refine nativeWideLeadCore_inset B (R i) mesh (coarse i) (side i) reserve (Int.ofNat_lt.mpr hMeshR) (hRN i)
      ?_ (hRoomTang i) (hRWidth i) ?_
    · intro j
      have hSub : (L.room (into i)).finsetCells ⊆ L.arena := by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨(Sum.inl (into i) : V ⊕ E), Finset.mem_univ _, hx⟩
      have hp (k : Fin 3) : (L.room (into i)).lower k < (L.room (into i)).upper k := by
        rw [(hRoom i).1]
        have he := Int.ofNat_lt.mpr (Nat.zero_le reserve |>.trans_lt hMeshR)
        change coarse i k * gridPitch mesh < coarse i k * gridPitch mesh + 3 * (mesh : ℤ)
        omega
      have h := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hp (hSub.trans hArena) j
      rw [(hRoom i).1] at h
      change B.lower j + (reserve : ℤ) + 1 ≤ (placedGridRoom mesh (coarse i)).lower j ∧
        (placedGridRoom mesh (coarse i)).upper j ≤ B.upper j - (reserve : ℤ) - 1 at h
      omega
    · have he := hDepthMesh.trans (hLength i)
      have hm := Int.natCast_nonneg mesh
      omega
  exact solve W hW hWP B L root cap outer lead (fun _ => 2) side into input path R landing branch front clearance coreWidth X
    hReserveRoom hArena hLeadIn (by exact_mod_cast hRF) hConnected hShell hProfile hArms hDisj hPair hN hCount
    hNativeDisj hNativePair hInput hRegion hPos
    (fun i => nativeLandingRoom_nested (R i) T wing (fine i) (side i) (plane i) (hPlane i).1 (hPlane i).2 (hTang i))
    (fun i => by cases hi : side i <;> simp [landing, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hi])
    (fun i => by
      have h := hLandDepth i
      cases hi : side i <;> simpa [landing, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, hi] using h)
    (fun i j hj => by
      rw [(hLateral i j hj).1, (hLateral i j hj).2]
      simp only [placedGridCore]
      omega)
    (fun i => by
      have h := hDepthLead.trans (hLength i)
      simpa [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Nat.cast_add, Nat.cast_mul] using h)
    (fun i j hj => by
      rw [(hLateral i j hj).1, (hLateral i j hj).2]
      simp [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj])
    (fun i => by cases hi : side i <;> simp [lead, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hi])
    cover hCoreDisj hCCut hFCut (fun i => ⟨hRCut i, (branch i).last_eq ▸ hCCut i (branch i).last⟩) hSub hSize

end ContinuousRectangleTilings
