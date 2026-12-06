import Theorems.RectangleTilingsActualCohortAuxiliaryCap
import Theorems.RectangleTilingsNativePathEnclosure
import Theorems.RectangleTilingsWideNativeLeadTube

/-! Compile the upper auxiliary cap on actually placed native leads and regular comb rooms. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 17500
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray RectilinearNetworkSkeleton

/-- The whole late upper cover is chosen from the exact prepared
landing rooms and physical lead/comb layout. The actual lead geometry
determines every target interface with the unchanged original cuts. -/
theorem exists_actualPlacedLeadUpperCohort_four {P : Finset (Box 4)} (movie : Fin 4)
    (M c d : ℕ+) (width : ℕ) (hc : width ≤ c) (hd : width ≤ d) (hcd : Nat.Coprime c d)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ)),
      (M : ℕ) ∣ (period : ℕ) → D ≤ (period : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount nativeCount : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E]
        (T enlargement : ℕ),
      let wing := wideNativeGridWing T enlargement
      let mesh := wideNativeGridScale T enlargement
      ∀ (L : ProtectedNetworkLayout V E (mesh : ℤ)) (root cap : V)
        (R : κ → HalfOpenLatticeBox 3) (fine coarse : κ → Site 3) (side : κ → Bool) (plane : κ → ℤ)
        (into : κ → V) (input path : κ → Finset (Site 3))
        (front clearance coreWidth : ℕ)
        (A : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let landing (i : κ) := nativeLandingRoom (R i) T wing (fine i) (side i) (plane i)
      let _outer (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) false
      let lead (i : κ) := nativeWideLeadTube (R i) mesh (coarse i) (side i) true
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      (∀ i, NativeAuxiliaryBranch nativeFat (input i) (path i) (landing i)) →
      (∀ i, L.room (into i) = placedGridRoom mesh (coarse i) ∧
        L.roomCore (into i) = placedGridCore mesh (coarse i)) →
      (∀ i j, j ≠ (2 : Fin 3) → fine i j = wideNativeFineLabel enlargement (coarse i j)) →
      (∀ i, (R i).lower 2 ≤ plane i ∧ plane i ≤ (R i).upper 2) →
      (∀ i j, j ≠ (2 : Fin 3) → (R i).lower j ≤ (landing i).lower j ∧ (landing i).upper j ≤ (R i).upper j) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) ≤ (if side i then plane i - (R i).lower 2 else (R i).upper 2 - plane i)) →
      (projectedOutletWindowWidth period a K gap : ℤ) ≤ mesh →
      (∀ i, (max mesh depth : ℤ) ≤ (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).2 -
        (nativeWideLeadEnds (R i) mesh (coarse i) (side i)).1) →
      regularFat ≤ mesh → regularClear ≤ clearance →
      (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, annularArmIndex 2 (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, Disjoint (input i) (path i)) → (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound ((Finset.univ.biUnion input ∪ core) \ A.region)) := by
  obtain ⟨D, hD, solve⟩ := exists_actualCohortAuxiliaryCap_four movie M c d width hc hd hcd hM
  refine ⟨D, hD, fun period hPeriod hMP hDM => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hDM
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hrFat, hrClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hrFat, hrClear, fun gap depth hG hRG hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hG hRG hDepth
  refine ⟨bound, ?_⟩
  intro κ V E _ _ _ T enlargement wing mesh L root cap R fine coarse side plane into input path front clearance
    coreWidth A landing outer lead region core branch hRoom hLabel hPlane hTang hLandDepth hWide hLength
    hRF hRC hConnected hArms hDisj hPair hN hCount hNativeDisj hNativePair hInput hRegion hPos cover hCoreDisj
  have hDepthMesh := le_max_left (mesh : ℤ) (depth : ℤ)
  have hDepthLead := le_max_right (mesh : ℤ) (depth : ℤ)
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
  exact solve L root cap outer lead (fun _ => 2) side into input path R landing branch front clearance coreWidth A
    (Int.ofNat_le.mpr hRF) hRC hConnected hShell hProfile hArms hDisj hPair hN hCount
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
      simpa [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab] using h)
    (fun i j hj => by
      rw [(hLateral i j hj).1, (hLateral i j hj).2]
      simp [lead, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj])
    (fun i => by cases hi : side i <;> simp [lead, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hi])
    cover hCoreDisj

end ContinuousRectangleTilings
