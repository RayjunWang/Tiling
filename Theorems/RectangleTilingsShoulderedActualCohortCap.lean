import Theorems.RectangleTilingsActualCohortAuxiliaryCap
import Theorems.RectangleTilingsShoulderedRegularLeadCohort

/-! The chosen physical array and literal cohort produce the wall-protected H cap. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_shoulderedActualCohortAuxiliaryCap_four {P : Finset (Box 4)} (movie : Fin 4)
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
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
        (B : HalfOpenLatticeBox 3) (L : ProtectedNetworkLayout V E g) (root cap : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V)
        (input path : κ → Finset (Site 3)) (R landing : κ → HalfOpenLatticeBox 3)
        (_C : ∀ i, NativeAuxiliaryBranch (nativeFat + 2 * reserve) (input i) (path i) (landing i))
        (front clearance coreWidth : ℕ)
        (X : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      let out := L.roomCore cap
      let paddingGap := max clearance (regularClear + 2 * reserve + 2 * (period : ℕ) + 1)
      let span := 2 * (a * (period : ℕ) + gap) + 2 * gap + K * (a * (period : ℕ) + period + gap)
      let floor := nativeFat + regularFat + depth + span + 10 * reserve + 3
      let keep := max floor (footprintPackingWidth (M : ℕ) a paddingGap arrayCount)
      let count := 2 * (N + 11 * nativeCount) + 2
      (∀ j, B.lower j + 2 * (reserve : ℤ) < B.upper j) →
      L.arena ⊆ (⟨fun j => B.lower j + (reserve : ℤ) + 1,
        fun j => B.upper j - (reserve : ℤ) - 1⟩ : HalfOpenLatticeBox 3).finsetCells →
      (∀ i j, B.lower j + (reserve : ℤ) < (lead i).lower j ∧ (lead i).lower j ≤ (lead i).upper j ∧
        (lead i).upper j < B.upper j - (reserve : ℤ)) →
      (regularFat : ℤ) + 2 * (reserve : ℤ) ≤ g →
      (∀ v, Relation.ReflTransGen L.roomAdjacent root v) →
      (∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g) →
      (∀ i, CorridorRoomProfile (outer i) (lead i) (L.room (into i)) (L.roomCore (into i)) (axis i) (side i)) →
      (∀ i, annularArmIndex (axis i) (side i) ∈ L.arms (into i)) →
      (∀ i, Disjoint L.innerNetwork (lead i).finsetCells) →
      (Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells) →
      7 * Fintype.card V + Fintype.card E + Fintype.card κ ≤ N → Fintype.card κ ≤ nativeCount →
      (∀ i, Disjoint (input i) (path i)) → (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) → (∀ i, Disjoint region (R i).finsetCells) →
      (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, (landing i).IsNestedIn (R i)) →
      (∀ i, if side i then (landing i).lower (axis i) = (R i).lower (axis i)
        else (landing i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (landing i).upper (axis i) - (landing i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (projectedOutletWindowWidth period a K gap : ℤ) + 2 * (reserve : ℤ) ≤
        (landing i).upper j - (landing i).lower j) →
      (∀ i, (depth : ℤ) + 2 * (reserve : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j = (landing i).lower j ∧ (lead i).upper j = (landing i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      (∀ i v, EarlyWallReserve.EligibleBox B ((_C i).chart.cell v) reserve) →
      (∀ i v, EarlyWallReserve.EligibleBox B ((_C i).inputChart.box v) reserve) →
      (∀ i, EarlyWallReserve.EligibleBox B (R i) reserve ∧ EarlyWallReserve.EligibleBox B (landing i) reserve) →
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
  classical
  obtain ⟨D, hD, solve⟩ := exists_wallProtectedAuxiliaryCover_of_shoulderedRegularLeadCohort_four movie M c d width hWide hc hd hcd hM
  refine ⟨D, hD, fun period hPeriod hMP hD' reserve hr => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hD' reserve hr
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount nativeCount
  refine ⟨regularFat, regularClear, hRFat, hRClear, fun gap depth hGap hGap' hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hGap hGap' hDepth
  refine ⟨bound, ?_⟩
  intro W hW hWP κ V E _ _ _ g B L root cap outer lead axis side into input path R landing C front clearance coreWidth X
    region core out paddingGap span floor keep count hRoom hArena hLeadIn hFatL hConn hShell hProfiles hArms hLead hLeadPair
    hN hN' hLocal hPair hInside hDisj hPos hNest hFace hLD hLW hDepth' hTang hMouth hCore hCoreDis hCCut hFCut hRSCut hSub hSize
  have hR (i : κ) : Disjoint (input i ∪ path i) region := (hDisj i).symm.mono_left (hInside i)
  have hCap : out.finsetCells ⊆ region := (L.roomCore_subset_innerNetwork cap).trans Finset.subset_union_left
  have hRegionUnion : region ∪ Finset.univ.biUnion (fun i => input i ∪ path i) = Finset.univ.biUnion input ∪ core := by
    simpa only [Finset.sdiff_empty] using
      (regularLeadCohort_active_eq input path region ∅ (Finset.empty_subset _) hR)
  obtain ⟨Y, H, hNestH, hPairH, hWall⟩ := solve W hW hWP B L root outer lead axis side into cap
    input path (fun i => (C i).chart) (fun i => (C i).first) (fun i => (C i).last)
    (fun i => (C i).inputChart) R landing front clearance X
    hRoom hArena hLeadIn hFatL hConn hShell hProfiles hArms hLead hLeadPair hN hN'
    (fun i => (C i).count_le) hLocal hPair hInside hDisj hPos
    (fun i => ⟨(C i).last_eq.symm ▸ hNest i, (C i).last_eq.symm ▸ fun j => ⟨le_rfl, (hNest i j).2.1, le_rfl⟩⟩)
    hFace hLD (fun i j hj => by
      simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hLW i j hj)
    hDepth' (fun i j hj => ⟨(hTang i j hj).1.le, (hTang i j hj).2.ge⟩)
    (fun i j hj => ⟨(hTang i j hj).1 ▸ (hNest i j).1, (hTang i j hj).2 ▸ (hNest i j).2.2⟩)
    hMouth hCCut hFCut hRSCut hSize (hRegionUnion ▸ hSub)
    (fun Y => Y.regularLeadActive_charge_zero input path region hCore c d hcd hCap hCoreDis hR)
  let holes := Finset.univ.biUnion (fun p : Fin Y.count => (paletteHalo (arrayFootprint movie (Y.array p) a) W).finsetCells)
  have hHoles : holes ⊆ region := Finset.biUnion_subset.mpr (fun p _ => (hNestH p).finsetCells_subset.trans hCap)
  have hActive := regularLeadCohort_active_eq input path region holes hHoles hR
  exact ⟨Y, H.castRegion hActive, hNestH, hPairH, hWall⟩

end ContinuousRectangleTilings