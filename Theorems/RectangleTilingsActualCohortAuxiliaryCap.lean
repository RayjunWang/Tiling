import Theorems.RectangleTilingsNativeAuxiliaryBranches
import Theorems.RectangleTilingsRegularLeadCohortCap
import Theorems.RectangleTilingsTrimmedCohortArrays
import Theorems.RectangleTilingsProjectedOverlapOutlet

/-! Build the actual upper cohort cover around its literal output inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Construct the upper auxiliary cover from a physical native and
regular lead layout. The actual array's selected charge and the periodic
lower core imply the auxiliary zero-charge equation. No positive upper
cover, endpoint atlas, or free auxiliary charge equation is supplied. -/
theorem exists_actualCohortAuxiliaryCap_four {P : Finset (Box 4)} (movie : Fin 4)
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
      ∀ {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
        (L : ProtectedNetworkLayout V E g) (root cap : V)
        (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3)
        (side : κ → Bool) (into : κ → V)
        (input path : κ → Finset (Site 3)) (R landing : κ → HalfOpenLatticeBox 3)
        (_C : ∀ i, NativeAuxiliaryBranch nativeFat (input i) (path i) (landing i))
        (front clearance coreWidth : ℕ)
        (A : PhysicalCohortArrayPattern P M movie (Finset.univ.biUnion input) (L.roomCore cap)
          a clearance front arrayCount),
      let region := L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells
      let core := Finset.univ.biUnion path ∪ region
      (regularFat : ℤ) ≤ g → regularClear ≤ clearance →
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
      (∀ i, ((a * period + gap : ℕ) : ℤ) ≤ (landing i).upper (axis i) - (landing i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (projectedOutletWindowWidth period a K gap : ℤ) ≤
        (landing i).upper j - (landing i).lower j) →
      (∀ i, (depth : ℤ) ≤ (lead i).upper (axis i) - (lead i).lower (axis i)) →
      (∀ i j, j ≠ axis i → (lead i).lower j = (landing i).lower j ∧ (lead i).upper j = (landing i).upper j) →
      (∀ i, if side i then (lead i).upper (axis i) = (R i).lower (axis i)
        else (lead i).lower (axis i) = (R i).upper (axis i)) →
      CohortCoreCover M coreWidth core → Disjoint (Finset.univ.biUnion input) core →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound ((Finset.univ.biUnion input ∪ core) \ A.region)) := by
  classical
  obtain ⟨D, hD, solve⟩ := exists_uniformAuxiliaryCover_of_regularLeadCohort M c d width hc hd hcd
  refine ⟨D, hD, fun period hPeriod hMP hD' => ?_⟩
  obtain ⟨minimum, hMin, solve⟩ := solve period hPeriod hMP hD'
  refine ⟨minimum, hMin, fun a ha hPhase => ?_⟩
  obtain ⟨K, nativeFat, nativeClear, hFat, hClear, solve⟩ := solve a ha hPhase
  refine ⟨K, nativeFat, nativeClear, hFat, hClear, fun N arrayCount nativeCount => ?_⟩
  obtain ⟨regularFat, regularClear, hRFat, hRClear, solve⟩ := solve N arrayCount (a * M) nativeCount 1
  refine ⟨regularFat, regularClear, hRFat, hRClear, fun gap depth hGap hGap' hDepth => ?_⟩
  obtain ⟨bound, solve⟩ := solve gap depth hGap hGap' hDepth
  refine ⟨bound, ?_⟩
  intro κ V E _ _ _ g L root cap outer lead axis side into input path R landing C front clearance coreWidth A
    region core hFatL hClearL hConn hShell hProfiles hArms hLead hLeadPair hN hN' hLocal hPair hInside hDisj hPos
    hNest hFace hLD hLW hDepth' hTang hMouth hCore hCoreDis
  let old (_ : Unit) (j : Fin A.count) := arrayFootprint movie (A.array j) a
  have hR (i : κ) : Disjoint (input i ∪ path i) region := (hDisj i).symm.mono_left (hInside i)
  have hCap : (L.roomCore cap).finsetCells ⊆ region :=
    (L.roomCore_subset_innerNetwork cap).trans Finset.subset_union_left
  have hZero := A.regularLeadActive_charge_zero input path region hCore c d hcd hCap hCoreDis hR
  have hOldSet : Finset.univ.biUnion (fun t : Unit => Finset.univ.biUnion fun p => (old t p).finsetCells) = A.region := by
    simp only [Finset.univ_unique, Finset.singleton_biUnion]
    rfl
  have hWidthOld (t : Unit) (p : Fin A.count) (j : Fin 3) :
      (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (a * M : ℕ) := by
    change (minimum : ℤ) ≤ (arrayFootprint movie (A.array p) a).upper j - (arrayFootprint movie (A.array p) a).lower j ∧
      (arrayFootprint movie (A.array p) a).upper j - (arrayFootprint movie (A.array p) a).lower j ≤ (a * M : ℕ)
    rw [arrayFootprint_width]
    let n := ((A.array p).tile.val (movie.succAbove j) : ℕ)
    have hp : 1 ≤ n := (A.array p).tile.val (movie.succAbove j) |>.pos
    have hm : n ≤ (M : ℕ) := Nat.le_of_dvd M.pos (hM _ (A.array p).tile.property _)
    exact ⟨Int.ofNat_le.mpr (ha.trans (Nat.le_mul_of_pos_right _ hp)), Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hm)⟩
  obtain ⟨cover⟩ := solve L root outer lead axis side into (fun _ : Unit => cap)
    input path (fun i => (C i).chart) (fun i => (C i).first) (fun i => (C i).last)
    (fun i => (C i).inputChart) R landing (fun _ => A.count) old
    hFatL hConn hShell hProfiles hArms hLead hLeadPair (fun _ _ _ => Subsingleton.elim _ _) hN hN'
    (by simp) (fun i => (C i).count_le) hLocal hPair hInside hDisj hPos
    (fun i => ⟨(C i).last_eq.symm ▸ hNest i, (C i).last_eq.symm ▸ fun j => ⟨le_rfl, (hNest i j).2.1, le_rfl⟩⟩)
    hFace hLD (fun i j hj => by
      simpa only [projectedOutletWindowWidth, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hLW i j hj)
    hDepth' (fun i j hj => ⟨(hTang i j hj).1.le, (hTang i j hj).2.ge⟩)
    (fun i j hj => ⟨(hTang i j hj).1 ▸ (hNest i j).1, (hTang i j hj).2 ▸ (hNest i j).2.2⟩)
    hMouth (fun _ => A.count_le) hWidthOld
    (fun _ p j => by
      have h := A.clearance p j
      have hh := Int.ofNat_le.mpr hClearL
      change (regularClear : ℤ) ≤ (arrayFootprint movie (A.array p) a).lower j - (L.roomCore cap).lower j ∧
        (regularClear : ℤ) ≤ (L.roomCore cap).upper j - (arrayFootprint movie (A.array p) a).upper j
      exact ⟨by omega, by omega⟩)
    (fun _ _ _ he => (A.separated _ _ he).lower_gap (Int.ofNat_le.mpr hClearL))
    (by rwa [hOldSet])
  have hActive := regularLeadCohort_active_eq input path region A.region (A.region_subset_room.trans hCap) hR
  rw [hOldSet] at cover
  exact ⟨cover.castRegion hActive⟩

end ContinuousRectangleTilings
