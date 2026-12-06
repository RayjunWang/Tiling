import Theorems.RectangleTilingsCohortTerminalMatching

/-! Enclosing boxes and a bounded choice of private grid levels. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_privateGridLevels {ι : Type*} (cohorts : Finset ι) (lo hi : ℤ)
    (hRoom : lo + (cohorts.card : ℤ) ≤ hi) :
    ∃ level : ι → ℤ, (cohorts : Set ι).InjOn level ∧ ∀ t ∈ cohorts, lo ≤ level t ∧ level t < hi := by
  classical
  let e : ↥cohorts ≃ Fin cohorts.card := Fintype.equivFinOfCardEq (Fintype.card_coe cohorts)
  let level (t : ι) : ℤ := if ht : t ∈ cohorts then lo + ((e ⟨t, ht⟩).val : ℤ) else lo
  refine ⟨level, ?_, ?_⟩
  · intro t ht s hs hEq
    have ht' : t ∈ cohorts := ht
    have hs' : s ∈ cohorts := hs
    dsimp only [level] at hEq
    rw [dif_pos ht', dif_pos hs'] at hEq
    have he : (e ⟨t, ht⟩).val = (e ⟨s, hs⟩).val := by omega
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  · intro t ht
    dsimp only [level]
    rw [dif_pos ht]
    have h := (e ⟨t, ht⟩).isLt
    omega

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

/-- The whole path, including arbitrary terminal lanes and long
spine segments, lies in the literal grid enclosure. -/
theorem gridCells_subset_enclosure (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.gridCells : Set (Site 3)) ⊆ B.cells := by
  intro u hu
  rcases (W.mem_gridCells u).mp hu with ⟨j, hx, h | h⟩ | ⟨hy, hz, hlo, hhi⟩
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    have h2 : B.lower 2 ≤ W.height j ∧ W.height j < B.upper 2 := hTerminal j 2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [h.1]
      exact h1
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      omega
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      omega
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [h.2.2]
      exact hLevel
  · have h0 : B.lower 0 ≤ W.label 0 := (hTerminal 0 0).1
    have hN : W.label (Fin.last n) < B.upper 0 := (hTerminal (Fin.last n) 0).2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      omega
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [hy]
      exact hSpine
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [hz]
      exact hLevel

theorem physical_arena_subset_enclosure (T : ℕ) (hT : 0 < T) (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ x => x * RectilinearNetworkSkeleton.gridPitch T) B).finsetCells := by
  intro u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hu)
  have hTp : (0 : ℤ) < T := by exact_mod_cast hT
  have hP : 0 < RectilinearNetworkSkeleton.gridPitch T := by
    dsimp only [RectilinearNetworkSkeleton.gridPitch]; omega
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mpr
  apply wireGridBlock_cells_subset_stretched _ (fun _ _ _ h => mul_lt_mul_of_pos_right h hP)
    (W.gridCells_subset_enclosure B hTerminal hLevel hSpine hv)
  exact (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hu

theorem physicalWithEntrances_enclosed_avoiding_lowerObstacles {ι : Type*}
    (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    (B : HalfOpenLatticeBox 3) (obstacles : Finset ι) (box : ι → HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1)
    (hBelow : ∀ t ∈ obstacles, (box t).upper 2 ≤ W.level * RectilinearNetworkSkeleton.gridPitch T)
    (hLabel : ∀ j, W.label j ∉ lowerObstacleLabels obstacles box T) :
    let region := (W.physicalWithEntrances T hT axis side).arena
    region ⊆ (stretchedLatticeBox (fun _ x => x * RectilinearNetworkSkeleton.gridPitch T) B).finsetCells ∧
      Disjoint region (obstacles.biUnion fun t => (box t).finsetCells) := by
  dsimp only
  rw [W.physicalWithEntrances_arena]
  exact ⟨W.physical_arena_subset_enclosure T hT B hTerminal hLevel hSpine,
    W.physical_disjoint_lowerObstacles obstacles box T hT hBelow hLabel⟩

end PrivateCohortComb

end ContinuousRectangleTilings

