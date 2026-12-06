import Theorems.RectangleTilingsWallProtectedHeterogeneousCap
import Theorems.RectangleTilingsRegularInnerLeadChart
import Theorems.RectangleTilingsWideNativeLeadTube
import Theorems.RectangleTilingsNativePhysicalHoleClearance
import Theorems.RectangleTilingsAuxiliaryPrimitiveBoundary

/-! Actual late regular cells and native lead cores keep their early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open EarlyWallReserve RectilinearNetworkSkeleton

theorem nativeWideLeadCore_inset
    (A R : HalfOpenLatticeBox 3) (T : ℕ) (coarse : Site 3) (side : Bool) (reserve : ℤ)
    (hT : reserve < (T : ℤ)) (hR : R.IsNestedIn A)
    (hRoom : ∀ j, A.lower j + reserve < (placedGridRoom T coarse).lower j ∧
      (placedGridRoom T coarse).upper j < A.upper j - reserve)
    (hTang : ∀ j ≠ (2 : Fin 3), R.lower j ≤ (placedGridRoom T coarse).lower j ∧
      (placedGridRoom T coarse).upper j ≤ R.upper j)
    (hRWidth : reserve < R.upper 2 - R.lower 2)
    (hDepth : (nativeWideLeadEnds R T coarse side).1 ≤ (nativeWideLeadEnds R T coarse side).2) :
    let C := nativeWideLeadTube R T coarse side true
    ∀ j, A.lower j + reserve < C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j < A.upper j - reserve := by
  intro C j
  have ht := Int.natCast_nonneg T
  by_cases hj : j = (2 : Fin 3)
  · subst j
    have h := hRoom 2
    have hR2 := hR 2
    have hOrder : (placedGridRoom T coarse).lower 2 ≤ (placedGridRoom T coarse).upper 2 := by
      change coarse 2 * gridPitch T ≤ coarse 2 * gridPitch T + 3 * (T : ℤ)
      omega
    cases hs : side <;>
      simp [C, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab, hs] at hDepth ⊢ <;> omega
  · have he := hR j
    have hf := hTang j hj
    simp [C, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore,
      placedGridRoom] at hf ⊢
    omega

theorem ExteriorFatChart.eligible_of_region_inset {fat reserve : ℤ} {U : Finset (Site 3)}
    (X : ExteriorFatChart fat U) (hFat : 0 < fat) (A : HalfOpenLatticeBox 3)
    (hIn : U ⊆ (⟨fun j => A.lower j + reserve + 1, fun j => A.upper j - reserve - 1⟩ :
      HalfOpenLatticeBox 3).finsetCells) :
    ∀ p, EligibleBox A (X.cell p) reserve := by
  intro p
  have hp (j : Fin 3) : (X.cell p).lower j < (X.cell p).upper j := by
    have h := X.width p j
    omega
  have hn := HalfOpenLatticeBox.isNestedIn_of_positive_cells_subset hp ((X.cell_subset p).trans hIn)
  apply eligibleBox_of_inset
  intro j
  have h := hn j
  change A.lower j + reserve + 1 ≤ (X.cell p).lower j ∧ _ ∧
    (X.cell p).upper j ≤ A.upper j - reserve - 1 at h
  omega

theorem ProtectedNetworkLayout.exists_innerLeadChart_eligible
    {V E κ : Type} [Fintype V] [Fintype E] [Fintype κ] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (root : V)
    (hConn : ∀ v, Relation.ReflTransGen L.roomAdjacent root v)
    (outer core : κ → HalfOpenLatticeBox 3) (normal : κ → Fin 3) (side : κ → Bool) (into : κ → V)
    (hShell : ∀ k, StraightCorridorShell (outer k) (core k) (normal k) g)
    (hProfile : ∀ k, CorridorRoomProfile (outer k) (core k) (L.room (into k))
      (L.roomCore (into k)) (normal k) (side k))
    (hOpen : ∀ k, annularArmIndex (normal k) (side k) ∈ L.arms (into k))
    (hOutside : ∀ k, Disjoint L.innerNetwork (core k).finsetCells)
    (hPair : Pairwise fun i j => Disjoint (core i).finsetCells (core j).finsetCells)
    (A : HalfOpenLatticeBox 3) (reserve : ℤ)
    (hArena : L.arena ⊆ (⟨fun j => A.lower j + reserve + 1, fun j => A.upper j - reserve - 1⟩ :
      HalfOpenLatticeBox 3).finsetCells)
    (hCore : ∀ k j, A.lower j + reserve < (core k).lower j ∧ (core k).lower j ≤ (core k).upper j ∧
      (core k).upper j < A.upper j - reserve) :
    ∃ X : ExteriorFatChart g (L.innerNetwork ∪ Finset.univ.biUnion fun k => (core k).finsetCells),
      X.count ≤ 7 * Fintype.card V + Fintype.card E + Fintype.card κ ∧
      (∀ s : L.InnerSlot, ∃ v, X.cell v = L.innerBox s) ∧
      (∀ k, ∃ v, X.cell v = core k) ∧ ∀ v, EligibleBox A (X.cell v) reserve := by
  obtain ⟨X, hCount, hOld, hLead⟩ := L.exists_innerLeadChart hg root hConn outer core normal side into
    hShell hProfile hOpen hOutside hPair
  refine ⟨X, hCount, hOld, hLead, X.eligible_of_region_inset hg A ?_⟩
  apply Finset.union_subset
  · refine (show L.innerNetwork ⊆ L.arena from ?_).trans hArena
    rw [← (L.partition hg).2]
    exact Finset.subset_union_right
  · apply Finset.biUnion_subset.mpr
    intro k _
    apply HalfOpenLatticeBox.IsNestedIn.finsetCells_subset
    intro j
    have h := hCore k j
    change A.lower j + reserve + 1 ≤ (core k).lower j ∧ _ ∧ (core k).upper j ≤ A.upper j - reserve - 1
    omega

end ContinuousRectangleTilings
