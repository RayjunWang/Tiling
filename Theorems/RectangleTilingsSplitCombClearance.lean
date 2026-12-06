import Theorems.RectangleTilingsNativeLeadGuards

/-! Exact avoidance of the three regular comb segment types. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Finite exclusions leave actual distinct usable deck levels in a
bounded literal half-open interval. The exclusion count is additive. -/
theorem exists_privateGridLevels_avoiding {ι : Type*} (cohorts : Finset ι) (used : Finset ℤ)
    (lo hi : ℤ) (hRoom : lo + (cohorts.card : ℤ) + (used.card : ℤ) ≤ hi) :
    ∃ level : ι → ℤ, (cohorts : Set ι).InjOn level ∧
      ∀ t ∈ cohorts, lo ≤ level t ∧ level t < hi ∧ level t ∉ used := by
  classical
  let pool := Finset.Ico lo hi \ used
  have hCard : cohorts.card ≤ pool.card := by
    have hUnion : (Finset.Ico lo hi).card ≤ pool.card + used.card := by
      have hSub : Finset.Ico lo hi ⊆ pool ∪ used := by
        intro x hx
        by_cases hm : x ∈ used
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
      exact (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Int.card_Ico] at hUnion
    omega
  obtain ⟨choice, hChoice, hSize⟩ := Finset.exists_subset_card_eq hCard
  let e : ↥cohorts ≃ ↥choice := Fintype.equivOfCardEq (by simp [hSize])
  let level (t : ι) : ℤ := if ht : t ∈ cohorts then (e ⟨t, ht⟩).val else lo
  refine ⟨level, ?_, ?_⟩
  · intro t ht s hs hEq
    have ht' : t ∈ cohorts := ht
    have hs' : s ∈ cohorts := hs
    dsimp only [level] at hEq
    rw [dif_pos ht', dif_pos hs'] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  · intro t ht
    have h := Finset.mem_sdiff.mp (hChoice (e ⟨t, ht⟩).property)
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp h.1
    simpa [level, ht] using And.intro hl (And.intro hu h.2)

/-- A literal whole regular comb avoids every registered obstacle
when its three segment types use the listed free transverse labels. -/
theorem PrivateCohortComb.physical_avoids_split_obstacles {n : ℕ}
    (W : PrivateCohortComb n) (T : ℕ) (hT : 0 < T)
    {ι : Type*} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hRiser : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.lane j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1)
    (hElbow : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2)
    (hSpine : ∀ i ∈ I,
      W.spineY ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2) :
    Disjoint (W.physical T hT).arena (I.biUnion fun i => (R i).finsetCells) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hR
  obtain ⟨i, hi, hxR⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hx)
  have hPitch : 0 < gridPitch T := by
    have ht := Int.natCast_pos.mpr hT
    unfold gridPitch
    omega
  have hGrid (j : Fin 3) : x j / gridPitch T = p j := by
    have h := ((wireGridBlock (fun _ x => x * gridPitch T) p).mem_finsetCells_iff x).mp hp' j
    change p j * gridPitch T ≤ x j ∧ x j < (p j + 1) * gridPitch T at h
    have hL := (Int.le_ediv_iff_mul_le hPitch).mpr h.1
    have hU := (Int.ediv_lt_iff_lt_mul hPitch).mpr h.2
    omega
  have hHit (j : Fin 3) : p j ∈ blockedCohortMeshLabels ({i} : Finset ι) R T j :=
    (hGrid j) ▸ mem_blockedCohortMeshLabels_of_interval (Finset.mem_singleton_self i)
      (((R i).mem_finsetCells_iff x).mp hxR j)
  rcases (W.mem_gridCells p).mp hp with ⟨j, hx', hp'' | hp''⟩ | ⟨hy', hz', _, _⟩
  · exact (hRiser i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.1 ▸ hHit 1))
  · exact (hElbow i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.2.2 ▸ hHit 2))
  · exact (hSpine i hi).elim (fun h => h (hy' ▸ hHit 1)) (fun h => h (hz' ▸ hHit 2))

end ContinuousRectangleTilings
