import Theorems.RectangleTilingsBoundedNativeLeadReserve
import Theorems.RectangleTilingsActualCohortCombFamily
import Theorems.RectangleTilingsWideStationaryBans
import Theorems.RectangleTilingsNativeCornerReceiverSelection

/-! Read the actual private lead placements in the coordinates of the common comb. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem blockedCohortMeshLabels_reindex {ρ : Type}
    (S : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (mesh : ℕ)
    (e : Fin 3 ≃ Fin 3) (j : Fin 3) :
    blockedCohortMeshLabels S (fun r => (obstacle r).reindex e) mesh j =
      blockedCohortMeshLabels S obstacle mesh (e j) := rfl

/-- The physical-coordinate native exclusions are exactly the two
obstacle exclusions of the reindexed regular comb. -/
theorem nativeLead_comb_labels {ρ : Type}
    (S : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (mesh : ℕ) (old q : Site 3)
    (hKeep : q 1 = old 1)
    (hOld : old 1 ∉ stationaryLeadBans S obstacle long mesh 1)
    (hRay : q 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) obstacle mesh 2) :
    let e := cohortRoutingAxes
    let reindexed (r : ρ) := (obstacle r).reindex e
    let axis (r : ρ) := e.symm (long r)
    q 1 ∉ blockedCohortMeshLabels (S.filter fun r => axis r ≠ 0) reindexed mesh 0 ∧
      q 2 ∉ blockedCohortMeshLabels (S.filter fun r => axis r = 0) reindexed mesh 1 := by
  classical
  intro e reindexed axis
  have hAxis (r : ρ) : axis r = 0 ↔ long r = 1 := by
    change e.symm (long r) = 0 ↔ _
    rw [Equiv.symm_apply_eq]
    simp [e]
  simp only [reindexed, blockedCohortMeshLabels_reindex, e, cohortRoutingAxes_zero, cohortRoutingAxes_one]
  have hEq : S.filter (fun r => axis r = 0) = S.filter (fun r => long r = 1) := by
    ext r
    simp only [Finset.mem_filter, hAxis]
  have hNe : S.filter (fun r => axis r ≠ 0) = S.filter (fun r => long r ≠ 1) := by
    ext r
    simp only [Finset.mem_filter, ne_eq, hAxis]
  rw [hEq, hNe, hKeep]
  exact ⟨by simpa [stationaryLeadBans] using hOld, hRay⟩

/-- Guard separation rules out every foreign native enclosure and
every foreign lead room. At attachments the lead meets the owner
enclosure and its own regular room through the literal two faces. -/
theorem nativeLead_disjoint_nodes {V I : Type}
    (raw guard : V → HalfOpenLatticeBox 3) (owner : I → V)
    (mesh : ℕ) (hMesh : 0 < mesh) (q : I → Site 3) (side : V → Bool)
    (hRaw : ∀ v, (raw v).IsNestedIn (guard v))
    (hGuard : Pairwise fun v u => (guard v).SeparatedBy (guard u) 1)
    (hTube : ∀ i, (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false).IsNestedIn
      (guard (owner i)))
    (hLabel : Function.Injective fun i => q i 1) :
    let outer (i : I) := nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false
    (∀ i v, Disjoint (outer i).cells (raw v).cells) ∧
      (∀ i k, Disjoint (outer i).cells (placedGridRoom mesh (q k)).cells) := by
  intro outer
  constructor
  · intro i v
    by_cases he : owner i = v
    · subst v
      exact (nativeWideLead_disjoint_ownNodes (raw (owner i)) mesh (q i) (side (owner i))).1
    · apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j, hj⟩ := hGuard he
      have h₁ := hx j
      have h₂ := hy j
      have ht := hTube i j
      have hr := hRaw v j
      change (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false).lower j ≤ x j ∧
        x j < (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false).upper j at h₁
      change (raw v).lower j ≤ x j ∧ x j < (raw v).upper j at h₂
      rcases hj with h | h <;> omega
  · intro i k
    by_cases he : i = k
    · subst k
      exact (nativeWideLead_disjoint_ownNodes (raw (owner i)) mesh (q i) (side (owner i))).2
    · have hd := nativeWideLeadRoom_disjoint_of_distinct_label (raw (owner i)) (raw (owner k))
        mesh hMesh (q i) (q k) (side (owner i)) (side (owner k)) 1 (by decide)
        (fun h => he (hLabel h))
      exact hd.mono Set.subset_union_right Set.subset_union_left

/-- An axial end site can lie one step beyond its guard, and the
single empty lattice layer between the guards accounts for this. -/
theorem tubeEndSites_avoid_separated_guard
    {outer core G H : HalfOpenLatticeBox 3} {axis : Fin 3} {fat : ℤ}
    (shell : StraightCorridorShell outer core axis fat) (hf : 0 ≤ fat)
    (hOuter : outer.IsNestedIn G) (hGuard : G.SeparatedBy H 1) :
    Disjoint (StraightCorridorShell.endSites outer core axis) H.cells := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, hSep⟩ := hGuard
  have hL := (hOuter j).1
  have hU := (hOuter j).2.2
  have hH := hy j
  have hBounds : outer.lower j - 1 ≤ x j ∧ x j ≤ outer.upper j := by
    by_cases hj : j = axis
    · subst j
      have hw := (hOuter axis).2.1
      rcases hx.1 with h | h <;> omega
    · have h := hx.2 j hj
      have hl := (shell.nested hf j).1
      have hu := (shell.nested hf j).2.2
      omega
  rcases hSep with h | h <;> omega

/-- Every rounded native room has a literal unoccupied emitting corner.
Its own leads leave that corner free by the positive core setback, and
foreign leads cannot reach it from their separate guards. -/
theorem nativeLead_corner_clear {V I : Type}
    (raw guard : V → HalfOpenLatticeBox 3) (owner : I → V)
    (mesh : ℕ) (hMesh : 0 < mesh) (q : I → Site 3) (side : V → Bool)
    (hRaw : ∀ v, (raw v).IsNestedIn (guard v)) (hPos : ∀ v j, (raw v).lower j < (raw v).upper j)
    (hGuard : Pairwise fun v u => (guard v).SeparatedBy (guard u) 1)
    (hTube : ∀ i, (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false).IsNestedIn
      (guard (owner i)))
    (hLength : ∀ i, (mesh : ℤ) ≤
      (nativeWideLeadEnds (raw (owner i)) mesh (q i) (side (owner i))).2 -
      (nativeWideLeadEnds (raw (owner i)) mesh (q i) (side (owner i))).1)
    (hTang : ∀ i, (raw (owner i)).lower 0 ≤ (placedGridRoom mesh (q i)).lower 0) :
    ∀ v i, enclosureFaceInnerCornerSite (raw v) 2 (side v) ∉ StraightCorridorShell.endSites
      (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) false)
      (nativeWideLeadTube (raw (owner i)) mesh (q i) (side (owner i)) true) 2 := by
  intro v i
  by_cases hEq : owner i = v
  · subst v
    have hl := hTang i
    have hm := Int.natCast_pos.mpr hMesh
    apply nativeWideLead_innerCorner_not_end
    simp only [placedGridRoom] at hl
    simp only [placedGridCore]
    omega
  · have hShell := nativeWideLead_shell (raw (owner i)) mesh (q i) (side (owner i)) (hLength i)
    have hDisjoint := tubeEndSites_avoid_separated_guard hShell (Int.natCast_nonneg mesh) (hTube i) (hGuard hEq)
    intro hx
    have hxRaw := enclosureFaceInnerCornerSite_mem (raw v) 2 (side v) (hPos v)
    apply Set.disjoint_left.mp hDisjoint hx
    intro j
    exact ⟨(hRaw v j).1.trans (hxRaw j).1, (hxRaw j).2.trans_le (hRaw v j).2.2⟩

end ContinuousRectangleTilings.LiteralCohortTags
