import Theorems.RectangleTilingsPrivateWrapperGlobalExterior
import Theorems.RectangleTilingsProjectedRodExterior

/-!
# Central wrapper exteriors in the presence of whole foreign carriers

The foreign carriers may span the movie direction. Each has two
nonspanning lateral directions, and its actual clipped one-cell collar
avoids the wrapper and all other whole carriers. Internal subdivisions
of a foreign carrier play no role and may have arbitrary face contacts.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior

theorem clipped_collar_avoids_box {d : ℕ} (ambient R C : HalfOpenLatticeBox d)
    (hSep : R.SeparatedBy C 1) :
    Disjoint
      ({u | ∀ j, max (ambient.lower j) (R.lower j - 1) ≤ u j ∧
        u j < min (ambient.upper j) (R.upper j + 1)} : Set (Site d)) C.cells := by
  obtain ⟨j, h | h⟩ := hSep
  all_goals
    apply Set.disjoint_left.mpr
    intro u hu hv
    have hr := hu j
    have hc := hv j
    have hlo := le_max_right (ambient.lower j) (R.lower j - 1)
    have hhi := min_le_right (ambient.upper j) (R.upper j + 1)
    omega

namespace PrivateWrapper

/-- Remove the whole foreign carriers after constructing the exterior of
the central wrapper. All collar safety is derived from literal box gaps;
neither a forest statement nor a supplied detour is assumed. -/
theorem foreign_exterior_connected_of_wrapper {κ ι : Type} [Fintype κ]
    (a : ℕ) (ambient : HalfOpenLatticeBox 3) (T : κ → HalfOpenLatticeBox 2)
    (q : κ → Site 2) (y start : κ → ℤ) (height : κ → ℕ)
    (level : ℤ) (length : ℕ) (left right s : ℤ)
    (J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
    (hWrapper : RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ (arena a T q y start height level length left right s : Set (Site 3))))
    (hNest : ∀ r ∈ J, (foreign r).IsNestedIn ambient)
    (hPos : ∀ r ∈ J, ∀ j, (foreign r).lower j < (foreign r).upper j)
    (hNonspan : ∀ r ∈ J, NonspanningTwo ambient (foreign r))
    (hForeign : (J : Set ι).Pairwise fun r t => (foreign r).SeparatedBy (foreign t) 1)
    (hClear : ∀ r ∈ J, ∀ v,
      (foreign r).SeparatedBy (cell a T q y start height level length left right s v) 1) :
    RegionPathConnected LatticeUnitAdjacent
      (ambient.cells \ ((arena a T q y start height level length left right s : Set (Site 3)) ∪
        {u | ∃ r ∈ J, u ∈ (foreign r).cells})) := by
  classical
  let U := ambient.cells \ (arena a T q y start height level length left right s : Set (Site 3))
  let collar (r : ι) := (collarOuter ambient (foreign r)).cells \ (foreign r).cells
  have hPath (r : ι) (hr : r ∈ J) : RegionPathConnected LatticeUnitAdjacent (collar r) := by
    intro u v hu hv
    apply Relation.ReflTransGen.mono ?_ (collar_connected ambient (foreign r)
      (hNest r hr) (hPos r hr) (hNonspan r hr) hu hv)
    rintro x z ⟨hx, hz, axis, hs, he⟩
    exact ⟨hx, hz, axis, hs.imp Eq.symm Eq.symm, he⟩
  have hSafe (r : ι) (hr : r ∈ J) : collar r ⊆ U \ {u | ∃ t ∈ J, u ∈ (foreign t).cells} := by
    intro u hu
    have hAmbient := (nested_collar ambient (foreign r) (hNest r hr)).2
    refine ⟨⟨fun j => ⟨(hAmbient j).1.trans (hu.1 j).1,
      (hu.1 j).2.trans_le (hAmbient j).2.2⟩, ?_⟩, ?_⟩
    · intro hW
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hW
      exact Set.disjoint_left.mp (clipped_collar_avoids_box ambient (foreign r)
        (cell a T q y start height level length left right s v) (hClear r hr v)) hu.1
          (((cell a T q y start height level length left right s v).mem_finsetCells_iff _).mp hv)
    · rintro ⟨t, ht, hut⟩
      by_cases he : r = t
      · subst t
        exact hu.2 hut
      · exact Set.disjoint_left.mp (clipped_collar_avoids_box ambient (foreign r) (foreign t)
          (hForeign hr ht he)) hu.1 hut
  have hFront (r : ι) (_ : r ∈ J) {u v : Site 3}
      (hu : u ∈ U \ (foreign r).cells) (_ : v ∈ U)
      (hv : v ∈ (foreign r).cells) (hUV : LatticeUnitAdjacent u v) : u ∈ collar r := by
    refine ⟨?_, hu.2⟩
    obtain ⟨axis, hs, he⟩ := hUV
    intro j
    have hj := hv j
    have hStep : (foreign r).lower j - 1 ≤ u j ∧ u j < (foreign r).upper j + 1 := by
      by_cases hjEq : j = axis
      · subst j
        rcases hs with hs | hs <;> omega
      · rw [he j hjEq]
        omega
    exact ⟨max_le (hu.1.1 j).1 hStep.1, lt_min (hu.1.1 j).2 hStep.2⟩
  have hp := regionPathConnected_remove_nodes_with_collars
    (fun u v ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    J (fun r => (foreign r).cells) collar hWrapper hPath
    (fun r hr => collar_nonempty ambient (foreign r) (hNest r hr) (hPos r hr) (hNonspan r hr)) hSafe hFront
  have hEq : U \ {u | ∃ r ∈ J, u ∈ (foreign r).cells} =
      ambient.cells \ ((arena a T q y start height level length left right s : Set (Site 3)) ∪
        {u | ∃ r ∈ J, u ∈ (foreign r).cells}) := by
    ext u
    simp only [U, Set.mem_diff, Set.mem_union]
    tauto
  rwa [hEq] at hp

end PrivateWrapper
end ContinuousRectangleTilings
