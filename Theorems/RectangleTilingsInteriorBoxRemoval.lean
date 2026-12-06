import Theorems.RectangleTilingsPrivateColumnExterior

/-! Removing actual strictly interior separated rectangular columns
preserves a connected, nonempty planar exterior when their literal unit
collars avoid the previously removed region. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings

theorem remove_interior_boxes_connected_nonempty {ι : Type}
    (B : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι) (Q : ι → HalfOpenLatticeBox 2)
    (hConnected : RegionPathConnected LatticeUnitAdjacent (B.cells \ removed))
    (hNonempty : (B.cells \ removed).Nonempty)
    (hInside : ∀ i ∈ I, ∀ j, B.lower j < (Q i).lower j ∧ (Q i).upper j < B.upper j)
    (hPositive : ∀ i ∈ I, ∀ j, (Q i).lower j < (Q i).upper j)
    (hPair : (I : Set ι).Pairwise fun i j => (Q i).SeparatedBy (Q j) 1)
    (hAvoid : ∀ i ∈ I, Disjoint (TerminalEscapes.columnCollarOuter (Q i)).cells removed) :
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})) ∧
      (B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells})).Nonempty := by
  classical
  let U := B.cells \ removed
  let collar := fun i => (TerminalEscapes.columnCollarOuter (Q i)).cells \ (Q i).cells
  have hSafe (i : ι) (hi : i ∈ I) : collar i ⊆ U \ {u | ∃ j ∈ I, u ∈ (Q j).cells} := by
    intro u hu
    have hAmbient : u ∈ B.cells := by
      intro j
      have hh := hu.1 j
      have hb := hInside i hi j
      change (Q i).lower j - 1 ≤ u j ∧ u j < (Q i).upper j + 1 at hh
      omega
    refine ⟨⟨hAmbient, fun hw => Set.disjoint_left.mp (hAvoid i hi) hu.1 hw⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · subst j
      exact hu.2 huj
    · exact Set.disjoint_left.mp (TerminalEscapes.column_collar_avoids (Q i) (Q j) (hPair hi hj he)) hu.1 huj
  have hPaths := regionPathConnected_remove_nodes_with_collars
    (fun _ _ ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (Q i).cells) collar hConnected
    (fun i hi => TerminalEscapes.column_collar_connected (Q i) (hPositive i hi))
    (fun i hi => TerminalEscapes.column_collar_nonempty (Q i) (hPositive i hi)) hSafe
    (fun i _ u v hu _ hv huv => TerminalEscapes.column_exposed_frontier B (Q i) ⟨hu.1.1, hu.2⟩ hv huv)
  have hEq : B.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (Q i).cells}) =
      U \ {u | ∃ i ∈ I, u ∈ (Q i).cells} := by
    ext u
    constructor
    · rintro ⟨hb, hn⟩
      exact ⟨⟨hb, fun hw => hn (Or.inl hw)⟩, fun hq => hn (Or.inr hq)⟩
    · rintro ⟨⟨hb, hn⟩, hq⟩
      exact ⟨hb, fun hh => hh.elim hn hq⟩
  rw [hEq]
  refine ⟨hPaths, ?_⟩
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨u, hu⟩ := TerminalEscapes.column_collar_nonempty (Q i) (hPositive i hi)
    exact ⟨u, hSafe i hi hu⟩
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa only [he, Finset.notMem_empty, false_and, exists_false, Set.setOf_false, Set.diff_empty] using hNonempty

end ContinuousRectangleTilings
