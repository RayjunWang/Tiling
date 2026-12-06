import Theorems.RectangleTilingsTwoSidedCohortComb

/-! Finite supports and actual separation for the two-sided cohort combs. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open PrivateCohortComb RectilinearNetworkSkeleton

variable {n : ℕ} (W : TwoSidedCohortComb n)

def branchGridCells (j : Fin (n + 1)) : Finset (Site 3) :=
  (Finset.Icc (min (W.height j) W.level) (max (W.height j) W.level)).image
    (fun z => wireSite (W.label j) (W.lane j) z) ∪
  (Finset.Icc (min (W.lane j) W.spineY) (max (W.lane j) W.spineY)).image
    (fun y => wireSite (W.label j) y W.level)

def gridCells : Finset (Site 3) :=
  (Finset.univ.biUnion W.branchGridCells) ∪
    (Finset.Icc (W.label 0) (W.label (Fin.last n))).image (fun t => wireSite t W.spineY W.level)

private theorem wireSite_eq_of_coords {x y z : ℤ} {u : Site 3}
    (hx : u 0 = x) (hy : u 1 = y) (hz : u 2 = z) : wireSite x y z = u := by
  funext j
  fin_cases j
  · exact hx.symm
  · exact hy.symm
  · exact hz.symm

theorem mem_gridCells (u : Site 3) :
    u ∈ W.gridCells ↔
      (∃ j, u 0 = W.label j ∧
        ((u 1 = W.lane j ∧ min (W.height j) W.level ≤ u 2 ∧ u 2 ≤ max (W.height j) W.level) ∨
          (min (W.lane j) W.spineY ≤ u 1 ∧ u 1 ≤ max (W.lane j) W.spineY ∧ u 2 = W.level))) ∨
      (u 1 = W.spineY ∧ u 2 = W.level ∧ W.label 0 ≤ u 0 ∧ u 0 ≤ W.label (Fin.last n)) := by
  simp only [gridCells, branchGridCells, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨j, ⟨t, ⟨hl, hh⟩, rfl⟩ | ⟨t, ⟨hl, hh⟩, rfl⟩⟩ | ⟨t, ⟨hl, hh⟩, rfl⟩)
    · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, hl, hh⟩⟩
    · exact Or.inl ⟨j, rfl, Or.inr ⟨hl, hh, rfl⟩⟩
    · exact Or.inr ⟨rfl, rfl, hl, hh⟩
  · rintro (⟨j, hx, ⟨hy, hl, hh⟩ | ⟨hl, hh, hz⟩⟩ | ⟨hy, hz, hl, hh⟩)
    · exact Or.inl ⟨j, Or.inl ⟨u 2, ⟨hl, hh⟩, wireSite_eq_of_coords hx hy rfl⟩⟩
    · exact Or.inl ⟨j, Or.inr ⟨u 1, ⟨hl, hh⟩, wireSite_eq_of_coords hx rfl hz⟩⟩
    · exact Or.inr ⟨u 0, ⟨hl, hh⟩, wireSite_eq_of_coords rfl hy hz⟩

private theorem labels_range (j : Fin (n + 1)) :
    W.label 0 ≤ W.label j ∧ W.label j ≤ W.label (Fin.last n) :=
  ⟨W.labels_ordered.monotone (Fin.zero_le j), W.labels_ordered.monotone (Fin.le_last j)⟩

theorem roomSite_mem_gridCells (v : Room n) : W.roomSite v ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases v with j | j | j
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, min_le_left _ _, le_max_left _ _⟩⟩
  · exact Or.inl ⟨j, rfl, Or.inl ⟨rfl, min_le_right _ _, le_max_right _ _⟩⟩
  · exact Or.inr ⟨rfl, rfl, W.labels_range j⟩

theorem linkSupport_subset_gridCells (e : Link n) (u : Site 3)
    (h : W.linkSupport e u) : u ∈ W.gridCells := by
  apply (W.mem_gridCells _).mpr
  rcases e with j | j | j
  · obtain ⟨hx, hy, hl, hh⟩ := (W.terminalSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inl ⟨hy, hl, hh.le⟩⟩
  · obtain ⟨hx, hl, hh, hz⟩ := (W.elbowSupport_iff j u).mp h
    exact Or.inl ⟨j, hx, Or.inr ⟨hl, hh.le, hz⟩⟩
  · obtain ⟨hl, hh, hy, hz⟩ := (W.spineSupport_iff j u).mp h
    exact Or.inr ⟨hy, hz, (W.labels_range j.castSucc).1.trans hl, hh.le.trans (W.labels_range j.succ).2⟩

theorem physical_arena_subset (T : ℕ) (hT : 0 < T) :
    (W.physical T hT).arena ⊆ wireGridLiftCells (fun _ t => t * gridPitch T) W.gridCells :=
  W.skeleton.placed_outer_subset_gridLift T hT W.gridCells W.roomSite_mem_gridCells
    W.linkSupport_subset_gridCells

def labels : Finset ℤ := Finset.univ.image W.label

theorem gridCells_disjoint {m : ℕ} {Z : TwoSidedCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level) (hSpine : W.spineY = Z.spineY) :
    Disjoint W.gridCells Z.gridCells := by
  apply Finset.disjoint_left.mpr
  intro u hW hZ
  rcases (W.mem_gridCells u).mp hW with ⟨j, hx, hu⟩ | ⟨hy, hz, _⟩ <;>
    rcases (Z.mem_gridCells u).mp hZ with ⟨k, hx', hu'⟩ | ⟨hy', hz', _⟩
  · exact Finset.disjoint_left.mp hLabel
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hx.symm⟩)
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hx'.symm⟩)
  · have hLane := W.off_spine j
    rcases hu with h | h <;> omega
  · have hLane := Z.off_spine k
    rcases hu' with h | h <;> omega
  · exact hLevel (hz.symm.trans hz')

theorem physical_arena_disjoint {m : ℕ} {Z : TwoSidedCohortComb m}
    (hLabel : Disjoint W.labels Z.labels) (hLevel : W.level ≠ Z.level) (hSpine : W.spineY = Z.spineY)
    (T : ℕ) (hT : 0 < T) :
    Disjoint (W.physical T hT).arena (Z.physical T hT).arena := by
  have hP : 0 < gridPitch T := by unfold gridPitch; positivity
  exact (wireGridLiftCells_disjoint (fun _ t => t * gridPitch T)
    (fun _ _ _ h => mul_lt_mul_of_pos_right h hP) (W.gridCells_disjoint hLabel hLevel hSpine)).mono
    (W.physical_arena_subset T hT) (Z.physical_arena_subset T hT)

theorem physical_connected (T : ℕ) (hT : 0 < T) (v : Room n) :
    Relation.ReflTransGen (W.physical T hT).roomAdjacent (spine 0) v := by
  let L := W.physical T hT
  have hSpine (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (spine j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ k ih => exact ih.tail ⟨Sum.inr (Sum.inr k), Or.inl ⟨rfl, rfl⟩⟩
  have hElbow (j : Fin (n + 1)) : Relation.ReflTransGen L.roomAdjacent (spine 0) (elbow j) := by
    apply (hSpine j).tail
    refine ⟨.inr (.inl j), ?_⟩
    change (W.linkLow (.inr (.inl j)) = spine j ∧ W.linkHigh (.inr (.inl j)) = elbow j) ∨
      (W.linkLow (.inr (.inl j)) = elbow j ∧ W.linkHigh (.inr (.inl j)) = spine j)
    by_cases h : W.lane j < W.spineY <;> simp [linkLow, linkHigh, h]
  rcases v with j | j | j
  · apply (hElbow j).tail
    refine ⟨.inl j, ?_⟩
    change (W.linkLow (.inl j) = elbow j ∧ W.linkHigh (.inl j) = .inl j) ∨
      (W.linkLow (.inl j) = .inl j ∧ W.linkHigh (.inl j) = elbow j)
    by_cases h : W.height j < W.level <;> simp [linkLow, linkHigh, terminal, h]
  · exact hElbow j
  · exact hSpine j

end ContinuousRectangleTilings.TwoSidedCohortComb
