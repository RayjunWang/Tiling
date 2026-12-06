import Theorems.RectangleTilingsOrientedWallTurnCollar

/-! Actual rectangle and oriented wall-turn producer slices have derived
collars. Simultaneous removal treats a touching wall/turn as one shape,
while separation and locality are checked against its literal components. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

inductive ProducerSliceShape (A : HalfOpenLatticeBox 2) : Type
  | rectangle (R : HalfOpenLatticeBox 2) (nested : R.IsNestedIn A)
      (positive : ∀ j, R.lower j < R.upper j) (nonspanning : TwoNonspanningCoordinates A R)
  | wallTurn (W T : HalfOpenLatticeBox 2) (s : Fin 2 → Bool) (xStart xEnd wallTop yEnd : ℤ)
      (wall : cornerFlipBox s W = lowerWallTurnWall (cornerFlipBox s A) xEnd wallTop)
      (turn : cornerFlipBox s T = lowerWallTurnStem xStart xEnd wallTop yEnd)
      (left : (cornerFlipBox s A).lower 0 < xStart) (width : xStart < xEnd)
      (right : xEnd < (cornerFlipBox s A).upper 0)
      (bottom : (cornerFlipBox s A).lower 1 < wallTop) (height : wallTop < yEnd)
      (top : yEnd < (cornerFlipBox s A).upper 1)

def ProducerSliceShape.region {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) : Set (Site 2) := by
  cases S with
  | rectangle R _ _ _ => exact R.cells
  | wallTurn W T _ _ _ _ _ _ _ _ _ _ _ _ => exact W.cells ∪ T.cells

def ProducerSliceShape.components {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) : Finset (HalfOpenLatticeBox 2) := by
  classical
  cases S with
  | rectangle R _ _ _ => exact {R}
  | wallTurn W T _ _ _ _ _ _ _ _ _ _ _ _ => exact {W, T}

theorem ProducerSliceShape.mem_region_iff {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) (u : Site 2) :
    u ∈ S.region ↔ ∃ R ∈ S.components, u ∈ R.cells := by
  classical
  cases S <;> simp [ProducerSliceShape.region, ProducerSliceShape.components]

theorem clippedBoxCollar_avoids_separated {d : ℕ} (A R T : HalfOpenLatticeBox d)
    (h : R.SeparatedBy T 1) : Disjoint (clippedBoxCollarOuter A R).cells T.cells := by
  apply Set.disjoint_left.mpr
  intro u hu ht
  obtain ⟨j, h | h⟩ := h
  · have he := hu j
    have hm := min_le_right (A.upper j) (R.upper j + 1)
    have hr := ht j
    change _ ∧ u j < min (A.upper j) (R.upper j + 1) at he
    omega
  · have he := hu j
    have hm := le_max_right (A.lower j) (R.lower j - 1)
    have hr := ht j
    change max (A.lower j) (R.lower j - 1) ≤ u j ∧ _ at he
    omega

theorem ProducerSliceShape.exists_collar {A : HalfOpenLatticeBox 2} (S : ProducerSliceShape A) :
    ∃ K : Set (Site 2),
      RegionPathConnected LatticeUnitAdjacent K ∧ K.Nonempty ∧
      K ⊆ A.cells \ S.region ∧
      (∀ u ∈ K, ∃ R ∈ S.components, u ∈ (clippedBoxCollarOuter A R).cells) ∧
      ∀ {u v}, u ∈ A.cells \ S.region → v ∈ S.region → LatticeUnitAdjacent u v → u ∈ K := by
  classical
  cases S with
  | rectangle R hNest hPos hNonspan =>
    let K := (clippedBoxCollarOuter A R).cells \ R.cells
    refine ⟨K, clippedBoxCollar_connected A R hNest hPos hNonspan,
      clippedBoxCollar_nonempty A R hNest hPos hNonspan, ?_, ?_, ?_⟩
    · intro u hu
      have hn := (clippedBoxCollar_nested A R hNest).2
      exact ⟨fun j => ⟨(hn j).1.trans (hu.1 j).1, (hu.1 j).2.trans_le (hn j).2.2⟩, hu.2⟩
    · intro u hu
      exact ⟨R, Finset.mem_singleton_self _, hu.1⟩
    · intro u v hu hv huv
      refine ⟨?_, hu.2⟩
      obtain ⟨axis, hs, he⟩ := huv
      intro j
      have ha := hu.1 j
      have hr := hv j
      have hExpand : R.lower j - 1 ≤ u j ∧ u j < R.upper j + 1 := by
        by_cases hj : j = axis
        · subst j
          rcases hs with hs | hs <;> omega
        · rw [he j hj]
          omega
      exact ⟨max_le ha.1 hExpand.1, lt_min ha.2 hExpand.2⟩
  | wallTurn W T s xStart xEnd wallTop yEnd hW hT hx hxx hX hy hyy hY =>
    obtain ⟨K, hConn, hNE, hSub, hLocal, hFront⟩ :=
      exists_orientedWallTurnCollar A W T s xStart xEnd wallTop yEnd hW hT hx hxx hX hy hyy hY
    refine ⟨K, hConn, hNE, hSub, ?_, hFront⟩
    intro u hu
    rcases hLocal hu with hw | ht
    · exact ⟨W, Finset.mem_insert_self _ _, hw⟩
    · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ht⟩

theorem remove_producerSliceShapes_connected_nonempty {ι : Type}
    (A : HalfOpenLatticeBox 2) (removed : Set (Site 2)) (I : Finset ι)
    (shape : ι → ProducerSliceShape A)
    (hConn : RegionPathConnected LatticeUnitAdjacent (A.cells \ removed))
    (hNE : (A.cells \ removed).Nonempty)
    (hAvoid : ∀ i ∈ I, ∀ R ∈ (shape i).components, Disjoint (clippedBoxCollarOuter A R).cells removed)
    (hPair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ R ∈ (shape i).components,
      ∀ T ∈ (shape j).components, R.SeparatedBy T 1) :
    RegionPathConnected LatticeUnitAdjacent
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region})) ∧
      (A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region})).Nonempty := by
  classical
  choose K hKConn hKNE hKSub hKLocal hKFront using fun i => (shape i).exists_collar
  let U := A.cells \ removed
  have hSafe (i : ι) (hi : i ∈ I) : K i ⊆ U \ {u | ∃ j ∈ I, u ∈ (shape j).region} := by
    intro u hu
    obtain ⟨R, hR, huR⟩ := hKLocal i u hu
    refine ⟨⟨(hKSub i hu).1, fun h => Set.disjoint_left.mp (hAvoid i hi R hR) huR h⟩, ?_⟩
    rintro ⟨j, hj, huj⟩
    by_cases he : i = j
    · exact (hKSub i hu).2 (he ▸ huj)
    obtain ⟨T, hT, huT⟩ := ((shape j).mem_region_iff u).mp huj
    exact Set.disjoint_left.mp (clippedBoxCollar_avoids_separated A R T (hPair i hi j hj he R hR T hT)) huR huT
  have hPath := regionPathConnected_remove_nodes_with_collars
    (fun _ _ ⟨j, hs, he⟩ => ⟨j, hs.symm, fun k hk => (he k hk).symm⟩)
    I (fun i => (shape i).region) K hConn (fun i _ => hKConn i) (fun i _ => hKNE i) hSafe
    (fun i _ u v hu _ hv he => hKFront i ⟨hu.1.1, hu.2⟩ hv he)
  have hEq : A.cells \ (removed ∪ {u | ∃ i ∈ I, u ∈ (shape i).region}) =
      U \ {u | ∃ i ∈ I, u ∈ (shape i).region} := by
    ext u
    simp only [U, Set.mem_diff, Set.mem_union]
    tauto
  rw [hEq]
  refine ⟨hPath, ?_⟩
  by_cases hI : I.Nonempty
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨u, hu⟩ := hKNE i
    exact ⟨u, hSafe i hi hu⟩
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simpa only [he, Finset.notMem_empty, false_and, exists_false, Set.setOf_false, Set.diff_empty] using hNE

end ContinuousRectangleTilings
