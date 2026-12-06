import Theorems.RectangleTilingsWallTurnCollar

/-! Coordinate reflections preserve the actual wall-turn collar,
including both literal wall contacts and every exposed neighbor. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

def cornerFlipSite (s : Fin 2 → Bool) (u : Site 2) : Site 2 :=
  fun j => if s j then -u j - 1 else u j

def cornerFlipBox (s : Fin 2 → Bool) (B : HalfOpenLatticeBox 2) : HalfOpenLatticeBox 2 :=
  ⟨fun j => if s j then -B.upper j else B.lower j, fun j => if s j then -B.lower j else B.upper j⟩

@[simp] theorem cornerFlipSite_involutive (s : Fin 2 → Bool) (u : Site 2) :
    cornerFlipSite s (cornerFlipSite s u) = u := by
  funext j
  cases h : s j <;> simp [cornerFlipSite, h]

@[simp] theorem mem_cornerFlipBox (s : Fin 2 → Bool) (B : HalfOpenLatticeBox 2) (u : Site 2) :
    cornerFlipSite s u ∈ (cornerFlipBox s B).cells ↔ u ∈ B.cells := by
  have interval (j : Fin 2) :
      (cornerFlipBox s B).lower j ≤ cornerFlipSite s u j ∧
        cornerFlipSite s u j < (cornerFlipBox s B).upper j ↔
      B.lower j ≤ u j ∧ u j < B.upper j := by
    cases h : s j <;> simp [cornerFlipSite, cornerFlipBox, h] <;> omega
  exact ⟨fun h j => (interval j).mp (h j), fun h j => (interval j).mpr (h j)⟩

theorem LatticeUnitAdjacent.cornerFlip {u v : Site 2} (h : LatticeUnitAdjacent u v)
    (s : Fin 2 → Bool) : LatticeUnitAdjacent (cornerFlipSite s u) (cornerFlipSite s v) := by
  obtain ⟨j, hStep, hEq⟩ := h
  refine ⟨j, ?_, ?_⟩
  · cases hs : s j <;> simp [cornerFlipSite, hs] <;> omega
  · intro k hk
    simp only [cornerFlipSite, hEq k hk]

theorem cornerFlipBox_clippedCollar (s : Fin 2 → Bool) (A W : HalfOpenLatticeBox 2) :
    cornerFlipBox s (clippedBoxCollarOuter A W) =
      clippedBoxCollarOuter (cornerFlipBox s A) (cornerFlipBox s W) := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · cases h : s j
    · simp [cornerFlipBox, clippedBoxCollarOuter, h]
    · simp only [cornerFlipBox, clippedBoxCollarOuter, h, if_true]
      rw [min_def, max_def]
      split_ifs <;> omega
  · cases h : s j
    · simp [cornerFlipBox, clippedBoxCollarOuter, h]
    · simp only [cornerFlipBox, clippedBoxCollarOuter, h, if_true]
      rw [max_def, min_def]
      split_ifs <;> omega

theorem exists_orientedWallTurnCollar (A W T : HalfOpenLatticeBox 2)
    (s : Fin 2 → Bool) (xStart xEnd wallTop yEnd : ℤ)
    (hW : cornerFlipBox s W = lowerWallTurnWall (cornerFlipBox s A) xEnd wallTop)
    (hT : cornerFlipBox s T = lowerWallTurnStem xStart xEnd wallTop yEnd)
    (hx : (cornerFlipBox s A).lower 0 < xStart) (hxx : xStart < xEnd) (hX : xEnd < (cornerFlipBox s A).upper 0)
    (hy : (cornerFlipBox s A).lower 1 < wallTop) (hyy : wallTop < yEnd) (hY : yEnd < (cornerFlipBox s A).upper 1) :
    ∃ collar : Set (Site 2),
      RegionPathConnected LatticeUnitAdjacent collar ∧ collar.Nonempty ∧
      collar ⊆ A.cells \ (W.cells ∪ T.cells) ∧
      collar ⊆ (clippedBoxCollarOuter A W).cells ∪ (clippedBoxCollarOuter A T).cells ∧
      ∀ {u v}, u ∈ A.cells \ (W.cells ∪ T.cells) → v ∈ W.cells ∪ T.cells →
        LatticeUnitAdjacent u v → u ∈ collar := by
  obtain ⟨hConn, hNE, hSub, hLocal, hFront⟩ :=
    lowerWallTurnCollar_spec (cornerFlipBox s A) xStart xEnd wallTop yEnd hx hxx hX hy hyy hY
  rw [← hW, ← hT] at hSub hLocal hFront
  let K := lowerWallTurnCollar (cornerFlipBox s A) xStart xEnd wallTop yEnd
  let collar := {u | cornerFlipSite s u ∈ K}
  have hAmbient (u : Site 2) : cornerFlipSite s u ∈ (cornerFlipBox s A).cells ↔ u ∈ A.cells :=
    mem_cornerFlipBox _ _ _
  have hObstacle (u : Site 2) : cornerFlipSite s u ∈ (cornerFlipBox s W).cells ∪ (cornerFlipBox s T).cells ↔
      u ∈ W.cells ∪ T.cells := by simp only [Set.mem_union, mem_cornerFlipBox]
  have hPull (u : Site 2) : cornerFlipSite s u ∈
      (cornerFlipBox s A).cells \ ((cornerFlipBox s W).cells ∪ (cornerFlipBox s T).cells) ↔
      u ∈ A.cells \ (W.cells ∪ T.cells) := by
    simp only [Set.mem_diff, hAmbient, hObstacle]
  refine ⟨collar, ?_, ?_, fun u hu => (hPull u).mp (hSub hu), ?_, ?_⟩
  · intro u v hu hv
    have path : RegionPath LatticeUnitAdjacent K (cornerFlipSite s u) (cornerFlipSite s v) := hConn hu hv
    have hMap (x y : Site 2) (hh : x ∈ K ∧ y ∈ K ∧ LatticeUnitAdjacent x y) :
        cornerFlipSite s x ∈ collar ∧ cornerFlipSite s y ∈ collar ∧
          LatticeUnitAdjacent (cornerFlipSite s x) (cornerFlipSite s y) := by
      exact ⟨by simpa [collar] using hh.1, by simpa [collar] using hh.2.1, hh.2.2.cornerFlip s⟩
    have path' : RegionPath LatticeUnitAdjacent collar (cornerFlipSite s (cornerFlipSite s u))
        (cornerFlipSite s (cornerFlipSite s v)) :=
      Relation.ReflTransGen.lift (cornerFlipSite s) hMap path
    simpa only [cornerFlipSite_involutive] using path'
  · obtain ⟨x, hx⟩ := hNE
    exact ⟨cornerFlipSite s x, by simpa [collar] using hx⟩
  · intro u hu
    have h := hLocal hu
    rw [← cornerFlipBox_clippedCollar, ← cornerFlipBox_clippedCollar] at h
    simpa only [Set.mem_union, mem_cornerFlipBox] using h
  · intro u v hu hv he
    exact hFront ((hPull u).mpr hu) ((hObstacle v).mpr hv) (he.cornerFlip s)

end ContinuousRectangleTilings
