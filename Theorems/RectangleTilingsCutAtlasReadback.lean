import Theorems.RectangleTilingsCompressProtectedChart
import Theorems.RectangleTilingsOppositeReceiverFrame

/-! Exact region and receiving-plane readback in one auxiliary atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

theorem stretchRegion_subset_iff (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site 3)) : stretchRegion φ U ⊆ stretchRegion φ V ↔ U ⊆ V := by
  constructor
  · intro h x hx
    let p : Site 3 := fun j => φ j (x j)
    have hp : p ∈ (wireGridBlock φ x).cells := by
      intro j
      exact ⟨le_rfl, hφ j (by change x j < x j + 1; omega)⟩
    have hU : p ∈ stretchRegion φ U :=
      Finset.mem_biUnion.mpr ⟨x, hx, ((wireGridBlock φ x).mem_finsetCells_iff p).mpr hp⟩
    obtain ⟨y, hy, hp'⟩ := Finset.mem_biUnion.mp (h hU)
    by_cases he : x = y
    · exact he.symm ▸ hy
    · exact (Set.disjoint_left.mp (wireGridBlock_cells_disjoint φ hφ he) hp
        (((wireGridBlock φ y).mem_finsetCells_iff p).mp hp')).elim
  · intro h x hx
    obtain ⟨y, hy, hu⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨y, h hy, hu⟩

theorem stretchRegion_disjoint_iff (φ : Fin 3 → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site 3)) : Disjoint (stretchRegion φ U) (stretchRegion φ V) ↔ Disjoint U V := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    let p : Site 3 := fun j => φ j (x j)
    have hp : p ∈ (wireGridBlock φ x).finsetCells := by
      apply ((wireGridBlock φ x).mem_finsetCells_iff p).mpr
      intro j
      exact ⟨le_rfl, hφ j (by change x j < x j + 1; omega)⟩
    exact Finset.disjoint_left.mp h
      (Finset.mem_biUnion.mpr ⟨x, hx, hp⟩) (Finset.mem_biUnion.mpr ⟨x, hy, hp⟩)
  · exact wireGridLiftCells_disjoint φ hφ

theorem stretchRegion_union (φ : Fin 3 → ℤ → ℤ) (U V : Finset (Site 3)) :
    stretchRegion φ (U ∪ V) = stretchRegion φ U ∪ stretchRegion φ V := by
  ext x
  change x ∈ (U ∪ V).biUnion _ ↔ x ∈ U.biUnion _ ∪ V.biUnion _
  simp only [Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨y, h, hp⟩ => h.elim (fun hu => Or.inl ⟨y, hu, hp⟩) (fun hv => Or.inr ⟨y, hv, hp⟩),
    fun h => h.elim (fun ⟨y, hu, hp⟩ => ⟨y, Or.inl hu, hp⟩) (fun ⟨y, hv, hp⟩ => ⟨y, Or.inr hv, hp⟩)⟩

/-- The same receiving depth fits a compressed cell at the compressed
shared plane. Only the two original receiving-cell cuts are needed. -/
theorem compressCutBox_receiverPlane {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep)
    (R B : HalfOpenLatticeBox 3) (hB : UsesCuts levels B)
    (i : Fin 3) (side : Bool) (depth : ℕ) (hKeep : depth ≤ keep)
    (hWidth : (depth : ℤ) ≤ B.upper i - B.lower i)
    (hFace : if side then B.upper i = R.lower i else B.lower i = R.upper i) :
    let R' := compressCutBox C R
    let B' := compressCutBox C B
    let E := R'.farLayerBox i side depth
    B'.lower i ≤ E.lower i ∧ E.upper i ≤ B'.upper i ∧
      (if side then B'.upper i = R'.lower i else B'.lower i = R'.upper i) := by
  intro R' B' E
  have hDepth : (depth : ℤ) ≤ B'.upper i - B'.lower i :=
    compressCutBox_width_ge C hB depth (Int.natCast_nonneg _) (Int.ofNat_le.mpr hKeep) i hWidth
  have he : if side then B'.upper i = R'.lower i else B'.lower i = R'.upper i := by
    cases side
    · exact congrArg (C i).compressed hFace
    · exact congrArg (C i).compressed hFace
  refine ⟨?_, ?_, he⟩
  all_goals
    dsimp only [E]
    first
    | rw [HalfOpenLatticeBox.farLayerBox_normal_lower]
    | rw [HalfOpenLatticeBox.farLayerBox_normal_upper]
    cases side <;> simp at he ⊢ <;> omega

end ContinuousRectangleTilings
