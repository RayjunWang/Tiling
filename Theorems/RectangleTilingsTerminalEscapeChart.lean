import Theorems.RectangleTilingsTerminalEscapePartition
import Theorems.RectangleTilingsPrismConnectivity
import Theorems.RectangleTilingsAlignedPartitionConnectivity

/-! A connected disjoint fat local chart preserving both literal cores. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours AlignedPartitionConnectivity

/-- The local escape has at most seven disjoint fat cells. The actual
terminal room and actual column footprint are retained as whole cells,
so a physical hole inside the terminal is never cut by a foreign plane. -/
theorem exists_local_prism_chart (a : ℕ) (ha : 0 < a) (T : HalfOpenLatticeBox 2)
    (q : Site 2) (y start : ℤ) (height : ℕ) (hHeight : a ≤ height)
    (hHDiv : (a : ℤ) ∣ height)
    (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hTDiv : ∀ j, (a : ℤ) ∣ T.upper j - T.lower j)
    (hQ : ∀ j, Int.ModEq (a : ℤ) (q j) (T.lower j)) (hy : Int.ModEq (a : ℤ) y (T.lower 1))
    (hX : T.upper 0 ≤ q 0 ∨ q 0 + (a : ℤ) ≤ T.lower 0) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3)
      (adj : Fin n → Fin n → Prop) (source target : Fin n),
      n ≤ 7 ∧ cell source = tailPrismBox start height T ∧
      cell target = tailPrismBox start height (square a q) ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = tailPrismCells start height (cells a T q y) ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (a : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      Symmetric adj ∧ (∀ v, Relation.ReflTransGen adj source v) ∧
      (∀ u v, adj u v → FatRectangularFaceAdjacent a (cell u) (cell v)) ∧
      ∀ D : ℕ, D ≤ a → ∀ u v, adj u v →
        ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
          (a : ℤ) - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by
  classical
  have ha' : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have hHeightPos : 0 < height := ha.trans_le hHeight
  have hOrdered (j : Fin 2) : T.lower j ≤ T.upper j := by have := hFat j; omega
  let S := live a T q y
  let C (i : ↥S) := tailPrismBox start height (primitive a T q y i.val)
  have hWidth (i : ↥S) (j : Fin 3) : (a : ℤ) ≤ (C i).upper j - (C i).lower j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa [C, tailPrismBox] using Int.ofNat_le.mpr hHeight
    · exact live_fat a T q y hTDiv hQ hy i.val i.property j
  have hSource : (.inl 0 : Index) ∈ S := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_source]
    have hf := hFat j
    omega
  have hTarget : (.inr (.inl 0) : Index) ∈ S := by
    apply (mem_live _ _ _ _ _).mpr
    intro j
    rw [primitive_target]
    change q j < q j + (a : ℤ)
    omega
  have hDisj : Pairwise fun i j : ↥S => Disjoint (C i).finsetCells (C j).finsetCells := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hp := primitive_disjoint a T q y (hOrdered 1) hX hne
    change z ∈ (tailPrismBox start height (primitive a T q y i.val)).finsetCells at hzi
    change z ∈ (tailPrismBox start height (primitive a T q y j.val)).finsetCells at hzj
    rw [← tailPrismCells_box] at hzi hzj
    exact Finset.disjoint_left.mp hp ((mem_tailPrismCells _ _ _ z).mp hzi).2.2
      ((mem_tailPrismCells _ _ _ z).mp hzj).2.2
  have hCover : Finset.univ.biUnion (fun i : ↥S => (C i).finsetCells) =
      tailPrismCells start height (cells a T q y) := by
    rw [← live_cover a T q y hOrdered hX]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨i, hl, hu, hp⟩
      exact ⟨hl, hu, i.val, i.property, hp⟩
    · rintro ⟨hl, hu, i, hi, hp⟩
      exact ⟨⟨i, hi⟩, hl, hu, hp⟩
  let base : Site 3 := Fin.cons start T.lower
  have hPhase (i : ↥S) (j : Fin 3) : Int.ModEq (a : ℤ) ((C i).lower j) (base j) ∧
      Int.ModEq (a : ℤ) ((C i).upper j) (base j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨Int.ModEq.refl _, ?_⟩
      simpa only [C, tailPrismBox, base, Fin.cons_zero, add_zero] using
        (Int.ModEq.refl start).add (Int.modEq_zero_iff_dvd.mpr hHDiv)
    · exact primitive_phase a a T q T.lower y (dvd_refl _)
        (fun j => ⟨Int.ModEq.refl _, (Int.modEq_iff_dvd.mpr (hTDiv j)).symm⟩) hQ hy i.val j
  have hConnected (i j : ↥S) : Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent a (C i) (C j)) i j := by
    have hMem (i : ↥S) : (C i).lower ∈ (C i).finsetCells := by
      rw [HalfOpenLatticeBox.mem_finsetCells_iff]
      intro j
      have hw := hWidth i j
      exact ⟨le_rfl, by omega⟩
    have hUnionMem (i : ↥S) : (C i).lower ∈ tailPrismCells start height (cells a T q y) := by
      rw [← hCover]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hMem i⟩
    have hPath : Relation.ReflTransGen (RegionUnitAdjacent (Finset.univ.biUnion (fun i : ↥S => (C i).finsetCells)))
        (C i).lower (C j).lower := by
      rw [hCover]
      exact prism_unit_connected start height hHeightPos (cells a T q y)
        (fun p hp r hr => unit_connected a ha T q y (hFat 0) p r hp hr) _ _ (hUnionMem i) (hUnionMem j)
    exact box_path_of_site_path a C base hPhase hDisj (hMem i) (hMem j) hPath
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  let cell (v : Fin S.card) := C (e v)
  let source := e.symm ⟨.inl 0, hSource⟩
  let target := e.symm ⟨.inr (.inl 0), hTarget⟩
  let adj (u v : Fin S.card) := FatRectangularFaceAdjacent a (cell u) (cell v)
  have hW (v : Fin S.card) (j : Fin 3) : (a : ℤ) ≤ (cell v).upper j - (cell v).lower j := hWidth (e v) j
  refine ⟨S.card, cell, adj, source, target, live_card_le a T q y, ?_, ?_, ?_, ?_, hW,
    (fun _ _ h => fatRectangularFaceAdjacent_symm _ h), ?_, (fun _ _ h => h), ?_⟩
  · simp only [cell, source, Equiv.apply_symm_apply, C, primitive_source]
  · simp only [cell, target, Equiv.apply_symm_apply, C, primitive_target]
  · rw [← hCover]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨e v, hv⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, by simpa only [cell, Equiv.apply_symm_apply] using hi⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro z hzv hzw
    exact Finset.disjoint_left.mp (hDisj (fun he => hvw (e.injective he)))
      (((cell v).mem_finsetCells_iff z).mpr hzv) (((cell w).mem_finsetCells_iff z).mpr hzw)
  · intro v
    have hp := hConnected (e source) (e v)
    have hl : Relation.ReflTransGen adj (e.symm (e source)) (e.symm (e v)) :=
      Relation.ReflTransGen.lift e.symm (fun _ _ h => by simpa only [adj, cell, Equiv.apply_symm_apply] using h) hp
    simpa only [Equiv.symm_apply_apply] using hl
  · intro D hD u v huv
    have hc : (D : ℤ) ≤ a := Int.ofNat_le.mpr hD
    exact exists_orientedFatFaceFrame_of_contact cell D a huv
      (fun j => ⟨hc.trans (hW u j), hc.trans (hW v j)⟩)

end ContinuousRectangleTilings.TerminalEscapePartition
