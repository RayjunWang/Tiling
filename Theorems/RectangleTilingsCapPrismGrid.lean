import Theorems.RectangleTilingsCapExteriorGrid

/-! Each cap prism retains the full literal cap thickness. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_capPrisms_from_endpointGrid {ι : Type*} (B : HalfOpenLatticeBox 2)
    (I : Finset ι) (O : ι → HalfOpenLatticeBox 2) (levels : Fin 2 → Finset ℤ) (N fat : ℕ)
    (hCount : ∀ j, (levels j).card ≤ N)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hO : ∀ p ∈ I, ∀ j, (O p).lower j ∈ levels j ∧ (O p).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x)
    (start : ℤ) (height : ℕ) :
    ∃ J : Finset (HalfOpenLatticeBox 2), J.card ≤ (N * N) ^ 2 ∧
      (∀ C ∈ J, ∀ j, (fat : ℤ) ≤ C.upper j - C.lower j) ∧
      ((J : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint fun C => (tailPrismBox start height C).finsetCells) ∧
      (J.biUnion fun C => (tailPrismBox start height C).finsetCells) =
        (tailPrismBox start height B).finsetCells \ I.biUnion (fun p => (tailPrismBox start height (O p)).finsetCells) := by
  obtain ⟨J, hJ, hUnion, hDisjoint, hWidth⟩ := exists_boxExteriorGridCover B I O levels N fat hCount hB hO hGap
  refine ⟨J, hJ, fun C hC => (hWidth C hC).2, ?_, ?_⟩
  · intro C hC D hD hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox start height C).finsetCells at hu
    change u ∈ (tailPrismBox start height D).finsetCells at hv
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu hv
    exact Finset.disjoint_left.mp (hDisjoint hC hD hne) hu.2.2 hv.2.2
  · have hMembership (C : HalfOpenLatticeBox 2) (u : Site 3) :
        u ∈ (tailPrismBox start height C).finsetCells ↔
        start ≤ u 0 ∧ u 0 < start + (height : ℤ) ∧ (fun j => u j.succ) ∈ C.finsetCells := by
      rw [← tailPrismCells_box, mem_tailPrismCells]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, hMembership]
    have h := Finset.ext_iff.mp hUnion (fun j : Fin 2 => u j.succ)
    simp only [Finset.mem_biUnion, Finset.mem_sdiff] at h
    constructor
    · rintro ⟨C, hC, hl, hh, hF⟩
      obtain ⟨hBase, hAvoid⟩ := h.mp ⟨C, hC, hF⟩
      exact ⟨⟨hl, hh, hBase⟩, fun ⟨p, hp, _, _, huv⟩ => hAvoid ⟨p, hp, huv⟩⟩
    · rintro ⟨⟨hl, hh, hBase⟩, hAvoid⟩
      obtain ⟨C, hC, hF⟩ := h.mpr ⟨hBase, fun ⟨p, hp, hp'⟩ => hAvoid ⟨p, hp, hl, hh, hp'⟩⟩
      exact ⟨C, hC, hl, hh, hF⟩

end ContinuousRectangleTilings

