import Theorems.RectangleTilingsAuxiliaryBaseCompiler
import Theorems.RectangleTilingsCoalescedBackground

/-! A bounded collection of auxiliary primitives from a periodic background. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_auxiliaryPrimitiveCover_of_periodicBackground {ι : Type*} {C M : ℕ}
    (B : HalfOpenLatticeBox 2) (hC : 0 < C) (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (ports : Finset ι) (H : ι → HalfOpenLatticeBox 2) (lo hi : ι → Fin 2 → ℕ)
    (hlo : ∀ t ∈ ports, ∀ j, lo t j ≤ regularBoxWidth B j / C)
    (hhi : ∀ t ∈ ports, ∀ j, hi t j ≤ regularBoxWidth B j / C)
    (hfat : ∀ t ∈ ports, ∀ j, (C : ℤ) ≤ (H t).upper j - (H t).lower j)
    (start : ℤ) (height : ℕ) (hheight : 0 < height) (hM : M ∣ height) :
    let E (t : ι) := regularBoxEnclosure B C (lo t) (hi t)
    (∀ t ∈ ports, (H t).IsNestedIn (E t)) →
    (ports : Set ι).PairwiseDisjoint (fun t => (E t).finsetCells) →
    (∀ t ∈ ports, ∀ j, (H t).lower j - (E t).lower j = 0 ∨
      (C : ℤ) ≤ (H t).lower j - (E t).lower j) →
    (∀ t ∈ ports, ∀ j, (E t).upper j - (H t).upper j = 0 ∨
      (C : ℤ) ≤ (E t).upper j - (H t).upper j) →
    let bound := ((2 * ports.card + 2) * (2 * ports.card + 2)) ^ 2 + 4 * ports.card
    Nonempty (AuxiliaryBasePrimitiveCover M C bound
      (tailPrismCells start height (B.finsetCells \ ports.biUnion (fun t => (H t).finsetCells)))) := by
  classical
  intro E hn hDis hLeft hRight bound
  obtain ⟨pieces, hCount, hSizes, hSep, hCover⟩ :=
    exists_coalescedPunctureCover_of_enclosures B hC hB ports H lo hi hlo hhi hfat hn hDis hLeft hRight
  let e : Fin pieces.card ≃ ↥pieces := (Fintype.equivFinOfCardEq (Fintype.card_coe pieces)).symm
  let box (j : Fin pieces.card) := tailPrismBox start height (e j).val
  refine ⟨⟨pieces.card, hCount, box, fun _ => 0, ?_, ?_, ?_⟩⟩
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · change start < start + (height : ℤ)
      exact lt_add_of_pos_right _ (by exact_mod_cast hheight)
    · change (M : ℤ) ∣ start + (height : ℤ) - start
      rw [add_sub_cancel_left]
      exact_mod_cast hM
    · intro k hk
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
      simpa [box, tailPrismBox] using hSizes (e j).val (e j).property k
  · intro j k hne
    have he : (e j).val ≠ (e k).val := fun h => hne (e.injective (Subtype.ext h))
    have hd := hSep (e j).property (e k).property he
    apply Finset.disjoint_left.mpr
    intro u hu hv
    change u ∈ (tailPrismBox start height (e j).val).finsetCells at hu
    change u ∈ (tailPrismBox start height (e k).val).finsetCells at hv
    rw [← tailPrismCells_box] at hu hv
    exact Finset.disjoint_left.mp hd ((mem_tailPrismCells _ _ _ _).mp hu).2.2
      ((mem_tailPrismCells _ _ _ _).mp hv).2.2
  · rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, box, ← tailPrismCells_box, mem_tailPrismCells]
    constructor
    · rintro ⟨j, hl, hr, hu⟩
      exact ⟨hl, hr, (e j).val, (e j).property, hu⟩
    · rintro ⟨hl, hr, T, hT, hu⟩
      obtain ⟨j, hj⟩ := e.surjective ⟨T, hT⟩
      refine ⟨j, hl, hr, ?_⟩
      simpa [hj] using hu

end ContinuousRectangleTilings
