import Theorems.RectangleTilingsChartAuxiliaryCover

/-! Build the finite compression atlas from a real chart and its marked holes. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.exists_markedCutAtlas {region : Finset (Site 3)} {fat : ℤ}
    (A : ExteriorFatChart fat region) (n : Fin A.count → ℕ)
    (H : ∀ v, Fin (n v) → HalfOpenLatticeBox 3) (N K : ℕ)
    (hN : A.count ≤ N) (hK : ∀ v, n v ≤ K) :
    ∃ cuts : Fin 3 → Finset ℤ,
      (∀ j, (cuts j).card ≤ 2 * (N + N * K)) ∧
      (∀ v, UsesCuts cuts (A.cell v)) ∧
      (∀ v p, UsesCuts cuts (H v p)) := by
  classical
  let index := Fin A.count ⊕ (Σ v : Fin A.count, Fin (n v))
  let box : index → HalfOpenLatticeBox 3 := Sum.elim A.cell (fun p => H p.1 p.2)
  let left (j : Fin 3) (i : index) := (box i).lower j
  let right (j : Fin 3) (i : index) := (box i).upper j
  let cuts (j : Fin 3) := Finset.univ.image (left j) ∪ Finset.univ.image (right j)
  have hInventory : Fintype.card (Σ v : Fin A.count, Fin (n v)) ≤ N * K := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin A.count, K := Finset.sum_le_sum (fun v _ => by simpa only [Fintype.card_fin] using hK v)
      _ = A.count * K := by simp
      _ ≤ N * K := Nat.mul_le_mul_right K hN
  have hIndex : Fintype.card index ≤ N + N * K := by
    change Fintype.card (Fin A.count ⊕ (Σ v : Fin A.count, Fin (n v))) ≤ N + N * K
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add hN hInventory
  have hCard (j : Fin 3) : (cuts j).card ≤ 2 * (N + N * K) := by
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_image_le.trans (by simpa using hIndex))
        (Finset.card_image_le.trans (by simpa using hIndex))).trans (by omega))
  have hCut (i : index) : UsesCuts cuts (box i) := by
    intro j
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (left j) (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem (right j) (Finset.mem_univ i))⟩
  exact ⟨cuts, hCard, fun v => hCut (.inl v), fun v p => hCut (.inr ⟨v, p⟩)⟩

end ContinuousRectangleTilings

