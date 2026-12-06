import Theorems.RectangleTilingsCompressedHeterogeneousCap

/-! A finite cut atlas built directly from all literal pieces of the cap. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Include every endpoint of the regular cells, native path and input
cells, their two interface boxes, and the actual array holes. The
number of levels depends only on the number of pieces. -/
theorem exists_heterogeneousCapCuts {κ τ : Type} [Fintype κ] [Fintype τ]
    {nativeFat regularFat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart regularFat region) {input path : κ → Finset (Site 3)}
    (C : ∀ i, ExteriorFatChart nativeFat (path i)) (first : ∀ i, Fin (C i).count)
    (F : ∀ i, CohortInputBoxChart nativeFat (input i) ((C i).cell (first i)))
    (R S : κ → HalfOpenLatticeBox 3) (oldCount : τ → ℕ)
    (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3)
    (N arrayCount : ℕ) (hA : A.count ≤ N) (hC : ∀ i, (C i).count ≤ 7)
    (hOld : ∀ t, oldCount t ≤ arrayCount) :
    ∃ levels : Fin 3 → Finset ℤ,
      (∀ j, (levels j).card ≤ 2 * (N + 11 * Fintype.card κ + Fintype.card τ * arrayCount)) ∧
      (∀ v, UsesCuts levels (A.cell v)) ∧
      (∀ i v, UsesCuts levels ((C i).cell v)) ∧
      (∀ i v, UsesCuts levels ((F i).box v)) ∧
      (∀ i, UsesCuts levels (R i) ∧ UsesCuts levels (S i)) ∧
      ∀ t p, UsesCuts levels (old t p) := by
  classical
  let Base := Fin A.count
  let Path := Σ i, Fin (C i).count
  let Input := Σ i, Fin (F i).count
  let Old := Σ t, Fin (oldCount t)
  let Piece := Base ⊕ (Path ⊕ (Input ⊕ (κ ⊕ (κ ⊕ Old))))
  let box : Piece → HalfOpenLatticeBox 3 :=
    Sum.elim A.cell (Sum.elim (fun p : Path => (C p.1).cell p.2)
      (Sum.elim (fun p : Input => (F p.1).box p.2) (Sum.elim R (Sum.elim S (fun p : Old => old p.1 p.2)))))
  let levels (j : Fin 3) := (Finset.univ : Finset Piece).biUnion fun p => {(box p).lower j, (box p).upper j}
  have hUses (p : Piece) : UsesCuts levels (box p) := by
    intro j
    constructor <;> exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by simp⟩
  have hPath : Fintype.card Path ≤ Fintype.card κ * 7 := by
    change Fintype.card (Σ i, Fin (C i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => hC i))
  have hInput : Fintype.card Input ≤ Fintype.card κ * 2 := by
    change Fintype.card (Σ i, Fin (F i).count) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => (F i).count_le))
  have hOldCard : Fintype.card Old ≤ Fintype.card τ * arrayCount := by
    change Fintype.card (Σ t, Fin (oldCount t)) ≤ _
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset τ)) (fun t _ => hOld t))
  have hPieces : Fintype.card Piece ≤ N + 11 * Fintype.card κ + Fintype.card τ * arrayCount := by
    simp only [Piece, Fintype.card_sum, Base, Fintype.card_fin]
    omega
  refine ⟨levels, ?_, fun v => hUses (.inl v), fun i v => hUses (.inr (.inl ⟨i, v⟩)),
    fun i v => hUses (.inr (.inr (.inl ⟨i, v⟩))), fun i =>
      ⟨hUses (.inr (.inr (.inr (.inl i)))), hUses (.inr (.inr (.inr (.inr (.inl i)))))⟩,
    fun t p => hUses (.inr (.inr (.inr (.inr (.inr ⟨t, p⟩)))))⟩
  intro j
  calc
    _ ≤ ∑ p : Piece, ({(box p).lower j, (box p).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Piece, 2 := Finset.sum_le_sum (fun p _ => Finset.card_insert_le _ _)
    _ = 2 * Fintype.card Piece := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hPieces

end ContinuousRectangleTilings
