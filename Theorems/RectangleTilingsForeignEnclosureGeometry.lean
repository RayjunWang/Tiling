import Theorems.RectangleTilingsControlledRegularEnclosures
import Theorems.RectangleTilingsProjectedRodExterior

/-! Boundary and nonspanning geometry retained by regular foreign enclosures. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem regularBoxEnclosure_nested_of_ordered {d C : ℕ} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (lo hi : Fin d → ℕ)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hlo : ∀ j, lo j ≤ regularBoxWidth B j / C)
    (hhi : ∀ j, hi j ≤ regularBoxWidth B j / C)
    (hOrder : ∀ j, (regularBoxEnclosure B C lo hi).lower j ≤ (regularBoxEnclosure B C lo hi).upper j) :
    (regularBoxEnclosure B C lo hi).IsNestedIn B := by
  intro j
  have hm := (regularIntervalCut_strictMonoOn (B.lower j) (regularBoxWidth B j) C hC).monotoneOn
  have hl := hm (Nat.zero_le _) (hlo j) (Nat.zero_le (lo j))
  have hu := hm (hhi j) (le_refl (regularBoxWidth B j / C)) (hhi j)
  rw [regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB j)] at hl
  rw [regularIntervalCut_end, regularBoxWidth_cast B C hB j] at hu
  exact ⟨hl, hOrder j, by change regularIntervalCut _ _ _ _ ≤ B.upper j; omega⟩

theorem controlled_enclosure_nonspanning_two (B R E : HalfOpenLatticeBox 3) (C : ℤ) (hC : 0 < C)
    (hBounds : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * C ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * C ≤ B.upper j - R.upper j)
    (hInnerLower : ∀ j, R.lower j = B.lower j ∨ C ≤ R.lower j - E.lower j)
    (hInnerUpper : ∀ j, R.upper j = B.upper j ∨ C ≤ E.upper j - R.upper j)
    (hNonspan : ProjectedRodExterior.NonspanningTwo B R) :
    ProjectedRodExterior.NonspanningTwo B E ∧ ProjectedRodExterior.NonspanningTwo E R := by
  have one (j : Fin 3) (h : B.lower j < R.lower j ∨ R.upper j < B.upper j) :
      (B.lower j < E.lower j ∨ E.upper j < B.upper j) ∧
      (E.lower j < R.lower j ∨ R.upper j < E.upper j) := by
    have hb := hBounds j
    rcases h with h | h
    · have hRaw : 4 * C ≤ R.lower j - B.lower j := (hLower j).resolve_left (by omega)
      have hLocal : C ≤ R.lower j - E.lower j := (hInnerLower j).resolve_left (by omega)
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · have hRaw : 4 * C ≤ B.upper j - R.upper j := (hUpper j).resolve_left (by omega)
      have hLocal : C ≤ E.upper j - R.upper j := (hInnerUpper j).resolve_left (by omega)
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨j, k, hjk, hj, hk⟩ := hNonspan
  exact ⟨⟨j, k, hjk, (one j hj).1, (one k hk).1⟩,
    ⟨j, k, hjk, (one j hj).2, (one k hk).2⟩⟩

theorem controlled_enclosure_free_face (B R E : HalfOpenLatticeBox 3) (C : ℤ) (hC : 0 < C)
    (hBounds : ∀ j, E.upper j - R.upper j ≤ 3 * C ∧ R.lower j - E.lower j ≤ 3 * C)
    (hLower : ∀ j, R.lower j = B.lower j ∨ 4 * C ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ 4 * C ≤ B.upper j - R.upper j)
    (hInnerLower : ∀ j, R.lower j = B.lower j ∨ C ≤ R.lower j - E.lower j)
    (hInnerUpper : ∀ j, R.upper j = B.upper j ∨ C ≤ E.upper j - R.upper j)
    (hNonspan : ProjectedRodExterior.NonspanningTwo B R) :
    ∃ axis : Fin 3, ∃ reflected : Bool, if reflected then
      B.lower axis < E.lower axis ∧ E.lower axis < R.lower axis else
      R.upper axis < E.upper axis ∧ E.upper axis < B.upper axis := by
  obtain ⟨j, _, _, hj, _⟩ := hNonspan
  have hb := hBounds j
  rcases hj with h | h
  · have hr := (hLower j).resolve_left (by omega)
    have hl := (hInnerLower j).resolve_left (by omega)
    exact ⟨j, true, by constructor <;> omega⟩
  · have hr := (hUpper j).resolve_left (by omega)
    have hu := (hInnerUpper j).resolve_left (by omega)
    exact ⟨j, false, by constructor <;> omega⟩

end ContinuousRectangleTilings
