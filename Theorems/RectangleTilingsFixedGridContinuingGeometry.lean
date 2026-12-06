import Theorems.RectangleTilingsContinuingBeforeSpine

/-! The actual fixed-grid enclosure already has the target solver's
required lateral widths and literal wall margins. The raw long axis
is unrestricted and is never treated as a bounded terminal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem wallTrimmedGridCuts_wall_margins (lo hi phase x : ℤ) (fine : ℕ)
    (hSpan : (fine : ℤ) ≤ hi - lo) (hx : x ∈ wallTrimmedGridCuts lo hi phase fine) :
    (x = lo ∨ (fine : ℤ) ≤ x - lo) ∧ (x = hi ∨ (fine : ℤ) ≤ hi - x) := by
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨Or.inl rfl, Or.inr hSpan⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨Or.inr hSpan, Or.inl rfl⟩
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

theorem fixedGridContinuing_targetGeometry {ι : Type}
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (raw E : ι → HalfOpenLatticeBox 3)
    (axis : Fin 3) (phase : Site 3) (fine C : ℕ)
    (hFine : 0 < fine) (hFloor : 4 * C ≤ fine)
    (hSpan : ∀ j ≠ axis, (fine : ℤ) ≤ A.upper j - A.lower j)
    (hRaw : ∀ p ∈ I, ∀ j ≠ axis, (raw p).lower j < (raw p).upper j)
    (hNest : ∀ p ∈ I, (raw p).IsNestedIn (E p) ∧ (E p).IsNestedIn A)
    (hGrid : ∀ p ∈ I, ∀ j ≠ axis,
      (E p).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (E p).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (phase j) fine ∧
      (A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) :
    ∀ p ∈ I, (E p).IsNestedIn A ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ axis, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j) := by
  have hFloorZ : 4 * (C : ℤ) ≤ fine := by exact_mod_cast hFloor
  intro p hp
  refine ⟨(hNest p hp).2, ?_, ?_, fun j hj => (hGrid p hp j hj).2.2⟩
  · intro j hj
    have hRawAt := hRaw p hp j hj
    have hInner := (hNest p hp).1 j
    have hPos : (E p).lower j < (E p).upper j := hInner.1.trans_lt (hRawAt.trans_le hInner.2.2)
    have hw := wallTrimmedGridCuts_gap (A.lower j) (A.upper j) (phase j) fine (hSpan j hj)
      ((E p).lower j) ((E p).upper j) (hGrid p hp j hj).1 (hGrid p hp j hj).2.1 hPos
    have hn := Int.natCast_nonneg C
    omega
  · intro j hj
    have hl := (wallTrimmedGridCuts_wall_margins (A.lower j) (A.upper j) (phase j) ((E p).lower j)
      fine (hSpan j hj) (hGrid p hp j hj).1).1
    have hu := (wallTrimmedGridCuts_wall_margins (A.lower j) (A.upper j) (phase j) ((E p).upper j)
      fine (hSpan j hj) (hGrid p hp j hj).2.1).2
    exact ⟨hl.imp id hFloorZ.trans, hu.imp id hFloorZ.trans⟩

end ContinuousRectangleTilings
