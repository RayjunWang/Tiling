import Theorems.RectangleTilingsCapFaceBaselines
import Theorems.RectangleTilingsLaneSeparation

/-! The cyclic extensions of a native cap collar separate differently
oriented outlets using only one late-wide transverse coordinate per face. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.StationaryColumnCollar

theorem facePatch_inner_of_other (outer inner : HalfOpenLatticeBox 3) (selected : Fin 3 → Bool)
    (f : Fin 3 × Bool) (j : Fin 3) (hNormal : j ≠ f.1) (hHelper : j ≠ nextAxis f.1) :
    (facePatch outer inner selected f).lower j = inner.lower j ∧
    (facePatch outer inner selected f).upper j = inner.upper j := by
  simp [facePatch, HalfOpenLatticeBox.axisSlab, annularGridCell, faceCode, annularGridInterval,
    Function.update_of_ne hNormal, Function.update_of_ne hHelper]

private theorem nextAxis_third_of_eq (i j : Fin 3) (h : nextAxis i = j) : nextAxis j ≠ i := by
  subst j
  fin_cases i <;> decide

private theorem nextAxis_of_distinct (i j : Fin 3) (h : i ≠ j) : nextAxis i = j ∨ nextAxis j = i := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

/-- Only the deeply inset helper side is used here. The other transverse
side can be the original bounded-width physical interval. -/
theorem faceSources_separatedBy_of_orientation {ι : Type} (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (face : ι → Fin 3 × Bool) (source : ι → HalfOpenLatticeBox 3)
    (late : ℤ)
    (hNest : ∀ p, (source p).IsNestedIn (facePatch outer inner selected (face p)))
    (hFar : ∀ p, let j := nextAxis (face p).1
      (source p).upper j + late ≤ inner.lower j ∨ inner.upper j + late ≤ (source p).lower j)
    (hEqualNormal : ∀ p q, p ≠ q → (face p).1 = (face q).1 →
      let j := nextAxis (face p).1
      (source p).upper j + late ≤ (source q).lower j ∨ (source q).upper j + late ≤ (source p).lower j) :
    Pairwise fun p q => (source p).SeparatedBy (source q) late := by
  have ordered (p q : ι) (h : nextAxis (face p).1 = (face q).1) : (source p).SeparatedBy (source q) late := by
    let j := nextAxis (face q).1
    have hj : j ≠ (face p).1 := nextAxis_third_of_eq _ _ h
    have hJ : j ≠ nextAxis (face p).1 := by rw [h]; exact nextAxis_ne _
    obtain ⟨hl, hu⟩ := facePatch_inner_of_other outer inner selected (face p) j hj hJ
    have hBetween := hNest p j
    rw [hl, hu] at hBetween
    refine ⟨j, ?_⟩
    rcases hFar q with hq | hq
    · exact Or.inr (hq.trans hBetween.1)
    · change inner.upper j + late ≤ (source q).lower j at hq
      exact Or.inl (by omega)
  intro p q hn
  by_cases he : (face p).1 = (face q).1
  · exact ⟨nextAxis (face p).1, hEqualNormal p q hn he⟩
  · rcases nextAxis_of_distinct _ _ he with h | h
    · exact ordered p q h
    · obtain ⟨j, hj⟩ := ordered q p h
      exact ⟨j, hj.symm⟩

end ContinuousRectangleTilings.StationaryColumnCollar
