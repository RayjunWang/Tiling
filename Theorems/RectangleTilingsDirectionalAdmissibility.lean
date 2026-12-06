import Theorems.RectangleTilingsDirectionalFillerInterface
import Theorems.RectangleTilingsReflections

/-! Weaken geometric thresholds and reflect literal directional holes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.axisReflection_involutive {d : ℕ} (axis : Fin d) (c : ℤ) :
    Function.Involutive (fun B : HalfOpenLatticeBox d => B.reflect axis c) := by
  intro B
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases h : j = axis
  all_goals first | subst j; simp [HalfOpenLatticeBox.reflect] | simp [HalfOpenLatticeBox.reflect, Function.update_of_ne h]

theorem HalfOpenLatticeBox.reflect_width_eq {d : ℕ} (B : HalfOpenLatticeBox d) (axis : Fin d) (c : ℤ) (j : Fin d) :
    (B.reflect axis c).upper j - (B.reflect axis c).lower j = B.upper j - B.lower j := by
  by_cases h : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    omega
  · simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne h]

theorem HalfOpenLatticeBox.IsNestedIn.axisReflect {d : ℕ} {A B : HalfOpenLatticeBox d}
    (h : A.IsNestedIn B) (axis : Fin d) (c : ℤ) :
    (A.reflect axis c).IsNestedIn (B.reflect axis c) := by
  intro j
  have hw := h j
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    omega
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hw

/-- The designated normal classification remains fixed under reflection. -/
theorem DirectionalHoleAdmissible.reflect {A B : HalfOpenLatticeBox 4} {movie : Fin 4}
    {M g₀ bound G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g₀ bound G kind) (axis : Fin 4) (c : ℤ) :
    DirectionalHoleAdmissible (A.reflect axis c) (B.reflect axis c) movie M g₀ bound G kind := by
  refine ⟨h.nested.axisReflect axis c, fun j => by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.minimum_width j,
    ?_, ?_⟩
  · cases kind with
    | bounded =>
      intro j
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j
    | movieLong =>
      intro j hj
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition j hj
    | baseRun j hj =>
      refine ⟨by rw [HalfOpenLatticeBox.reflect_width_eq]; exact h.side_condition.1, ?_⟩
      intro k hk
      rw [HalfOpenLatticeBox.reflect_width_eq]
      exact h.side_condition.2 k hk
  · intro j
    have hb := h.boundary_gaps j
    by_cases he : j = axis
    · subst j
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      exact ⟨hb.2.imp (fun hh => by omega) (fun hh => by omega),
        hb.1.imp (fun hh => by omega) (fun hh => by omega)⟩
    · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hb

/-- Lowering the minimum and separation thresholds, or increasing the
bounded side catalogue, keeps the same physical box admissible. -/
theorem DirectionalHoleAdmissible.weaken {A B : HalfOpenLatticeBox 4} {movie : Fin 4}
    {M g₀ bound G g₁ bound₁ G₁ : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g₀ bound G kind)
    (hMin : g₁ ≤ g₀) (hBound : bound ≤ bound₁) (hGap : G₁ ≤ G) :
    DirectionalHoleAdmissible A B movie M g₁ bound₁ G₁ kind := by
  refine ⟨h.nested, fun j => (Int.ofNat_le.mpr hMin).trans (h.minimum_width j), ?_, ?_⟩
  · have hb : (bound : ℤ) ≤ (bound₁ : ℤ) := Int.ofNat_le.mpr hBound
    cases kind with
    | bounded => exact fun j => (h.side_condition j).trans hb
    | movieLong => exact fun j hj => (h.side_condition j hj).trans hb
    | baseRun => exact ⟨h.side_condition.1, fun j hj => (h.side_condition.2 j hj).trans hb⟩
  · intro j
    have hm : kind.requiredGap g₁ G₁ j ≤ kind.requiredGap g₀ G j := by
      simp only [DirectionalHoleKind.requiredGap.eq_def]
      split
      · exact hMin
      · cases kind with
        | bounded => exact hGap
        | movieLong => exact hGap
        | baseRun normal _ =>
          change (if j = normal then g₁ else G₁) ≤ (if j = normal then g₀ else G)
          split_ifs <;> assumption
    exact ⟨(h.boundary_gaps j).1.imp id (fun hh => (Int.ofNat_le.mpr hm).trans hh),
      (h.boundary_gaps j).2.imp id (fun hh => (Int.ofNat_le.mpr hm).trans hh)⟩

end ContinuousRectangleTilings
