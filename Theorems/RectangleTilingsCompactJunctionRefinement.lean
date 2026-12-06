import Theorems.RectangleTilingsSparsePaletteSeparation

/-!
# Junction refinement with a proved compact inverse collar

In a missed-cut direction choose the nearer atomic boundary. The opposite
boundary is then far enough for every fixed collar. In a crossed direction
regulated separation keeps every other plane far from the whole compact
interval. This prevents a guarded compact inverse from introducing an
unrecorded actual cut.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem finiteEndpointAtom_nearest_boundary_isolates
    (levels : Finset ℤ) (lo hi lower upper : ℤ) (gap width collar : ℕ)
    (hatom : FiniteEndpointAtom levels lo hi)
    (hspan : (gap : ℤ) < hi - lo)
    (hnested : lo ≤ lower ∧ lower ≤ upper ∧ upper ≤ hi)
    (hwidth : upper - lower ≤ (width : ℤ)) (hbudget : 2 * collar + width ≤ gap)
    (hsep : ∀ a ∈ levels, ∀ b ∈ levels, a ≠ b → (gap : ℤ) < |a - b|) :
    ∃ junction ∈ levels, (junction = lo ∨ junction = hi) ∧
      ∀ level ∈ levels, level ≠ junction →
        level + (collar : ℤ) ≤ lower ∨ upper + (collar : ℤ) ≤ level := by
  have hb : 2 * (collar : ℤ) + (width : ℤ) ≤ gap := by exact_mod_cast hbudget
  have hc : (0 : ℤ) ≤ collar := Nat.cast_nonneg _
  have hw : (0 : ℤ) ≤ width := Nat.cast_nonneg _
  by_cases hnear : lower - lo ≤ hi - upper
  · refine ⟨lo, hatom.lower_mem, Or.inl rfl, ?_⟩
    intro level hlevel hne
    have hout := hatom.no_interior level hlevel
    by_cases hside : level ≤ lo
    · left
      have hs := hsep level hlevel lo hatom.lower_mem hne
      rw [abs_of_nonpos (sub_nonpos.mpr hside)] at hs
      omega
    · right
      have hfar : (collar : ℤ) ≤ hi - upper := by omega
      omega
  · refine ⟨hi, hatom.upper_mem, Or.inr rfl, ?_⟩
    intro level hlevel hne
    have hout := hatom.no_interior level hlevel
    by_cases hside : hi ≤ level
    · right
      have hs := hsep level hlevel hi hatom.upper_mem hne
      rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hs
      omega
    · left
      have hfar : (collar : ℤ) ≤ lower - lo := by omega
      omega

theorem crossed_endpoint_isolates_other_levels
    (levels : Finset ℤ) (lower upper junction : ℤ) (gap width collar : ℕ)
    (hjunction : junction ∈ levels) (hcross : lower < junction ∧ junction < upper)
    (hwidth : upper - lower ≤ (width : ℤ)) (hbudget : 2 * collar + width ≤ gap)
    (hsep : ∀ a ∈ levels, ∀ b ∈ levels, a ≠ b → (gap : ℤ) < |a - b|) :
    ∀ level ∈ levels, level ≠ junction →
      level + (collar : ℤ) ≤ lower ∨ upper + (collar : ℤ) ≤ level := by
  intro level hl hn
  have hs := hsep level hl junction hjunction hn
  have hb : 2 * (collar : ℤ) + (width : ℤ) ≤ gap := by exact_mod_cast hbudget
  have hc : (0 : ℤ) ≤ collar := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hs
    exact Or.inl (by omega)
  · rw [abs_of_pos (sub_pos.mpr h)] at hs
    exact Or.inr (by omega)

/-- Every real coordinate gets an actual cut plane. Missed coordinates
choose a boundary of their atom; their untouched opposite boundary lies
beyond the reserved finite collar. -/
theorem exists_actualCompactJunction {nearFactor gap width collar : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ (width : ℤ))
    (hnear : 6 ≤ nearFactor) (hbudget : 2 * collar + width ≤ gap) :
    ∃ junction : Site 4,
      (∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i) ∧
      (∀ i, ((B.translate (-junction)).CrossesZero i ↔ i ∈ actualCoreCuts F x B)) ∧
      (∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i → level ≠ junction i →
        level + (collar : ℤ) ≤ B.lower i ∨ B.upper i + (collar : ℤ) ≤ level) := by
  have hex (i : Fin 4) : ∃ junction : ℤ,
      junction ∈ actualEndpointLevels F x 3 B.lower i ∧
      ((B.lower i < junction ∧ junction < B.upper i) ↔ i ∈ actualCoreCuts F x B) ∧
      ∀ level ∈ actualEndpointLevels F x 3 B.lower i, level ≠ junction →
        level + (collar : ℤ) ≤ B.lower i ∨ B.upper i + (collar : ℤ) ≤ level := by
    have hsep : ∀ a ∈ actualEndpointLevels F x 3 B.lower i,
        ∀ b ∈ actualEndpointLevels F x 3 B.lower i, a ≠ b → (gap : ℤ) < |a - b| := by
      intro a ha b hb hn
      exact actualEndpointLevels_separated F x 3 B.lower hnear i ha hb hn
    by_cases hc : i ∈ actualCoreCuts F x B
    · obtain ⟨junction, hj, hcross⟩ := (Finset.mem_filter.mp hc).2
      exact ⟨junction, hj, iff_of_true hcross hc,
        crossed_endpoint_isolates_other_levels _ _ _ junction gap width collar hj hcross (hwidth i) hbudget hsep⟩
    · obtain ⟨lo, hi, hatom, hlo, hlp, hph, hhi⟩ := exists_actualEndpointAtom F x 3 B.lower i
      have hUpper : B.upper i ≤ hi := by
        by_contra hbad
        apply hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hatom.upper_mem, hph, by omega⟩
      obtain ⟨junction, hj, hedge, hforeign⟩ := finiteEndpointAtom_nearest_boundary_isolates
        _ lo hi (B.lower i) (B.upper i) gap width collar hatom
        (hatom.width_gt_gap F x 3 B.lower hnear i) ⟨hlp, (hB i).le, hUpper⟩ (hwidth i) hbudget hsep
      refine ⟨junction, hj, ?_, hforeign⟩
      constructor
      · intro hcross
        exact False.elim (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, junction, hj, hcross⟩))
      · exact fun h => False.elim (hc h)
  choose junction hlevel hcuts hforeign using hex
  refine ⟨junction, hlevel, ?_, hforeign⟩
  intro i
  simp only [HalfOpenLatticeBox.CrossesZero, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
  exact (show (-junction i + B.lower i < 0 ∧ 0 < -junction i + B.upper i) ↔
    (B.lower i < junction i ∧ junction i < B.upper i) by constructor <;> intro h <;> constructor <;> omega).trans (hcuts i)

/-- A collar-bounded inverse component inherits all actual endpoint gaps:
the selected junction uses its exact stretched-grid padding, and every
other plane is excluded by the proved outer collar. -/
theorem compactComponent_avoids_foreign_levels (levels : Finset ℤ)
    (source component : HalfOpenLatticeBox 4) (junction : Site 4) (i : Fin 4)
    (collar padding : ℕ)
    (hforeign : ∀ level ∈ levels, level ≠ junction i →
      level + ((collar + padding : ℕ) : ℤ) ≤ source.lower i ∨
        source.upper i + ((collar + padding : ℕ) : ℤ) ≤ level)
    (hn : source.lower i - (collar : ℤ) ≤ component.lower i ∧
      component.lower i ≤ component.upper i ∧ component.upper i ≤ source.upper i + (collar : ℤ))
    (hselected : (component.lower i ≠ junction i → (padding : ℤ) ≤ |component.lower i - junction i|) ∧
      (component.upper i ≠ junction i → (padding : ℤ) ≤ |component.upper i - junction i|)) :
    ∀ level ∈ levels,
      (component.lower i = level ∨ (padding : ℤ) ≤ |component.lower i - level|) ∧
      (component.upper i = level ∨ (padding : ℤ) ≤ |component.upper i - level|) := by
  intro level hl
  by_cases he : level = junction i
  · subst level
    exact ⟨by by_cases h : component.lower i = junction i; exact Or.inl h; exact Or.inr (hselected.1 h),
      by by_cases h : component.upper i = junction i; exact Or.inl h; exact Or.inr (hselected.2 h)⟩
  · have hf := hforeign level hl he
    simp only [Nat.cast_add] at hf
    have hp : (0 : ℤ) ≤ padding := Nat.cast_nonneg _
    constructor <;> right
    · rcases hf with hf | hf
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    · rcases hf with hf | hf
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega

end ContinuousRectangleTilings
