import Theorems.RectangleTilingsNativeForeignClearance

/-! Keep full foreign carriers in placement and remove only their literal central movie clips. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

theorem phaseNormalClip_endpoint_bounds {d : ℕ} (R : HalfOpenLatticeBox d) (axis : Fin d) (lo hi : ℤ) :
    ∀ j, R.lower j ≤ (phaseNormalClip R axis lo hi).lower j ∧
      (phaseNormalClip R axis lo hi).upper j ≤ R.upper j := by
  intro j
  by_cases hj : j = axis
  · subst j
    simp only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact ⟨le_max_right _ _, min_le_right _ _⟩
  · simp only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact ⟨le_rfl, le_rfl⟩

theorem phaseNormalClip_full_normal {d : ℕ} (B R : HalfOpenLatticeBox d) (axis : Fin d) (lo hi : ℤ)
    (hFull : R.lower axis = B.lower axis ∧ R.upper axis = B.upper axis)
    (hLo : B.lower axis ≤ lo) (hHi : hi ≤ B.upper axis) :
    (phaseNormalClip R axis lo hi).lower axis = lo ∧ (phaseNormalClip R axis lo hi).upper axis = hi := by
  simp only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_self, hFull.1, hFull.2,
    max_eq_left hLo, min_eq_left hHi, and_self]

theorem phaseNormalClip_full_nested {d : ℕ} (B R : HalfOpenLatticeBox d) (axis : Fin d) (lo hi : ℤ)
    (hNest : R.IsNestedIn B) (hFull : R.lower axis = B.lower axis ∧ R.upper axis = B.upper axis)
    (hLo : B.lower axis ≤ lo) (hHi : hi ≤ B.upper axis) (hOrder : lo ≤ hi) :
    (phaseNormalClip R axis lo hi).IsNestedIn (B.axisSlab axis lo hi) := by
  have hNormal := phaseNormalClip_full_normal B R axis lo hi hFull hLo hHi
  intro j
  by_cases hj : j = axis
  · subst j
    simp only [hNormal.1, hNormal.2, HalfOpenLatticeBox.axisSlab, Function.update_self]
    exact ⟨le_rfl, hOrder, le_rfl⟩
  · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hNest j

theorem ProjectedRodExterior.NonspanningTwo.clip_full_movie {B R : HalfOpenLatticeBox 3}
    (hNS : ProjectedRodExterior.NonspanningTwo B R) (axis : Fin 3) (lo hi : ℤ)
    (hFull : R.lower axis = B.lower axis ∧ R.upper axis = B.upper axis) :
    ProjectedRodExterior.NonspanningTwo (B.axisSlab axis lo hi) (phaseNormalClip R axis lo hi) := by
  obtain ⟨j, k, hjk, hJ, hK⟩ := hNS
  have hj : j ≠ axis := by
    intro he
    subst j
    rcases hJ with hh | hh <;> omega
  have hk : k ≠ axis := by
    intro he
    subst k
    rcases hK with hh | hh <;> omega
  refine ⟨j, k, hjk, ?_, ?_⟩
  · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hJ
  · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk] using hK

theorem HalfOpenLatticeBox.SeparatedBy.clip_both_movie {d : ℕ} {R S : HalfOpenLatticeBox d} {gap : ℤ}
    (h : R.SeparatedBy S gap) (axis : Fin d) (lo hi : ℤ) :
    (phaseNormalClip R axis lo hi).SeparatedBy (phaseNormalClip S axis lo hi) gap :=
  ((h.mono_endpoints (phaseNormalClip_endpoint_bounds R axis lo hi)).symm.mono_endpoints
    (phaseNormalClip_endpoint_bounds S axis lo hi)).symm

theorem phaseNormalClip_full_min_width {d : ℕ} (B R : HalfOpenLatticeBox d) (axis : Fin d) (lo hi C : ℤ)
    (hFull : R.lower axis = B.lower axis ∧ R.upper axis = B.upper axis)
    (hLo : B.lower axis ≤ lo) (hHi : hi ≤ B.upper axis)
    (hWidth : ∀ j, C ≤ R.upper j - R.lower j) (hCentral : C ≤ hi - lo) :
    ∀ j, C ≤ (phaseNormalClip R axis lo hi).upper j - (phaseNormalClip R axis lo hi).lower j := by
  have hNormal := phaseNormalClip_full_normal B R axis lo hi hFull hLo hHi
  intro j
  by_cases hj : j = axis
  · subst j
    rw [hNormal.1, hNormal.2]
    exact hCentral
  · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j

theorem phaseNormalClip_full_wall_margins {d : ℕ} (B R : HalfOpenLatticeBox d) (axis : Fin d) (lo hi gap : ℤ)
    (hFull : R.lower axis = B.lower axis ∧ R.upper axis = B.upper axis)
    (hLo : B.lower axis ≤ lo) (hHi : hi ≤ B.upper axis)
    (hLower : ∀ j, R.lower j = B.lower j ∨ gap ≤ R.lower j - B.lower j)
    (hUpper : ∀ j, R.upper j = B.upper j ∨ gap ≤ B.upper j - R.upper j) :
    (∀ j, (phaseNormalClip R axis lo hi).lower j = (B.axisSlab axis lo hi).lower j ∨
      gap ≤ (phaseNormalClip R axis lo hi).lower j - (B.axisSlab axis lo hi).lower j) ∧
    (∀ j, (phaseNormalClip R axis lo hi).upper j = (B.axisSlab axis lo hi).upper j ∨
      gap ≤ (B.axisSlab axis lo hi).upper j - (phaseNormalClip R axis lo hi).upper j) := by
  have hNormal := phaseNormalClip_full_normal B R axis lo hi hFull hLo hHi
  constructor
  · intro j
    by_cases hj : j = axis
    · subst j
      exact Or.inl (by simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hNormal.1)
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hLower j
  · intro j
    by_cases hj : j = axis
    · subst j
      exact Or.inl (by simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using hNormal.2)
    · simpa only [phaseNormalClip, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hUpper j

theorem central_obstacle_clip_readback {d : ℕ} {ι : Type} (B : HalfOpenLatticeBox d)
    (axis : Fin d) (lo hi : ℤ) (native : Finset (Site d)) (I : Finset ι) (R : ι → HalfOpenLatticeBox d) :
    (B.axisSlab axis lo hi).finsetCells \ (native ∪ I.biUnion (fun r => (phaseNormalClip (R r) axis lo hi).finsetCells)) =
      (B.axisSlab axis lo hi).finsetCells \ (native ∪ I.biUnion (fun r => (R r).finsetCells)) := by
  classical
  rw [phaseNormalClip_biUnion]
  ext u
  constructor
  · intro hu
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hu
    have hNormal := (B.mem_axisSlab_finsetCells axis lo hi u).mp hb
    apply Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hn (Finset.mem_union_left _ hh)
    · exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hNormal.1, hNormal.2.1⟩))
  · intro hu
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hu
    apply Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hh
    rcases Finset.mem_union.mp hh with hh | hh
    · exact hn (Finset.mem_union_left _ hh)
    · exact hn (Finset.mem_union_right _ (Finset.mem_filter.mp hh).1)

end ContinuousRectangleTilings
