import Theorems.RectangleTilingsPhaseProjectedStationaryDomain
import Theorems.RectangleTilingsProjectedRodExterior
import Theorems.RectangleTilingsSparseRegularEndpointCuts

/-! Projection of the actual stationary boxes through the active
transport direction preserves all lateral geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem projectedLatticeBox_phaseNormalClip_eq (B : HalfOpenLatticeBox 4) (i : Fin 4) (a b : ℤ) :
    projectedLatticeBox (phaseNormalClip B i a b) i = projectedLatticeBox B i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, phaseNormalClip, HalfOpenLatticeBox.axisSlab]

theorem HalfOpenLatticeBox.SeparatedBy.projected_of_common_normal
    {B C : HalfOpenLatticeBox 4} {i : Fin 4} {gap : ℤ} (h : B.SeparatedBy C gap)
    (hGap : 0 ≤ gap) (z : ℤ) (hB : B.lower i ≤ z ∧ z < B.upper i)
    (hC : C.lower i ≤ z ∧ z < C.upper i) :
    (projectedLatticeBox B i).SeparatedBy (projectedLatticeBox C i) gap := by
  obtain ⟨k, hk⟩ := h
  have hNe : k ≠ i := by
    intro hh
    subst k
    rcases hk with hk | hk <;> omega
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hNe
  exact ⟨j, hk⟩

theorem HalfOpenLatticeBox.SeparatedBy.projected_stationary_phase
    {B C : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : B.SeparatedBy C gap) (hGap : 0 ≤ gap)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (z : ℤ) (hB : B.lower axis ≤ z ∧ z < B.upper axis)
    (hC : C.lower axis ≤ z ∧ z < C.upper axis) :
    (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)).SeparatedBy
      (projectedLatticeBox (extrudedBox movie time height C) (movie.succAbove axis)) gap := by
  have hFull : (extrudedBox movie time height B).SeparatedBy (extrudedBox movie time height C) gap := by
    obtain ⟨j, hj⟩ := h
    exact ⟨movie.succAbove j, by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj⟩
  exact hFull.projected_of_common_normal hGap z
    (by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hB)
    (by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hC)

theorem projected_stationary_phase_geometry (A B : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (wide wall : ℤ)
    (hNest : B.IsNestedIn A) (hH : wide ≤ (height : ℤ))
    (hWidth : ∀ j ≠ axis, wide ≤ B.upper j - B.lower j)
    (hWalls : ∀ j ≠ axis,
      (B.lower j = A.lower j ∨ wall ≤ B.lower j - A.lower j) ∧
      (B.upper j = A.upper j ∨ wall ≤ A.upper j - B.upper j))
    (hNotSpan : ∀ j ≠ axis, A.lower j < B.lower j ∨ B.upper j < A.upper j) :
    let i := movie.succAbove axis
    let full := projectedLatticeBox (extrudedBox movie time height A) i
    let plate := projectedLatticeBox (extrudedBox movie time height B) i
    plate.IsNestedIn full ∧
    (∀ j, wide ≤ plate.upper j - plate.lower j) ∧
    (∀ j, (plate.lower j = full.lower j ∨ wall ≤ plate.lower j - full.lower j) ∧
      (plate.upper j = full.upper j ∨ wall ≤ full.upper j - plate.upper j)) ∧
    ProjectedRodExterior.NonspanningTwo full plate := by
  intro i full plate
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (Fin.succAbove_ne movie axis).symm
  have hMovie (j : Fin 3) (hj : i.succAbove j = movie) :
      full.lower j = time ∧ full.upper j = time + (height : ℤ) ∧
      plate.lower j = time ∧ plate.upper j = time + (height : ℤ) := by
    simp [full, plate, projectedLatticeBox, Fin.removeNth, hj, extrudedBox_normal_lower, extrudedBox_normal_upper]
  have hBase (j k : Fin 3) (hk : i.succAbove j = movie.succAbove k) :
      full.lower j = A.lower k ∧ full.upper j = A.upper k ∧
      plate.lower j = B.lower k ∧ plate.upper j = B.upper k := by
    simp [full, plate, projectedLatticeBox, Fin.removeNth, hk, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
  have hBaseNe (j k : Fin 3) (hk : i.succAbove j = movie.succAbove k) : k ≠ axis :=
    fun he => (Fin.succAbove_ne i j) (hk.trans (congrArg movie.succAbove he))
  have hData (j : Fin 3) :
      full.lower j ≤ plate.lower j ∧ plate.lower j ≤ plate.upper j ∧ plate.upper j ≤ full.upper j ∧
      wide ≤ plate.upper j - plate.lower j ∧
      (plate.lower j = full.lower j ∨ wall ≤ plate.lower j - full.lower j) ∧
      (plate.upper j = full.upper j ∨ wall ≤ full.upper j - plate.upper j) ∧
      (j ≠ m → full.lower j < plate.lower j ∨ plate.upper j < full.upper j) := by
    obtain he | ⟨k, hk⟩ := Fin.eq_self_or_eq_succAbove movie (i.succAbove j)
    · obtain ⟨hL, hU, hPL, hPU⟩ := hMovie j he
      rw [hL, hU, hPL, hPU, add_sub_cancel_left]
      refine ⟨le_rfl, by omega, le_rfl, hH, Or.inl rfl, Or.inl rfl, ?_⟩
      intro h
      exact (h (Fin.succAbove_right_injective (he.trans hm.symm))).elim
    · obtain ⟨hL, hU, hPL, hPU⟩ := hBase j k hk
      have hka := hBaseNe j k hk
      rw [hL, hU, hPL, hPU]
      exact ⟨(hNest k).1, (hNest k).2.1, (hNest k).2.2, hWidth k hka,
        (hWalls k hka).1, (hWalls k hka).2, fun _ => hNotSpan k hka⟩
  refine ⟨fun j => ⟨(hData j).1, (hData j).2.1, (hData j).2.2.1⟩,
    fun j => (hData j).2.2.2.1,
    fun j => ⟨(hData j).2.2.2.2.1, (hData j).2.2.2.2.2.1⟩, ?_⟩
  let u := m.succAbove (0 : Fin 2)
  let v := m.succAbove (1 : Fin 2)
  have hUV : u ≠ v := fun h => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h)
  exact ⟨u, v, hUV, (hData u).2.2.2.2.2.2 (Fin.succAbove_ne _ _),
    (hData v).2.2.2.2.2.2 (Fin.succAbove_ne _ _)⟩


theorem HasRegularEndpoints.projected_stationary_phase {A B : HalfOpenLatticeBox 3} {C : ℕ}
    (hC : 0 < C) (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ) (hHeight : C ≤ height)
    (hGrid : ∀ k ≠ axis,
      ∃ lo ≤ regularBoxWidth A k / C, ∃ hi ≤ regularBoxWidth A k / C,
        B.lower k = regularIntervalCut (A.lower k) (regularBoxWidth A k) C lo ∧
        B.upper k = regularIntervalCut (A.lower k) (regularBoxWidth A k) C hi) :
    HasRegularEndpoints
      (projectedLatticeBox (extrudedBox movie time height A) (movie.succAbove axis)) C
      (projectedLatticeBox (extrudedBox movie time height B) (movie.succAbove axis)) := by
  let i := movie.succAbove axis
  let A' := projectedLatticeBox (extrudedBox movie time height A) i
  let B' := projectedLatticeBox (extrudedBox movie time height B) i
  intro j
  change ∃ lo ≤ regularBoxWidth A' j / C, ∃ hi ≤ regularBoxWidth A' j / C,
    B'.lower j = regularIntervalCut (A'.lower j) (regularBoxWidth A' j) C lo ∧
      B'.upper j = regularIntervalCut (A'.lower j) (regularBoxWidth A' j) C hi
  obtain he | ⟨k,hk⟩ := Fin.eq_self_or_eq_succAbove movie (i.succAbove j)
  · have hAlt (X : HalfOpenLatticeBox 3) :
        (projectedLatticeBox (extrudedBox movie time height X) i).lower j = time ∧
        (projectedLatticeBox (extrudedBox movie time height X) i).upper j = time + (height : ℤ) := by
      simp [projectedLatticeBox, Fin.removeNth, he, extrudedBox_normal_lower, extrudedBox_normal_upper]
    have ha₁ : A'.lower j = time := (hAlt A).1
    have ha₂ : A'.upper j = time + (height : ℤ) := (hAlt A).2
    have hb₁ : B'.lower j = time := (hAlt B).1
    have hb₂ : B'.upper j = time + (height : ℤ) := (hAlt B).2
    have hw : regularBoxWidth A' j = height := by
      simp only [regularBoxWidth, ha₁, ha₂, add_sub_cancel_left, Int.toNat_natCast]
    rw [hw, ha₁, hb₁, hb₂]
    exact ⟨0, Nat.zero_le _, height / C, le_rfl, (regularIntervalCut_start _ _ _ hC hHeight).symm,
      (regularIntervalCut_end _ _ _).symm⟩
  · have hNe : k ≠ axis :=
      fun h => (Fin.succAbove_ne i j) (hk.trans (congrArg movie.succAbove h))
    have hAlt (X : HalfOpenLatticeBox 3) :
        (projectedLatticeBox (extrudedBox movie time height X) i).lower j = X.lower k ∧
        (projectedLatticeBox (extrudedBox movie time height X) i).upper j = X.upper k := by
      simp [projectedLatticeBox, Fin.removeNth, hk, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have ha₁ : A'.lower j = A.lower k := (hAlt A).1
    have ha₂ : A'.upper j = A.upper k := (hAlt A).2
    have hb₁ : B'.lower j = B.lower k := (hAlt B).1
    have hb₂ : B'.upper j = B.upper k := (hAlt B).2
    have hw : regularBoxWidth A' j = regularBoxWidth A k := by
      simp only [regularBoxWidth, ha₁, ha₂]
    rw [hw, ha₁, hb₁, hb₂]
    exact hGrid k hNe

end ContinuousRectangleTilings