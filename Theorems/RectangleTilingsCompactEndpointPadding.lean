import Theorems.RectangleTilingsCoherentPositivePaletteSelection

/-!
# Genuine compact endpoint padding from merging and incidence refinement

Unmarked grid boundary faces avoid every coarse endpoint whose witness is
in the marking neighborhood. In a variable aligned direction the incidence
profile excludes every chart endpoint from the entire assembled interval.
The bounded core therefore inherits padding at both old endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- Projection of an actual coarse site onto one of its own faces supplies
a physical marking witness, even when the two boxes do not intersect. -/
theorem actual_unmarked_grid_plane_far {d nearFactor gap A C reach margin meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (u anchor : Site d) (i : Fin d)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound)
    (hanchor : CoordinateDistLE (C * F.scale) (periodicGridAnchor R phase u) anchor)
    (hreach : (A + C) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i)
    {level : ℤ} (hlevel : level ∈ actualEndpointLevels F x A anchor i) :
    (margin : ℤ) < |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| := by
  by_contra hclose
  have hc : |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| ≤ (margin : ℤ) := by omega
  obtain ⟨B, hB, he⟩ := (mem_actualEndpointLevels F x A anchor i level).mp hlevel
  obtain ⟨s, hs, hsa⟩ := nearbyAssignedBoxes_site_witness F x A anchor hB
  have hsnear : CoordinateDistLE reach s (periodicGridAnchor R phase u) :=
    (hsa.triangle hanchor.symm).mono (by nlinarith)
  have hBoxPos := (F.boxAt_width x s i).1
  have hGap0 : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
  have make (upper : Bool) (hl : coarseFaceLevel (F.boxAt x) s i upper = level) :
      MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
    let q : ℤ := if upper then (F.boxAt x s).upper i - 1 else (F.boxAt x s).lower i
    let w : Site d := Function.update s i q
    have hwBox : w ∈ (F.boxAt x s).cells := by
      intro j
      by_cases hj : j = i
      · subst j
        cases upper <;> simp only [w, q, Function.update_self, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> omega
      · simpa only [w, Function.update_of_ne hj] using F.boxAt_contains x s j
    have hwAssign : F.boxAt x w = F.boxAt x s := F.boxAt_agrees_on_box x hwBox
    have hwAdj : CoarseFaceAdjacent (F.boxAt x) w i upper := by
      refine ⟨by simpa only [hwAssign] using hwBox, ?_⟩
      rw [hwAssign]
      cases upper <;> simp [w, q]
    have hwLevel : coarseFaceLevel (F.boxAt x) w i upper = level := by
      simpa only [coarseFaceLevel, hwAssign] using hl
    refine ⟨w, upper, hwAdj, ?_, by simpa only [hwLevel] using hc⟩
    intro j
    by_cases hj : j = i
    · subst j
      have hq : level - 1 ≤ q ∧ q ≤ level := by
        cases upper <;> simp only [coarseFaceLevel, Bool.false_eq_true, if_false, if_true] at hl <;>
          simp only [q, Bool.false_eq_true, if_false, if_true] <;> omega
      have hdist := abs_le.mp hc
      have hm : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
      have hn : (margin : ℤ) + (meshBound : ℤ) + 1 ≤ (reach : ℤ) := by exact_mod_cast hnormal
      simp only [w, Function.update_self]
      rw [abs_le]
      simp only [periodicGridAnchor]
      constructor <;> nlinarith
    · simpa only [w, Function.update_of_ne hj] using hsnear j
  rcases he with he | he
  · apply hunmarked
    apply make false
    simpa only [coarseFaceLevel, Bool.false_eq_true, if_false, hs] using he.symm
  · apply hunmarked
    apply make true
    simpa only [coarseFaceLevel, if_true, hs] using he.symm

/-- An incidence-refined nonsingleton interval cannot contain any endpoint
of a listed box, irrespective of its tangential position. -/
theorem AlignedAnchorClass.variable_axis_endpoint_outside {d : ℕ}
    (C : AlignedAnchorClass d) (D : HalfOpenLatticeBox d) (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) (upper : Bool) :
    let level := if upper then D.upper i else D.lower i
    level < C.origin i ∨ C.assembledBox.upper i ≤ level := by
  let level := if upper then D.upper i else D.lower i
  let mesh : ℤ := (C.step i : ℤ)
  let q : ℤ := (level - C.origin i) / mesh
  let last : Offset C.count := Function.update C.zeroIndex i
    ⟨(C.count i : ℕ) - 1, by have h := (C.count i).property; omega⟩
  have hrank := C.incidence_rank_eq hrefine last i
  have hq : q ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have hq1 : q + 1 ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have h₁ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq
  have h₂ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq1
  simp only [last, Function.update_self] at h₁ h₂
  have hcountZ : 1 < (C.count i : ℤ) := by exact_mod_cast hcount
  have hlast : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have h := (C.count i).property
    omega
  rw [hlast] at h₁ h₂
  have hout : q < 0 ∨ (C.count i : ℤ) ≤ q := by omega
  have hm : 0 < mesh := by dsimp only [mesh]; exact_mod_cast (C.step i).property
  have hb := grid_floor_bounds (C.origin i) mesh level hm
  change C.origin i + q * mesh ≤ level ∧ level < C.origin i + (q + 1) * mesh at hb
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with h | h
    · omega
    · exact h
  change level < C.origin i ∨ C.assembledBox.upper i ≤ level
  rcases hout with h | h
  · left
    have hqm := mul_le_mul_of_nonneg_right (show q + 1 ≤ 0 by omega) hm.le
    omega
  · right
    have hqm := mul_le_mul_of_nonneg_right h hm.le
    change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level
    rw [Nat.cast_mul, hfull]
    dsimp only [mesh] at hqm
    nlinarith

/-- Long-tail endpoints are protected by the literal full assembled
interval; short sides retain its already protected outer endpoint. -/
theorem VariableRunTemplate.core_endpoint_avoidance {d M base h0 padding : ℕ}
    {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    (levels : Fin d → Finset ℤ) (hpad : padding ≤ h0)
    (hlower : ∀ i level, level ∈ levels i → (padding : ℤ) ≤ |C.origin i - level|)
    (hupper : ∀ i, T.tails i = 0 → ∀ level, level ∈ levels i →
      (padding : ℤ) ≤ |C.assembledBox.upper i - level|)
    (houtside : ∀ i, T.tails i ≠ 0 → ∀ level, level ∈ levels i →
      level ≤ C.origin i ∨ C.assembledBox.upper i ≤ level) :
    ∀ i level, level ∈ levels i →
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).lower i - level| ∧
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).upper i - level| := by
  intro i level hlevel
  refine ⟨hlower i level hlevel, ?_⟩
  by_cases ht : T.tails i = 0
  · have hside := T.side_eq i
    rw [ht, Nat.mul_zero, Nat.add_zero] at hside
    have he : (runGeometryBox C.origin T.core).upper i = C.assembledBox.upper i := by
      change C.origin i + (T.core i : ℤ) = C.origin i + _
      rw [← hside]
    rw [he]
    exact hupper i ht level hlevel
  · have hc : (padding : ℤ) ≤ (T.core i : ℤ) := by exact_mod_cast hpad.trans (T.bounds i).1
    have htail : padding ≤ M * T.tails i := by
      rcases (T.bounds i).2.2 with h | h
      · exact False.elim (ht h)
      · exact hpad.trans h
    have htailZ : (padding : ℤ) ≤ (M : ℤ) * (T.tails i : ℤ) := by exact_mod_cast htail
    have hside := congrArg (fun n : ℕ => (n : ℤ)) (T.side_eq i)
    simp only [Nat.cast_mul, Nat.cast_add] at hside
    have hout := houtside i ht level hlevel
    change (padding : ℤ) ≤ |C.origin i + (T.core i : ℤ) - level|
    rcases hout with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level at h
      simp only [Nat.cast_mul] at h
      rw [abs_of_nonpos (by omega)]
      omega

theorem ActualAtomicStratum.source_endpoints_padded_of_avoidance
    {nearFactor gap padding : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap}
    {x : FreeBinaryShift 4} {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts)
    (hwidth : ∀ i, (padding : ℤ) ≤ B.upper i - B.lower i)
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (padding : ℤ) ≤ |B.lower i - level| ∧ (padding : ℤ) ≤ |B.upper i - level|) :
    BoxEndpointsPadded B S.box (padding : ℤ) := by
  apply boxEndpointsPadded_of_outer_gaps S.nested hwidth
  intro i
  by_cases hi : i ∈ cuts
  · exact ⟨Or.inl (S.cut_interval i hi).1.symm, Or.inl (S.cut_interval i hi).2.symm⟩
  · have hl := (havoid i _ (S.free_atom i hi).lower_mem).1
    have hu := (havoid i _ (S.free_atom i hi).upper_mem).2
    have hn := S.nested i
    rw [abs_of_nonneg (by omega)] at hl
    rw [abs_of_nonpos (by omega)] at hu
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

end ContinuousRectangleTilings
