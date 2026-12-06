import Theorems.RectangleTilingsFilledLongHoleExport

/-! Allocate the actual shared export window at a prescribed upper face. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem HalfOpenLatticeBox.exists_upperExitFrame (B : HalfOpenLatticeBox 3) (axis : Fin 3) (D : ℕ)
    (hB : (D : ℤ) ≤ B.upper axis - B.lower axis) :
    ∃ cap : HalfOpenLatticeBox 3,
      ∃ W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) D false true,
        W.frame.axis = axis ∧ W.frame.level = B.upper axis ∧
        W.frame.box.lower axis = B.upper axis - (D : ℤ) ∧
        (∀ j ≠ axis, W.frame.box.upper j - W.frame.box.lower j = B.upper j - B.lower j - 2 * (D : ℤ)) ∧
        cap.lower axis = B.upper axis ∧ cap.upper axis = B.upper axis + (D : ℤ) ∧
        (∀ j ≠ axis, cap.lower j = B.lower j ∧ cap.upper j = B.upper j) := by
  let cap := B.axisSlab axis (B.upper axis) (B.upper axis + (D : ℤ))
  let cell (b : Bool) := if b then cap else B
  have hCapLower : cap.lower axis = B.upper axis := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapUpper : cap.upper axis = B.upper axis + (D : ℤ) := by simp [cap, HalfOpenLatticeBox.axisSlab]
  have hCapSide (j : Fin 3) (hj : j ≠ axis) : cap.lower j = B.lower j ∧ cap.upper j = B.upper j := by
    simp [cap, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  let W : OrientedFatFaceFrame cell D false true :=
    ⟨FatFaceFrame.of_sharedFace (cell := cell) false true axis (B.upper axis) rfl hCapLower
      (by change B.lower axis ≤ B.upper axis - (D : ℤ); omega)
      hCapUpper.ge, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨cap, W, rfl, rfl, W.frame.boxLower, ?_, hCapLower, hCapUpper, hCapSide⟩
  intro j hj
  have hEnds := hCapSide j hj
  simp only [W, FatFaceFrame.of_sharedFace, if_neg hj, cell, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    hEnds.1, hEnds.2, max_self, min_self]
  omega

/-- The long physical hole stays on its original support, while its
positive export is centered on the literal upper cut of the wrapper. -/
theorem TwoAxisCondition.exists_filled_longHoleExport_at_upperFace_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D₀ ≤ (M : ℕ) → ∃ minimum a K : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ bound : ℕ, ∃ room gap : ℕ,
      ∀ (B physical : HalfOpenLatticeBox 3) (periodAxis exitAxis : Fin 3),
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j ∧
        physical.upper j - physical.lower j ≤ (bound : ℤ)) →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      physical.upper exitAxis + ((a * (M : ℕ) + gap : ℕ) : ℤ) ≤ B.upper exitAxis →
      ∀ (start : ℤ) (length : ℕ), (M : ℕ) ∣ length →
      ∃ (cap : HalfOpenLatticeBox 3)
        (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + gap) false true),
        W.frame.axis = exitAxis ∧ W.frame.level = B.upper exitAxis ∧
        let Q := ContinuousRectangleTilings.deleteAxisPalette P i
        ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * (M : ℕ)) gap le_rfl)
            (finiteRegionCharge Q physical.finsetCells) gap,
          let inside := B.finsetCells ∩ T.region
          let whole := extrudedRegion i start length B.finsetCells
          let hole := extrudedRegion i start length physical.finsetCells
          let exported := extrudedRegion i start length inside
          FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
          Disjoint hole exported ∧ (hole ∪ exported) ⊆ whole ∧
          FiniteRegionTiling P (whole \ (hole ∪ exported)) := by
  obtain ⟨D₀, hD₀, fill⟩ := hP.exists_filled_longHoleExport_four i
  refine ⟨D₀, hD₀, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, K, hMin, hMinA, fill⟩ := fill M hM hDM
  refine ⟨minimum, a, K, hMin, hMinA, fun bound => ?_⟩
  obtain ⟨room, gap, fill⟩ := fill bound
  let depth := a * (M : ℕ) + gap
  let slots := K * (a * (M : ℕ) + (M : ℕ) + gap)
  let wide := room + 2 * depth + 2 * gap + slots
  refine ⟨wide, gap, ?_⟩
  intro B physical time axis hWide hPeriod hNested hDepth hBoundary hClear start length hLength
  have hWideInt (j : Fin 3) : (room : ℤ) + 2 * (depth : ℤ) + 2 * (gap : ℤ) + slots ≤ B.upper j - B.lower j := by
    have h := hWide j
    change ((room + 2 * depth + 2 * gap + slots : ℕ) : ℤ) ≤ _ at h
    push_cast at h
    exact h
  obtain ⟨cap, W, hAxis, hLevel, hFace, hSides, _, _, _⟩ :=
    B.exists_upperExitFrame axis depth (by have h := hWideInt axis; omega)
  have hAvoid : Disjoint W.frame.box.finsetCells physical.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hl := ((W.frame.box.mem_finsetCells_iff u).mp hu axis).1
    have hh := ((physical.mem_finsetCells_iff u).mp hv axis).2
    change physical.upper axis + (depth : ℤ) ≤ B.upper axis at hClear
    omega
  refine ⟨cap, W, hAxis, hLevel, fill B cap physical time (fun j => by have h := hWideInt j; omega)
    hPeriod hNested hDepth hBoundary W hAvoid ?_ start length hLength⟩
  intro j hj
  rw [hAxis] at hj
  rw [hSides j hj]
  change 2 * (gap : ℤ) + (slots : ℤ) ≤ _
  have h := hWideInt j
  omega

end ContinuousRectangleTilings
