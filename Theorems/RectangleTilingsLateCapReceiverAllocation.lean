import Theorems.RectangleTilingsLateCapReceiverRefinement
import Theorems.RectangleTilingsNativePhysicalHoleClearance

/-! Allocate late prefixes from actual boundary host cells and retain native marks. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.allocate_lateCapReceiver_cells
    {region : Finset (Site 3)} {coarse fat : ℕ} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 27 * (27 * fat + 1) < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (selected : Finset (Fin A.count)) (receiver : Fin A.count → HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Fin A.count → Bool) (depth tail : Fin A.count → ℕ)
    (hFace : ∀ v ∈ selected, if reflected v then (A.cell v).upper axis = ambient.upper axis
      else (A.cell v).lower axis = ambient.lower axis)
    (hNear : ∀ v ∈ selected, if reflected v then (receiver v).lower axis = (A.cell v).upper axis
      else (receiver v).upper axis = (A.cell v).lower axis)
    (hDepth : ∀ v ∈ selected, 27 * fat + 1 ≤ depth v)
    (hTail : ∀ v ∈ selected, 27 * fat + 1 ≤ tail v)
    (hRoom : ∀ v ∈ selected, ((depth v + tail v : ℕ) : ℤ) ≤ (A.cell v).upper axis - (A.cell v).lower axis)
    (hWidth : ∀ v ∈ selected, ∀ j ≠ axis, ((27 * fat + 1 : ℕ) : ℤ) ≤ (receiver v).upper j - (receiver v).lower j)
    (hLower : ∀ v ∈ selected, ∀ j ≠ axis, ((27 * fat + 1 : ℕ) : ℤ) ≤ (receiver v).lower j - (A.cell v).lower j)
    (hUpper : ∀ v ∈ selected, ∀ j ≠ axis, ((27 * fat + 1 : ℕ) : ℤ) ≤ (A.cell v).upper j - (receiver v).upper j) :
    let late := fun v => lateCapReceiverPrefix (A.cell v) (receiver v) axis (reflected v) (depth v)
    ∃ C : ExteriorFatChart fat (region \ selected.biUnion (fun v => (late v).finsetCells)),
      ∃ mark : ↥selected → Fin C.count,
        C.count ≤ 27 * A.count ∧ Function.Injective mark ∧
        (∀ v, v ∉ selected → ∃ w, C.cell w = A.cell v) ∧
        (∀ v : ↥selected, C.cell (mark v) = annularGridCell (A.cell v) (late v)
          (lateCapReceiverTailChoice axis (reflected v))) ∧
        (∀ v : ↥selected, C.closedFace (mark v) axis (reflected v)) ∧
        ∀ (v : ↥selected) {P : Finset (Box 3)} {M a K gap : ℕ}
          (X : ExteriorReceiver P M a K gap (receiverExtensionEnclosure (receiver v) (late v) axis)),
          X.axis = axis → X.reflected = reflected v → X.height ≤ tail v →
          X.output ⊆ (C.cell (mark v)).finsetCells := by
  classical
  intro late
  have hMid : 0 < 27 * fat + 1 := Nat.succ_pos _
  have hGeometry (v) (hv : v ∈ selected) : LateCapReceiverCellGeometry (27 * fat + 1)
      (A.cell v) (receiver v) (late v) axis (reflected v) :=
    lateCapReceiverPrefix_geometry _ _ _ _ _ _ _ (hDepth v hv) (hTail v hv) (hRoom v hv)
      (hWidth v hv) (hLower v hv) (hUpper v hv)
  have hCoarsePos : (0 : ℤ) < coarse := by exact_mod_cast (by omega : 0 < coarse)
  have hClosed (v) (hv : v ∈ selected) : A.closedFace v axis (reflected v) :=
    A.closedFace_of_ambient hCoarsePos ambient hInside v axis (reflected v) (hFace v hv)
  obtain ⟨C, hCount, hPreserve, _, hCells⟩ := A.refine_lateCapReceivers_preserving hFat hCoarse selected receiver late
    (fun _ => axis) reflected hGeometry hClosed
  choose mark hMarked using fun v : ↥selected => hCells v v.property
  have hTailInside (v : ↥selected) :
      (annularGridCell (A.cell v) (late v) (lateCapReceiverTailChoice axis (reflected v))).finsetCells ⊆
        (A.cell v).finsetCells := by
    intro x hx
    have hc := (hGeometry v v.property).tail_valid hMid
    have hh : x ∈ (annularGridChoices (A.cell v) (late v)).biUnion
        (fun c => (annularGridCell (A.cell v) (late v) c).finsetCells) :=
      Finset.mem_biUnion.mpr ⟨_, (mem_annularGridChoices _ _ _).mpr hc, hx⟩
    rw [annularGridCells_cover (hGeometry v v.property).nested] at hh
    exact (Finset.mem_sdiff.mp hh).1
  have hTailPair : Pairwise fun u v : ↥selected => Disjoint
      (annularGridCell (A.cell u) (late u) (lateCapReceiverTailChoice axis (reflected u))).finsetCells
      (annularGridCell (A.cell v) (late v) (lateCapReceiverTailChoice axis (reflected v))).finsetCells := by
    intro u v huv
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (A.disjoint (fun he => huv (Subtype.ext he)))
      (((A.cell u).mem_finsetCells_iff x).mp (hTailInside u hx))
      (((A.cell v).mem_finsetCells_iff x).mp (hTailInside v hy))
  have hMarkInj : Function.Injective mark := C.mark_injective_of_disjoint_cells (Int.natCast_pos.mpr hFat)
    (fun v : ↥selected => annularGridCell (A.cell v) (late v) (lateCapReceiverTailChoice axis (reflected v)))
    mark hMarked hTailPair
  have hClosedTail (v : ↥selected) : C.closedFace (mark v) axis (reflected v) := by
    have hOmit : Disjoint (region \ selected.biUnion (fun v => (late v).finsetCells)) (late v).finsetCells := by
      apply Finset.disjoint_left.mpr
      intro x hx he
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨v, v.property, he⟩)
    have hPos (j) : (late v).lower j < (late v).upper j := by
      have hh := (hGeometry v v.property).width j
      have hm : (0 : ℤ) < (27 * fat + 1 : ℕ) := Int.natCast_pos.mpr hMid
      omega
    apply C.closedFace_of_full_obstacle (Int.natCast_pos.mpr hFat) (mark v) (late v) axis (reflected v) hOmit hPos
    · intro j hj
      rw [hMarked v]
      simp only [lateCapReceiverTailChoice, annularGridCell, Function.update_of_ne hj, annularGridInterval]
      exact ⟨le_rfl, le_rfl⟩
    · rw [hMarked v]
      cases hb : reflected v <;>
        simp [lateCapReceiverTailChoice, annularGridCell, annularGridInterval, hb]
  refine ⟨C, mark, hCount, hMarkInj, hPreserve, hMarked, hClosedTail, ?_⟩
  intro v P M a K gap X hAxis hReflected hHeight
  rw [hMarked v]
  exact lateCapReceiverPrefix_output_subset_tail (depth v) (tail v) (A.cell v) (receiver v) axis (reflected v)
    (hRoom v v.property) (hNear v v.property) X hAxis hReflected hHeight

end ContinuousRectangleTilings
