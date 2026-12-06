import Theorems.RectangleTilingsLateCapReceiverAllocation

/-! Choose literal receiver windows directly from wide boundary chart cells. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def boundaryReceiverSeed (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨fun j => if j = axis then
      (if reflected then host.upper axis + (buffer : ℤ) else host.lower axis - buffer - oldHeight)
      else host.lower j + wing,
    fun j => if j = axis then
      (if reflected then host.upper axis + (buffer : ℤ) + oldHeight else host.lower axis - buffer)
      else host.upper j - wing⟩

def boundaryBufferedReceiver (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) : HalfOpenLatticeBox 3 :=
  fixedReceiverBuffer (boundaryReceiverSeed host axis reflected oldHeight buffer wing) axis reflected buffer

theorem boundaryReceiverSeed_normal_width (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) :
    (boundaryReceiverSeed host axis reflected oldHeight buffer wing).upper axis -
      (boundaryReceiverSeed host axis reflected oldHeight buffer wing).lower axis = (oldHeight : ℤ) := by
  cases reflected <;> simp only [boundaryReceiverSeed, if_pos rfl, Bool.false_eq_true, if_false, if_true] <;> omega

theorem boundaryBufferedReceiver_near (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) :
    if reflected then (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower axis = host.upper axis
      else (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper axis = host.lower axis := by
  cases reflected <;>
    simp only [boundaryBufferedReceiver, fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
      HalfOpenLatticeBox.axisSlab, Function.update_self, boundaryReceiverSeed, if_pos rfl] <;> omega

theorem boundaryBufferedReceiver_tangent (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) (j : Fin 3) (hj : j ≠ axis) :
    (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower j = host.lower j + (wing : ℤ) ∧
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper j = host.upper j - (wing : ℤ) := by
  cases reflected <;>
    simp [boundaryBufferedReceiver, fixedReceiverBuffer, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj, boundaryReceiverSeed, hj]

theorem boundaryBufferedReceiver_tangent_width (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing coarse width : ℕ) (j : Fin 3) (hj : j ≠ axis)
    (hHost : (coarse : ℤ) ≤ host.upper j - host.lower j)
    (hRoom : width + 2 * wing ≤ coarse) :
    (width : ℤ) ≤ (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper j -
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower j := by
  obtain ⟨hl, hu⟩ := boundaryBufferedReceiver_tangent host axis reflected oldHeight buffer wing j hj
  rw [hl, hu]
  have hh := Int.ofNat_le.mpr hRoom
  push_cast at hh
  omega

def boundaryHostCells {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) : Finset (Fin A.count) := by
  classical
  exact Finset.univ.filter fun v => if reflected then (A.cell v).upper axis = ambient.upper axis
    else (A.cell v).lower axis = ambient.lower axis

theorem mem_boundaryHostCells {coarse : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart coarse region)
    (ambient : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (v : Fin A.count) :
    v ∈ boundaryHostCells A ambient axis reflected ↔
      (if reflected then (A.cell v).upper axis = ambient.upper axis else (A.cell v).lower axis = ambient.lower axis) := by
  classical
  simp only [boundaryHostCells, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every selected boundary host supplies its own inset receiver, late
prefix and retained output cell. No receiver position is an extra input. -/
theorem ExteriorFatChart.allocate_boundaryReceiver_templates
    {region : Finset (Site 3)} {coarse fat : ℕ} (A : ExteriorFatChart coarse region)
    (hFat : 0 < fat) (hCoarse : 27 * (27 * fat + 1) < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : region ⊆ ambient.finsetCells)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer depth tail width : ℕ)
    (hWidth : 27 * fat + 1 ≤ width) (hCross : width + 2 * (27 * fat + 1) ≤ coarse)
    (hDepth : 27 * fat + 1 ≤ depth) (hTail : 27 * fat + 1 ≤ tail) (hRoom : depth + tail ≤ coarse) :
    let selected := boundaryHostCells A ambient axis reflected
    let receiver := fun v => boundaryBufferedReceiver (A.cell v) axis reflected oldHeight buffer (27 * fat + 1)
    let late := fun v => lateCapReceiverPrefix (A.cell v) (receiver v) axis reflected depth
    ∃ C : ExteriorFatChart fat (region \ selected.biUnion (fun v => (late v).finsetCells)),
      ∃ mark : ↥selected → Fin C.count,
        C.count ≤ 27 * A.count ∧ Function.Injective mark ∧
        (∀ v, v ∉ selected → ∃ w, C.cell w = A.cell v) ∧
        (∀ v : ↥selected, C.cell (mark v) = annularGridCell (A.cell v) (late v)
          (lateCapReceiverTailChoice axis reflected)) ∧
        (∀ v : ↥selected, C.closedFace (mark v) axis reflected) ∧
        ∀ (v : ↥selected) {P : Finset (Box 3)} {M a K gap : ℕ}
          (X : ExteriorReceiver P M a K gap (receiverExtensionEnclosure (receiver v) (late v) axis)),
          X.axis = axis → X.reflected = reflected → X.height ≤ tail → X.output ⊆ (C.cell (mark v)).finsetCells := by
  classical
  intro selected receiver late
  apply A.allocate_lateCapReceiver_cells hFat hCoarse ambient hInside selected receiver axis
    (fun _ => reflected) (fun _ => depth) (fun _ => tail)
  · intro v hv
    exact (mem_boundaryHostCells A ambient axis reflected v).mp hv
  · intro v _
    exact boundaryBufferedReceiver_near (A.cell v) axis reflected oldHeight buffer _
  · exact fun _ _ => hDepth
  · exact fun _ _ => hTail
  · intro v _
    exact (Int.ofNat_le.mpr hRoom).trans (A.width v axis)
  · intro v _ j hj
    exact (Int.ofNat_le.mpr hWidth).trans
      (boundaryBufferedReceiver_tangent_width (A.cell v) axis reflected oldHeight buffer _ coarse width j hj
        (A.width v j) hCross)
  · intro v _ j hj
    have hh := (boundaryBufferedReceiver_tangent (A.cell v) axis reflected oldHeight buffer (27 * fat + 1) j hj).1
    change ((27 * fat + 1 : ℕ) : ℤ) ≤ (boundaryBufferedReceiver (A.cell v) axis reflected oldHeight buffer _).lower j -
      (A.cell v).lower j
    rw [hh]
    omega
  · intro v _ j hj
    have hh := (boundaryBufferedReceiver_tangent (A.cell v) axis reflected oldHeight buffer (27 * fat + 1) j hj).2
    change ((27 * fat + 1 : ℕ) : ℤ) ≤ (A.cell v).upper j -
      (boundaryBufferedReceiver (A.cell v) axis reflected oldHeight buffer _).upper j
    rw [hh]
    omega

end ContinuousRectangleTilings
