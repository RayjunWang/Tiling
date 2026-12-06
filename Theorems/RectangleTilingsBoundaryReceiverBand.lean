import Theorems.RectangleTilingsBoundaryReceiverTemplates
import Theorems.RectangleTilingsFixedReceiverBand

/-! The fixed band around each actual inset receiver is positively filled. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

def boundaryReceiverBand (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing : ℕ) : HalfOpenLatticeBox 3 :=
  let receiver := boundaryBufferedReceiver host axis reflected oldHeight buffer wing
  host.axisSlab axis (receiver.lower axis) (receiver.upper axis)

theorem boundaryBufferedReceiver_normal_width (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing : ℕ) :
    (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper axis -
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower axis = ((oldHeight + buffer : ℕ) : ℤ) := by
  rw [boundaryBufferedReceiver, fixedReceiverBuffer_normal_width, boundaryReceiverSeed_normal_width, Nat.cast_add]

theorem boundaryReceiverBand_geometry (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing : ℕ)
    (hCross : ∀ j ≠ axis, 2 * (wing : ℤ) ≤ host.upper j - host.lower j) :
    (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).IsNestedIn
      (boundaryReceiverBand host axis reflected oldHeight buffer wing) ∧
    (∀ j ≠ axis,
      (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).lower j -
        (boundaryReceiverBand host axis reflected oldHeight buffer wing).lower j = (wing : ℤ) ∧
      (boundaryReceiverBand host axis reflected oldHeight buffer wing).upper j -
        (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).upper j = (wing : ℤ)) := by
  let receiver := boundaryBufferedReceiver host axis reflected oldHeight buffer wing
  let band := boundaryReceiverBand host axis reflected oldHeight buffer wing
  have hNorm := boundaryBufferedReceiver_normal_width host axis reflected oldHeight buffer wing
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hj : j = axis
    · subst j
      change band.lower axis ≤ receiver.lower axis ∧ receiver.lower axis ≤ receiver.upper axis ∧ receiver.upper axis ≤ band.upper axis
      simp only [band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self]
      change receiver.lower axis ≤ receiver.lower axis ∧ receiver.lower axis ≤ receiver.upper axis ∧ receiver.upper axis ≤ receiver.upper axis
      exact ⟨le_rfl, by dsimp only [receiver] at *; omega, le_rfl⟩
    · obtain ⟨hl, hu⟩ := boundaryBufferedReceiver_tangent host axis reflected oldHeight buffer wing j hj
      have hc := hCross j hj
      simp only [receiver, band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
      rw [hl, hu]
      exact ⟨by omega, by omega, by omega⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := boundaryBufferedReceiver_tangent host axis reflected oldHeight buffer wing j hj
    simp only [boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    rw [hl, hu]
    exact ⟨by omega, by omega⟩

theorem TwoAxisCondition.exists_boundaryReceiverBand_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
      (oldHeight buffer wing : ℕ),
      cutoff ≤ oldHeight + buffer → cutoff ≤ wing → M ∣ oldHeight + buffer →
      (∀ j ≠ axis, (cutoff : ℤ) + 2 * (wing : ℤ) ≤ host.upper j - host.lower j) →
      FiniteRegionTiling P
        ((boundaryReceiverBand host axis reflected oldHeight buffer wing).finsetCells \
          (boundaryBufferedReceiver host axis reflected oldHeight buffer wing).finsetCells) := by
  obtain ⟨cutoff, init⟩ := hP.exists_fixedReceiverBand_threshold_three M hM
  refine ⟨cutoff, fun host axis reflected oldHeight buffer wing hHeight hWing hPeriod hCross => ?_⟩
  let receiver := boundaryBufferedReceiver host axis reflected oldHeight buffer wing
  let band := boundaryReceiverBand host axis reflected oldHeight buffer wing
  have hNested := (boundaryReceiverBand_geometry host axis reflected oldHeight buffer wing
    (fun j hj => (le_add_of_nonneg_left (Int.natCast_nonneg cutoff)).trans (hCross j hj))).1
  have hNorm := boundaryBufferedReceiver_normal_width host axis reflected oldHeight buffer wing
  have hTangent (j) (hj : j ≠ axis) := boundaryBufferedReceiver_tangent host axis reflected oldHeight buffer wing j hj
  apply init band receiver axis hNested
  · intro j
    by_cases hj : j = axis
    · subst j
      simpa only [band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self, hNorm] using Int.ofNat_le.mpr hHeight
    · simpa only [band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        (le_add_of_nonneg_right (by omega : (0 : ℤ) ≤ 2 * (wing : ℤ))).trans (hCross j hj)
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hNorm]
      exact_mod_cast hHeight
    · rw [(hTangent j hj).1, (hTangent j hj).2]
      have hh := hCross j hj
      omega
  · intro j
    by_cases hj : j = axis
    · subst j
      exact Or.inl (by simp [receiver, band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab])
    · right
      rw [(boundaryReceiverBand_geometry host axis reflected oldHeight buffer wing
        (fun k hk => (le_add_of_nonneg_left (Int.natCast_nonneg cutoff)).trans (hCross k hk))).2 j hj |>.1]
      exact_mod_cast hWing
  · intro j
    by_cases hj : j = axis
    · subst j
      exact Or.inl (by simp [receiver, band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab])
    · right
      rw [(boundaryReceiverBand_geometry host axis reflected oldHeight buffer wing
        (fun k hk => (le_add_of_nonneg_left (Int.natCast_nonneg cutoff)).trans (hCross k hk))).2 j hj |>.2]
      exact_mod_cast hWing
  · simp only [receiver, band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self]
  · simp only [receiver, band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self]
  · simp only [band, boundaryReceiverBand, HalfOpenLatticeBox.axisSlab, Function.update_self, hNorm]
    exact_mod_cast hPeriod

end ContinuousRectangleTilings
