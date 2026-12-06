import Theorems.RectangleTilingsBoundaryReceiverTemplates

/-! The fixed cap recoder is instantiated on the actual inset boundary windows. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def boundaryReceiverCap (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (oldHeight buffer wing capHeight : ℕ) : HalfOpenLatticeBox 3 :=
  let seed := boundaryReceiverSeed host axis reflected oldHeight buffer wing
  host.axisSlab axis
    (if reflected then seed.upper axis else seed.lower axis - capHeight)
    (if reflected then seed.upper axis + capHeight else seed.lower axis)

theorem boundaryReceiverCap_normal_width (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).upper axis -
      (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).lower axis = (capHeight : ℤ) := by
  cases reflected <;> simp only [boundaryReceiverCap, HalfOpenLatticeBox.axisSlab,
    Function.update_self, Bool.false_eq_true, if_false, if_true] <;> omega

theorem boundaryReceiverCap_tangent (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) (j : Fin 3) (hj : j ≠ axis) :
    (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).lower j = host.lower j ∧
      (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).upper j = host.upper j := by
  simp only [boundaryReceiverCap, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  exact ⟨True.intro, True.intro⟩

theorem boundaryReceiverCap_seed_meet (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing capHeight : ℕ) :
    if reflected then (boundaryReceiverSeed host axis reflected oldHeight buffer wing).upper axis =
        (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).lower axis
      else (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight).upper axis =
        (boundaryReceiverSeed host axis reflected oldHeight buffer wing).lower axis := by
  cases reflected <;> simp [boundaryReceiverCap, HalfOpenLatticeBox.axisSlab]

theorem boundaryReceiverCap_seed_face (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing capHeight aperture : ℕ)
    (hWidth : ∀ j ≠ axis, (aperture : ℤ) ≤ host.upper j - host.lower j - 2 * (wing : ℤ)) :
    FatRectangularFaceAdjacent aperture (boundaryReceiverSeed host axis reflected oldHeight buffer wing)
      (boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight) := by
  have hMeet := boundaryReceiverCap_seed_meet host axis reflected oldHeight buffer wing capHeight
  refine ⟨axis, ?_, ?_⟩
  · cases reflected
    · exact Or.inr hMeet
    · exact Or.inl hMeet
  · intro j hj
    obtain ⟨hl, hu⟩ := boundaryReceiverCap_tangent host axis reflected oldHeight buffer wing capHeight j hj
    rw [hl, hu]
    simp only [boundaryReceiverSeed, if_neg hj]
    rw [min_eq_left (by omega : host.upper j - (wing : ℤ) ≤ host.upper j),
      max_eq_left (by omega : host.lower j ≤ host.lower j + (wing : ℤ))]
    have hh := hWidth j hj
    omega

theorem boundaryReceiverSeed_late_geometry (host : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (oldHeight buffer wing depth : ℕ) :
    let seed := boundaryReceiverSeed host axis reflected oldHeight buffer wing
    let receiver := boundaryBufferedReceiver host axis reflected oldHeight buffer wing
    let later := lateCapReceiverPrefix host receiver axis reflected depth
    (if reflected then later.upper axis = (fixedReceiverBuffer seed axis reflected buffer).lower axis
      else (fixedReceiverBuffer seed axis reflected buffer).upper axis = later.lower axis) ∧
    (later.upper axis - later.lower axis = (depth : ℤ)) ∧
    ∀ j ≠ axis, later.lower j = seed.lower j ∧ later.upper j = seed.upper j := by
  intro seed receiver later
  have hNear := boundaryBufferedReceiver_near host axis reflected oldHeight buffer wing
  refine ⟨?_, ?_, ?_⟩
  · change if reflected then later.upper axis = receiver.lower axis else receiver.upper axis = later.lower axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hNear ⊢ <;>
      simp only [later, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
        Bool.false_eq_true, if_false, if_true]
    · exact hNear
    · exact hNear.symm
  · cases reflected <;> simp only [later, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_self,
      Bool.false_eq_true, if_false, if_true] <;> omega
  · intro j hj
    simp only [later, lateCapReceiverPrefix, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    exact (fixedReceiverBuffer_keeps_cap_face seed axis reflected buffer).2 j hj

/-- Source depth and old separation precede the late output gap. The
receiver, its fixed buffer, and the late prefix have their literal
positions determined by the boundary host cell. -/
theorem TwoAxisCondition.exists_boundaryCapRecoding_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∃ K sourceDepth aperture oldFat oldClear : ℕ, 0 < sourceDepth ∧ 0 < oldFat ∧ 0 < oldClear ∧
      ∀ (host : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
        (oldHeight buffer wing capHeight depth lateGap outputHeight : ℕ),
      sourceDepth ≤ oldHeight → sourceDepth ≤ capHeight →
      oldFat ≤ buffer → oldClear ≤ buffer → oldClear ≤ lateGap → a * M + lateGap ≤ outputHeight →
      oldFat ≤ depth → a * M + lateGap ≤ depth →
      (∀ j ≠ axis, ((max sourceDepth (max aperture oldFat) : ℕ) : ℤ) ≤
        host.upper j - host.lower j - 2 * (wing : ℤ)) →
      (∀ j ≠ axis, 2 * ((a * M + lateGap : ℕ) : ℤ) + 2 * (lateGap : ℤ) +
        ((K * (a * M + M + lateGap) : ℕ) : ℤ) ≤ host.upper j - host.lower j - 2 * (wing : ℤ)) →
      let seed := boundaryReceiverSeed host axis reflected oldHeight buffer wing
      let receiver := boundaryBufferedReceiver host axis reflected oldHeight buffer wing
      let later := lateCapReceiverPrefix host receiver axis reflected depth
      let cap := boundaryReceiverCap host axis reflected oldHeight buffer wing capHeight
      ∃ X : ExteriorReceiver P M a K lateGap (receiverExtensionEnclosure receiver later axis),
        X.source = later ∧ X.axis = axis ∧ X.reflected = reflected ∧ X.height = outputHeight ∧
        (∀ j ≠ axis, later.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ later.upper j) ∧
        FiniteRegionTiling P ((cap.finsetCells ∪ (receiver.finsetCells ∪ later.finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ (receiver.finsetCells ∪ later.finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_fixedCapOutletRecoding_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, fun a ha haM => ?_⟩
  obtain ⟨K, sourceDepth, aperture, oldFat, oldClear, hSourceDepth, hOldFat, hOldClear, init⟩ := init a ha haM
  refine ⟨K, sourceDepth, aperture, oldFat, oldClear, hSourceDepth, hOldFat, hOldClear, ?_⟩
  intro host axis reflected oldHeight buffer wing capHeight depth lateGap outputHeight hOldHeight hCapHeight
    hBufferFat hBufferClear hLateGap hOutputHeight hDepthFat hDepth hCross hWide seed receiver later cap
  have hTangent (j) (hj : j ≠ axis) : seed.lower j = host.lower j + (wing : ℤ) ∧ seed.upper j = host.upper j - (wing : ℤ) := by
    simp only [seed, boundaryReceiverSeed, if_neg hj]
    exact ⟨True.intro, True.intro⟩
  have hLate := boundaryReceiverSeed_late_geometry host axis reflected oldHeight buffer wing depth
  change (if reflected then later.upper axis = receiver.lower axis else receiver.upper axis = later.lower axis) ∧
    (later.upper axis - later.lower axis = (depth : ℤ)) ∧
    (∀ j ≠ axis, later.lower j = seed.lower j ∧ later.upper j = seed.upper j) at hLate
  apply init buffer hBufferFat hBufferClear lateGap outputHeight hLateGap hOutputHeight cap seed later axis reflected
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [boundaryReceiverCap_normal_width]
      exact_mod_cast hCapHeight
    · obtain ⟨hl, hu⟩ := boundaryReceiverCap_tangent host axis reflected oldHeight buffer wing capHeight j hj
      rw [hl, hu]
      have hh := hCross j hj
      have hMax := le_max_left sourceDepth (max aperture oldFat)
      omega
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [boundaryReceiverSeed_normal_width]
      exact_mod_cast hOldHeight
    · rw [(hTangent j hj).1, (hTangent j hj).2]
      have hh := hCross j hj
      have hMax := le_max_left sourceDepth (max aperture oldFat)
      omega
  · intro j hj
    rw [(hTangent j hj).1, (hTangent j hj).2]
    have hh := hCross j hj
    have hMax := (le_max_right aperture oldFat).trans (le_max_right sourceDepth (max aperture oldFat))
    omega
  · exact boundaryReceiverCap_seed_meet host axis reflected oldHeight buffer wing capHeight
  · apply boundaryReceiverCap_seed_face
    intro j hj
    have hh := hCross j hj
    have hMax := (le_max_left aperture oldFat).trans (le_max_right sourceDepth (max aperture oldFat))
    omega
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hLate.2.1]
      exact_mod_cast hDepthFat
    · rw [(hLate.2.2 j hj).1, (hLate.2.2 j hj).2, (hTangent j hj).1, (hTangent j hj).2]
      have hh := hCross j hj
      have hMax := (le_max_right aperture oldFat).trans (le_max_right sourceDepth (max aperture oldFat))
      omega
  · exact hLate.1
  · intro j hj
    exact ⟨(hLate.2.2 j hj).1.le, (hLate.2.2 j hj).2.ge⟩
  · rw [hLate.2.1]
    exact_mod_cast hDepth
  · intro j hj
    rw [(hLate.2.2 j hj).1, (hLate.2.2 j hj).2, (hTangent j hj).1, (hTangent j hj).2]
    have hh := hWide j hj
    omega

end ContinuousRectangleTilings
