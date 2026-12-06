import Theorems.RectangleTilingsFixedReceiverRecoding

/-! A fixed inward buffer preserves the literal old cap outlet inventory. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

def fixedReceiverBuffer (R : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (buffer : ℕ) : HalfOpenLatticeBox 3 :=
  if reflected then R.axisSlab axis (R.lower axis - (buffer : ℤ)) (R.upper axis)
    else R.axisSlab axis (R.lower axis) (R.upper axis + (buffer : ℤ))

theorem fixedReceiverBuffer_contains (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer : ℕ) (hR : ∀ j, R.lower j ≤ R.upper j) :
    R.IsNestedIn (fixedReceiverBuffer R axis reflected buffer) := by
  intro j
  by_cases hj : j = axis
  · subst j
    cases reflected <;>
      simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_self] <;>
      exact ⟨by omega, hR axis, by omega⟩
  · cases reflected <;>
      simpa only [fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        And.intro (le_refl (R.lower j)) ⟨hR j, le_refl (R.upper j)⟩

theorem fixedReceiverBuffer_keeps_cap_face (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer : ℕ) :
    (if reflected then (fixedReceiverBuffer R axis reflected buffer).upper axis = R.upper axis
      else (fixedReceiverBuffer R axis reflected buffer).lower axis = R.lower axis) ∧
      ∀ j ≠ axis, (fixedReceiverBuffer R axis reflected buffer).lower j = R.lower j ∧
        (fixedReceiverBuffer R axis reflected buffer).upper j = R.upper j := by
  constructor
  · cases reflected <;> simp [fixedReceiverBuffer, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    cases reflected <;> simp [fixedReceiverBuffer, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- The small old cap receiver needs only its original fixed separation.
The fixed buffer opens the outgoing face; no late global gap is imposed
on any pair of unchanged old fragments. -/
theorem fixedReceiverBuffer_oldClear (R H : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer oldGap clear : ℕ)
    (hBuffer : clear ≤ buffer) (hGap : clear ≤ oldGap)
    (hNested : H.IsNestedIn R)
    (hOld : ∀ j,
      (H.lower j = R.lower j ∨ (oldGap : ℤ) ≤ H.lower j - R.lower j) ∧
      (H.upper j = R.upper j ∨ (oldGap : ℤ) ≤ R.upper j - H.upper j)) :
    H.IsNestedIn (fixedReceiverBuffer R axis reflected buffer) ∧
      FixedReceiverOldClear clear (fixedReceiverBuffer R axis reflected buffer) axis reflected H := by
  have hb := Int.ofNat_le.mpr hBuffer
  have hg := Int.ofNat_le.mpr hGap
  have hR (j) : R.lower j ≤ R.upper j := by have hh := hNested j; omega
  have hContain := fixedReceiverBuffer_contains R axis reflected buffer hR
  refine ⟨fun j => ⟨(hContain j).1.trans (hNested j).1, (hNested j).2.1,
    (hNested j).2.2.trans (hContain j).2.2⟩, ?_⟩
  intro j
  by_cases hj : j = axis
  · subst j
    have hn := hNested axis
    have ho := hOld axis
    cases reflected
    · simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, HalfOpenLatticeBox.axisSlab,
        Function.update_self]
      constructor
      · rcases ho.1 with he | hm
        · exact Or.inl ⟨he, Or.inr True.intro⟩
        · exact Or.inr (hg.trans hm)
      · exact Or.inr (by omega)
    · simp only [fixedReceiverBuffer, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self]
      constructor
      · exact Or.inr (by omega)
      · rcases ho.2 with he | hm
        · exact Or.inl ⟨he, Or.inr True.intro⟩
        · exact Or.inr (hg.trans hm)
  · have hEnds := (fixedReceiverBuffer_keeps_cap_face R axis reflected buffer).2 j hj
    rw [hEnds.1, hEnds.2]
    constructor
    · rcases (hOld j).1 with he | hm
      · exact Or.inl ⟨he, Or.inl hj⟩
      · exact Or.inr (hg.trans hm)
    · rcases (hOld j).2 with he | hm
      · exact Or.inl ⟨he, Or.inl hj⟩
      · exact Or.inr (hg.trans hm)

theorem fixedReceiverBuffer_normal_width (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer : ℕ) :
    (fixedReceiverBuffer R axis reflected buffer).upper axis -
      (fixedReceiverBuffer R axis reflected buffer).lower axis =
        R.upper axis - R.lower axis + (buffer : ℤ) := by
  cases reflected <;>
    simp only [fixedReceiverBuffer, Bool.false_eq_true, if_false, if_true,
      HalfOpenLatticeBox.axisSlab, Function.update_self] <;> omega

theorem fixedReceiverBuffer_fat (R : HalfOpenLatticeBox 3) (axis : Fin 3)
    (reflected : Bool) (buffer fat : ℕ) (hBuffer : fat ≤ buffer)
    (hR : R.lower axis ≤ R.upper axis)
    (hTangent : ∀ j ≠ axis, (fat : ℤ) ≤ R.upper j - R.lower j) :
    ∀ j, (fat : ℤ) ≤ (fixedReceiverBuffer R axis reflected buffer).upper j -
      (fixedReceiverBuffer R axis reflected buffer).lower j := by
  intro j
  by_cases hj : j = axis
  · subst j
    rw [fixedReceiverBuffer_normal_width]
    have hh := Int.ofNat_le.mpr hBuffer
    omega
  · obtain ⟨hl, hu⟩ := (fixedReceiverBuffer_keeps_cap_face R axis reflected buffer).2 j hj
    rw [hl, hu]
    exact hTangent j hj

end ContinuousRectangleTilings
