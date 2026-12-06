import Theorems.RectangleTilingsActualAtomicStrata

/-!
# Protected palette capacity from actual atomic strata

The finite number of private slots is chosen first. A regulated gap larger
than their total width supplies every free-coordinate room inequality.
Fatness of the original compact endpoints supplies the old boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem private_slots_fit_interval (lo hi : ℤ) (gap slots pitch clearance : ℕ)
    (hwidth : (gap : ℤ) < hi - lo) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) :
    lo + (clearance : ℤ) ≤ lo + (clearance : ℤ) + (slot.val : ℤ) * (pitch : ℤ) ∧
      lo + (clearance : ℤ) + ((slot.val : ℤ) + 1) * (pitch : ℤ) + (clearance : ℤ) ≤ hi := by
  have hs : (slot.val : ℤ) + 1 ≤ (slots : ℤ) := by have h := slot.isLt; omega
  have hp : 0 ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hs hp
  have hl : 0 ≤ (slot.val : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hb : 2 * (clearance : ℤ) + (slots : ℤ) * (pitch : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
  exact ⟨by omega, by omega⟩

theorem ActualAtomicStratum.private_slot_capacity {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (hnear : 6 ≤ nearFactor)
    (slots pitch clearance : ℕ) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) (i : Fin d) (hi : i ∉ cuts) :
    S.box.lower i + (clearance : ℤ) ≤
        S.box.lower i + (clearance : ℤ) + (slot.val : ℤ) * (pitch : ℤ) ∧
      S.box.lower i + (clearance : ℤ) + ((slot.val : ℤ) + 1) * (pitch : ℤ) + (clearance : ℤ) ≤
        S.box.upper i :=
  private_slots_fit_interval _ _ gap slots pitch clearance (S.free_width_gt_gap hnear i hi) hbudget slot

/-- An actual atomic boundary different from the junction is separated by
the full regulated gap. This preserves every positive old endpoint gap. -/
theorem ActualAtomicStratum.source_endpoints_padded {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (hnear : 6 ≤ nearFactor)
    {P : Finset (Box 4)} (R : ↥P) (a extent padding : ℤ) (junction : Site 4)
    (hFat : IsFatCompactGrid a R (B.translate (-junction))) (hpad : padding ≤ a)
    (hreach : ∀ i, |B.lower i - junction i| ≤ extent ∧ |B.upper i - junction i| ≤ extent)
    (hplane : ∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hbudget : extent + padding ≤ (gap : ℤ)) :
    BoxEndpointsPadded B S.box padding := by
  have hw (i : Fin 4) : padding ≤ B.upper i - B.lower i := by
    have h := (hFat i).1
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at h
    omega
  apply boxEndpointsPadded_of_outer_gaps S.nested hw
  intro i
  by_cases hc : i ∈ cuts
  · exact ⟨Or.inl (S.cut_interval i hc).1.symm, Or.inl (S.cut_interval i hc).2.symm⟩
  · have hatom := S.free_atom i hc
    have hlo := (S.nested i).1
    have hhi := (S.nested i).2.2
    have hrlo := abs_le.mp (hreach i).1
    have hrhi := abs_le.mp (hreach i).2
    constructor
    · by_cases he : B.lower i = S.box.lower i
      · exact Or.inl he
      · right
        by_cases hj : S.box.lower i = junction i
        · have hfat := (hFat i).2.2.1
          have hneq : (B.translate (-junction)).lower i ≠ 0 := by
            simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
            omega
          have hf := hfat hneq
          have hnonneg : 0 ≤ B.lower i - junction i := by omega
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hf
          have heq : -junction i + B.lower i = B.lower i - junction i := by omega
          rw [heq, abs_of_nonneg hnonneg] at hf
          omega
        · have hs := actualEndpointLevels_separated F x 3 B.lower hnear i
            hatom.lower_mem (hplane i) hj
          rcases lt_or_gt_of_ne hj with h | h
          · rw [abs_of_neg (sub_neg.mpr h)] at hs
            omega
          · rw [abs_of_pos (sub_pos.mpr h)] at hs
            omega
    · by_cases he : B.upper i = S.box.upper i
      · exact Or.inl he
      · right
        by_cases hj : S.box.upper i = junction i
        · have hfat := (hFat i).2.2.2
          have hneq : (B.translate (-junction)).upper i ≠ 0 := by
            simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
            omega
          have hf := hfat hneq
          have hnonpos : B.upper i - junction i ≤ 0 := by omega
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hf
          have heq : -junction i + B.upper i = B.upper i - junction i := by omega
          rw [heq, abs_of_nonpos hnonpos] at hf
          omega
        · have hs := actualEndpointLevels_separated F x 3 B.lower hnear i
            hatom.upper_mem (hplane i) hj
          rcases lt_or_gt_of_ne hj with h | h
          · rw [abs_of_neg (sub_neg.mpr h)] at hs
            omega
          · rw [abs_of_pos (sub_pos.mpr h)] at hs
            omega

def actualCorePaletteBase {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap}
    {x : FreeBinaryShift 4} {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4) : Site 4 :=
  fun i => if i ∈ cuts then junction i else S.box.lower i

/-- The actual stratum supplies all private endpoint room inequalities.
Only finite catalogue bounds and one scalar gap budget remain. -/
theorem exists_actualProtectedCoreRelocation {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (cuts : Finset (Fin 4)) (S : ActualAtomicStratum F x B cuts)
    (hnear : 6 ≤ nearFactor) {P : Finset (Box 4)} (R : ↥P)
    (M : ℕ) (hM : 0 < M) (a extent padding : ℤ) (junction : Site 4)
    (hFat : IsFatCompactGrid a R (B.translate (-junction))) (hpad : padding ≤ a) (hpad0 : 0 ≤ padding)
    (hreach : ∀ i, |B.lower i - junction i| ≤ extent ∧ |B.upper i - junction i| ≤ extent)
    (hplane : ∀ i, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hOldBudget : extent + padding ≤ (gap : ℤ))
    (slots pitch clearance : ℕ) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (hclear : padding ≤ (clearance : ℤ)) (slot : Fin slots)
    (hwidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + padding ≤ (pitch : ℤ)) :
    Nonempty (ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent (pitch : ℤ) (clearance : ℤ) padding cuts slot.val) := by
  have hPad := S.source_endpoints_padded hnear R a extent padding junction hFat hpad hreach hplane hOldBudget
  apply exists_protectedCoreRelocation M hM B S.box (actualCorePaletteBase S junction) cuts
    extent pitch clearance padding slot.val (fun _ => true) S.nested hPad hpad0
  · intro i hi
    have h₁ := abs_le.mp (hreach i).1
    have h₂ := abs_le.mp (hreach i).2
    simp only [actualCorePaletteBase, if_pos hi]
    exact ⟨by omega, by omega⟩
  · exact hwidth
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).1
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    omega
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).2
    have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    simp only [add_mul, one_mul] at h
    omega

theorem ProtectedCoreRelocation.actual_sweep_owner_interval {nearFactor gap M : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) {junction : Site 4}
    {extent pitch clearance padding : ℤ} {slot : ℕ}
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent pitch clearance padding cuts slot) (i : Fin 4) (hi : i ∉ cuts) :
    ∀ E ∈ actualCarrierSlots F x (runGeometryCells (T.move i).hull),
      E.lower i ≤ (T.move i).hull.lower i ∧ (T.move i).hull.upper i ≤ E.upper i := by
  exact full_actual_owner_interval_of_nested F x i (T.sweep i)
    (fun E hE => S.full_normal_owner_interval i hi hE)

end ContinuousRectangleTilings
