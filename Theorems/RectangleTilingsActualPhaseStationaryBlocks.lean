import Theorems.RectangleTilingsActualPhaseStationaryCatalogue

/-! Each full target-normal block sees exactly the middle primitives
and continuing plates occupying that block. The two caps do not enter. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem phaseStationaryCatalogue_active_readback {ι ρ : Type} (A : HalfOpenLatticeBox 3)
    (movie : Fin 4) (axis : Fin 3) (time : ℤ) (height : ℕ)
    (lo hi z period : ℤ) (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (hPeriod : 0 < period) (hz : lo ≤ z) (hz' : z + period ≤ hi) :
    let target := movie.succAbove axis
    let idx := (Finset.univ.disjSum I).disjSum J
    let C := phaseStationaryCatalogue A axis lo hi W E
    let lift (B : HalfOpenLatticeBox 3) := extrudedBox movie time height B
    let active := idx.filter fun p =>
      max lo ((lift (C p)).lower target) ≤ z ∧ z + period ≤ min hi ((lift (C p)).upper target)
    let project (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (lift B) target).finsetCells
    let mid := I.filter fun p => (W p).lower axis ≤ z ∧ z + period ≤ (W p).upper axis
    let plates := J.filter fun p => (E p).lower axis ≤ z ∧ z + period ≤ (E p).upper axis
    (active.biUnion fun p => (projectedLatticeBox (phaseNormalClip (lift (C p)) target lo hi) target).finsetCells) =
      (mid.biUnion fun p => project (W p)) ∪ plates.biUnion (fun p => project (E p)) := by
  intro target idx C lift active project mid plates
  have hActive (p : (Bool ⊕ ι) ⊕ ρ) :
      p ∈ active ↔ p ∈ idx ∧ (C p).lower axis ≤ z ∧ z + period ≤ (C p).upper axis := by
    rw [Finset.mem_filter]
    simp only [lift, target, extrudedBox_transverse_lower, extrudedBox_transverse_upper, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨hp, ⟨_, hl⟩, _, hu⟩
      exact ⟨hp, hl, hu⟩
    · rintro ⟨hp, hl, hu⟩
      exact ⟨hp, ⟨hz, hl⟩, hz', hu⟩
  have hNoCap (s : Bool) : Sum.inl (Sum.inl s) ∉ active := by
    rw [hActive]
    rintro ⟨_, hl, hu⟩
    cases s
    · change z + period ≤ (A.axisSlab axis (A.lower axis) lo).upper axis at hu
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hu
      omega
    · change (A.axisSlab axis hi (A.upper axis)).lower axis ≤ z at hl
      simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hl
      omega
  have hMid (p : ι) : Sum.inl (Sum.inr p) ∈ active ↔ p ∈ mid := by
    rw [hActive, Finset.mem_filter]
    simp only [idx, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
    rfl
  have hForeign (p : ρ) : Sum.inr p ∈ active ↔ p ∈ plates := by
    rw [hActive, Finset.mem_filter]
    simp only [idx, Finset.inr_mem_disjSum]
    rfl
  simp only [projectedLatticeBox_phaseNormalClip_eq]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨((s | p) | r), hp, hu⟩
    · exact (hNoCap s hp).elim
    · exact Or.inl ⟨p, (hMid p).mp hp, hu⟩
    · exact Or.inr ⟨r, (hForeign r).mp hp, hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨r, hr, hu⟩)
    · exact ⟨.inl (.inr p), (hMid p).mpr hp, hu⟩
    · exact ⟨.inr r, (hForeign r).mpr hr, hu⟩

end ContinuousRectangleTilings

