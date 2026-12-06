import Theorems.RectangleTilingsAxisBands

/-! Fixed normal padding makes literal obstacle footprints constant across outer caps. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.mem_lowerCap_update {d : ℕ}
    (ambient B : HalfOpenLatticeBox d) (axis : Fin d) (capDepth : ℕ) (cut : ℤ)
    (hWidth : ((capDepth + 1 : ℕ) : ℤ) ≤ B.upper axis - B.lower axis)
    (hLower : B.lower axis = ambient.lower axis ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ B.lower axis - ambient.lower axis)
    (hCap : cut - ambient.lower axis ≤ (capDepth : ℤ))
    (u : Site d) (hLo : ambient.lower axis ≤ u axis) (hHi : u axis < cut) :
    u ∈ B.finsetCells ↔ Function.update u axis cut ∈ B.finsetCells := by
  have hW := hWidth
  push_cast at hW
  rcases hLower with hContact | hGap
  · have hHigh : cut < B.upper axis := by omega
    rw [B.mem_finsetCells_iff, B.mem_finsetCells_iff]
    constructor
    · intro hu j
      by_cases hj : j = axis
      · subst j
        simpa only [Function.update_self] using And.intro (by omega : B.lower axis ≤ cut) hHigh
      · simpa only [Function.update_of_ne hj] using hu j
    · intro hu j
      by_cases hj : j = axis
      · subst j
        exact ⟨by omega, by omega⟩
      · simpa only [Function.update_of_ne hj] using hu j
  · have hLow : cut < B.lower axis := by push_cast at hGap; omega
    constructor
    · intro hu
      have hn := (B.mem_finsetCells_iff u).mp hu axis
      omega
    · intro hu
      have hn := (B.mem_finsetCells_iff _).mp hu axis
      simp only [Function.update_self] at hn
      omega

theorem HalfOpenLatticeBox.mem_upperCap_update {d : ℕ}
    (ambient B : HalfOpenLatticeBox d) (axis : Fin d) (capDepth : ℕ) (cut : ℤ)
    (hWidth : ((capDepth + 1 : ℕ) : ℤ) ≤ B.upper axis - B.lower axis)
    (hUpper : B.upper axis = ambient.upper axis ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ ambient.upper axis - B.upper axis)
    (hCap : ambient.upper axis - cut ≤ (capDepth : ℤ))
    (u : Site d) (hLo : cut ≤ u axis) (hHi : u axis < ambient.upper axis) :
    u ∈ B.finsetCells ↔ Function.update u axis (cut - 1) ∈ B.finsetCells := by
  have hW := hWidth
  push_cast at hW
  rcases hUpper with hContact | hGap
  · have hLow : B.lower axis < cut := by omega
    rw [B.mem_finsetCells_iff, B.mem_finsetCells_iff]
    constructor
    · intro hu j
      by_cases hj : j = axis
      · subst j
        simpa only [Function.update_self] using
          And.intro (by omega : B.lower axis ≤ cut - 1) (by omega : cut - 1 < B.upper axis)
      · simpa only [Function.update_of_ne hj] using hu j
    · intro hu j
      by_cases hj : j = axis
      · subst j
        exact ⟨by omega, by omega⟩
      · simpa only [Function.update_of_ne hj] using hu j
  · have hHigh : B.upper axis < cut := by push_cast at hGap; omega
    constructor
    · intro hu
      have hn := (B.mem_finsetCells_iff u).mp hu axis
      omega
    · intro hu
      have hn := (B.mem_finsetCells_iff _).mp hu axis
      simp only [Function.update_self] at hn
      omega

theorem mem_boxFamily_lowerCap_update {d : ℕ} {ι : Type*}
    (I : Finset ι) (ambient : HalfOpenLatticeBox d) (B : ι → HalfOpenLatticeBox d)
    (axis : Fin d) (capDepth : ℕ) (cut : ℤ)
    (hWidth : ∀ i ∈ I, ((capDepth + 1 : ℕ) : ℤ) ≤ (B i).upper axis - (B i).lower axis)
    (hLower : ∀ i ∈ I, (B i).lower axis = ambient.lower axis ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ (B i).lower axis - ambient.lower axis)
    (hCap : cut - ambient.lower axis ≤ (capDepth : ℤ))
    (u : Site d) (hLo : ambient.lower axis ≤ u axis) (hHi : u axis < cut) :
    u ∈ I.biUnion (fun i => (B i).finsetCells) ↔
      Function.update u axis cut ∈ I.biUnion (fun i => (B i).finsetCells) := by
  classical
  simp only [Finset.mem_biUnion]
  exact exists_congr fun i => and_congr_right fun hi =>
    ambient.mem_lowerCap_update (B i) axis capDepth cut (hWidth i hi) (hLower i hi) hCap u hLo hHi

theorem mem_boxFamily_upperCap_update {d : ℕ} {ι : Type*}
    (I : Finset ι) (ambient : HalfOpenLatticeBox d) (B : ι → HalfOpenLatticeBox d)
    (axis : Fin d) (capDepth : ℕ) (cut : ℤ)
    (hWidth : ∀ i ∈ I, ((capDepth + 1 : ℕ) : ℤ) ≤ (B i).upper axis - (B i).lower axis)
    (hUpper : ∀ i ∈ I, (B i).upper axis = ambient.upper axis ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ ambient.upper axis - (B i).upper axis)
    (hCap : ambient.upper axis - cut ≤ (capDepth : ℤ))
    (u : Site d) (hLo : cut ≤ u axis) (hHi : u axis < ambient.upper axis) :
    u ∈ I.biUnion (fun i => (B i).finsetCells) ↔
      Function.update u axis (cut - 1) ∈ I.biUnion (fun i => (B i).finsetCells) := by
  classical
  simp only [Finset.mem_biUnion]
  exact exists_congr fun i => and_congr_right fun hi =>
    ambient.mem_upperCap_update (B i) axis capDepth cut (hWidth i hi) (hUpper i hi) hCap u hLo hHi

end ContinuousRectangleTilings
