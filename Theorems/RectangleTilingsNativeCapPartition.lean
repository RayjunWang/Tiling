import Theorems.RectangleTilingsNativeCollectorCapReadback
import Theorems.RectangleTilingsBilateralCapNodes

/-! The actual two cap source families and the central native exterior recover the whole raw domain. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.axisSlabs_three_cover {d : ℕ} (B : HalfOpenLatticeBox d)
    (axis : Fin d) (lo hi : ℤ) (hLo : B.lower axis ≤ lo) (hOrder : lo ≤ hi) (hHi : hi ≤ B.upper axis) :
    ((B.axisSlab axis lo hi).finsetCells ∪ (B.axisSlab axis (B.lower axis) lo).finsetCells) ∪
      (B.axisSlab axis hi (B.upper axis)).finsetCells = B.finsetCells := by
  ext u
  have hB : u ∈ B.finsetCells ↔ B.lower axis ≤ u axis ∧ u axis < B.upper axis ∧
      ∀ j ≠ axis, B.lower j ≤ u j ∧ u j < B.upper j := by
    simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using
      B.mem_axisSlab_finsetCells axis (B.lower axis) (B.upper axis) u
  simp only [Finset.mem_union, B.mem_axisSlab_finsetCells, hB]
  constructor
  · rintro ((⟨hl, hh, ht⟩ | ⟨hl, hh, ht⟩) | ⟨hl, hh, ht⟩)
    all_goals exact ⟨by omega, by omega, ht⟩
  · rintro ⟨hl, hh, ht⟩
    by_cases hBelow : u axis < lo
    · exact Or.inl (Or.inr ⟨hl, hBelow, ht⟩)
    · by_cases hMiddle : u axis < hi
      · exact Or.inl (Or.inl ⟨by omega, hMiddle, ht⟩)
      · exact Or.inr ⟨by omega, hh, ht⟩

theorem finiteRegion_central_cap_node_partition {d : ℕ}
    (B foreign native central caps late : Finset (Site d))
    (hPartition : B \ (foreign ∪ native) = central ∪ caps) (hApart : Disjoint central caps) :
    B \ (foreign ∪ ((native ∪ caps) ∪ late)) = central \ late := by
  classical
  ext u
  have hP : u ∈ B \ (foreign ∪ native) ↔ u ∈ central ∪ caps := by rw [hPartition]
  constructor
  · intro hu
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hu
    have hNative : u ∉ foreign ∪ native := by
      intro hh
      rcases Finset.mem_union.mp hh with hf | hnat
      · exact hn (Finset.mem_union_left _ hf)
      · exact hn (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hnat)))
    have hMember := hP.mp (Finset.mem_sdiff.mpr ⟨hb, hNative⟩)
    have hc : u ∈ central := by
      rcases Finset.mem_union.mp hMember with hc | hcap
      · exact hc
      · exact (hn (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hcap)))).elim
    exact Finset.mem_sdiff.mpr ⟨hc, fun hl => hn (Finset.mem_union_right _ (Finset.mem_union_right _ hl))⟩
  · intro hu
    obtain ⟨hc, hl⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp (hP.mpr (Finset.mem_union_left _ hc))
    apply Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hh
    rcases Finset.mem_union.mp hh with hf | hh
    · exact hn (Finset.mem_union_left _ hf)
    · rcases Finset.mem_union.mp hh with hh | hh
      · rcases Finset.mem_union.mp hh with hn' | hcap
        · exact hn (Finset.mem_union_right _ hn')
        · exact Finset.disjoint_left.mp hApart hc hcap
      · exact hl hh

theorem RawWholeFingerGeometry.native_cap_sources_partition {κ τ : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {q : κ → Site 2} {y : κ → ℤ} (I : Finset τ) (foreign : τ → HalfOpenLatticeBox 3)
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < (room i).lower 0)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → (room i).upper 0 < hi)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0) (hSpan : lo < hi)
    (hWidth : ∀ i ∈ I, ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).upper 0 - (foreign i).lower 0)
    (hLower : ∀ i ∈ I, (foreign i).lower 0 = ambient.lower 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ (foreign i).lower 0 - ambient.lower 0)
    (hUpper : ∀ i ∈ I, (foreign i).upper 0 = ambient.upper 0 ∨
      ((capDepth + 1 : ℕ) : ℤ) ≤ ambient.upper 0 - (foreign i).upper 0)
    (hCapLo : lo - ambient.lower 0 ≤ (capDepth : ℤ))
    (hCapHi : ambient.upper 0 - hi ≤ (capDepth : ℤ))
    (oldHeight buffer wing : ℕ) (capHeight : Bool → ℕ)
    (hTotal : ∀ reflected : Bool, ((oldHeight + buffer + capHeight reflected : ℕ) : ℤ) =
      if reflected then ambient.upper 0 - hi else lo - ambient.lower 0)
    {fat : ℤ} (hFat : 0 < fat) :
    let central := ambient.axisSlab 0 lo hi
    let native := Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room))
    let blocked := native ∪ I.biUnion (fun i => (foreign i).finsetCells)
    ∀ A : ExteriorFatChart fat (central.finsetCells \ blocked),
      (central.finsetCells \ blocked) ∪ (Finset.univ.biUnion fun v : BilateralCapIndex A central =>
        (bilateralCapSource A central oldHeight buffer wing capHeight v).finsetCells) = ambient.finsetCells \ blocked := by
  intro central native blocked A
  have hLowerRead := G.cap_sources_of_nativeCentralExterior I foreign hStrictLo hStrictHi hSpan hWidth hLower hUpper
    hCapLo hCapHi false oldHeight buffer wing (capHeight false) (hTotal false) hFat A
  have hUpperRead := G.cap_sources_of_nativeCentralExterior I foreign hStrictLo hStrictHi hSpan hWidth hLower hUpper
    hCapLo hCapHi true oldHeight buffer wing (capHeight true) (hTotal true) hFat A
  rw [bilateralCapSources_union, hLowerRead, hUpperRead]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [← Finset.union_assoc, ← Finset.union_sdiff_distrib, ← Finset.union_sdiff_distrib]
  rw [ambient.axisSlabs_three_cover 0 lo hi hLo hSpan.le hHi]

end ContinuousRectangleTilings
