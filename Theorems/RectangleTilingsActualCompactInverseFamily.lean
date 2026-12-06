import Theorems.RectangleTilingsActualCompactAtlasPadding

/-!
# Actual endpoint refinement of signed compact inverse families

The junction is selected from the genuine enlarged coarse endpoint atlas.
All other planes are outside the entire reserved inverse collar. Thus an
inverse component has at most three actual cuts and inherits the fixed
endpoint padding needed for its own actual atomic stratum.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_actualCompactAtlasJunction {nearFactor gap width reserve A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (hC : ∀ i, C.lower i < C.upper i)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hnear : 2 * A ≤ nearFactor) (hbudget : 2 * reserve + width ≤ gap) :
    ∃ g : Site 4, (∀ i, g i ∈ actualEndpointLevels F x A C.lower i) ∧
      ∀ i level, level ∈ actualEndpointLevels F x A C.lower i → level ≠ g i →
        level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level := by
  have hex (i : Fin 4) : ∃ g ∈ actualEndpointLevels F x A C.lower i,
      ∀ level ∈ actualEndpointLevels F x A C.lower i, level ≠ g →
        level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level := by
    have hsep : ∀ a ∈ actualEndpointLevels F x A C.lower i,
        ∀ b ∈ actualEndpointLevels F x A C.lower i, a ≠ b → (gap : ℤ) < |a - b| :=
      fun _ ha _ hb hn => actualEndpointLevels_separated F x A C.lower hnear i ha hb hn
    by_cases hc : ∃ g ∈ actualEndpointLevels F x A C.lower i, C.lower i < g ∧ g < C.upper i
    · obtain ⟨g, hg, hgc⟩ := hc
      exact ⟨g, hg, crossed_endpoint_isolates_other_levels _ _ _ g gap width reserve hg hgc
        (hwidth i) hbudget hsep⟩
    · obtain ⟨lo, hi, hatom, hlo, hlp, hph, hhi⟩ := exists_actualEndpointAtom F x A C.lower i
      have hUpper : C.upper i ≤ hi := by
        by_contra hn
        exact hc ⟨hi, hatom.upper_mem, hph, by omega⟩
      obtain ⟨g, hg, _, hf⟩ := finiteEndpointAtom_nearest_boundary_isolates
        _ lo hi (C.lower i) (C.upper i) gap width reserve hatom
        (hatom.width_gt_gap F x A C.lower hnear i) ⟨hlp, (hC i).le, hUpper⟩
        (hwidth i) hbudget hsep
      exact ⟨g, hg, hf⟩
  choose g hg hf using hex
  exact ⟨g, hg, hf⟩

theorem actualCompactAtlasJunction_workBox {nearFactor gap width reserve A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ)
    (hA : 2 ≤ A) (_hc : 0 ≤ collar) (hreserve : collar ≤ (reserve : ℤ))
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : 2 * reserve + width ≤ gap)
    (hf : ∀ i level, level ∈ actualEndpointLevels F x A C.lower i → level ≠ g i →
      level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level) :
    ActualJunctionWorkBox F x A C.lower g (compactPacketWorkBox C collar) := by
  constructor
  · intro u hu i
    have hi := hu i
    change C.lower i - collar ≤ u i ∧ u i < C.upper i + collar at hi
    have hw := hwidth i
    have hb : 2 * (reserve : ℤ) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
    have hgap : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by
      have hh : gap ≤ 2 * F.scale := by have hh := F.gap_lt_width; omega
      exact_mod_cast hh
    have hA' : (2 : ℤ) ≤ A := by exact_mod_cast hA
    have hs : (0 : ℤ) ≤ F.scale := Nat.cast_nonneg _
    have he : 2 * (F.scale : ℤ) ≤ (A : ℤ) * (F.scale : ℤ) := by nlinarith
    have hwp : (0 : ℤ) ≤ width := Nat.cast_nonneg _
    rw [abs_le]
    change -((A : ℤ) * (F.scale : ℤ)) ≤ u i - C.lower i ∧
      u i - C.lower i ≤ (A : ℤ) * (F.scale : ℤ)
    constructor <;> omega
  · intro i level hl hn
    rcases hf i level hl hn with h | h
    · left
      change level ≤ C.lower i - collar
      omega
    · right
      change C.upper i + collar ≤ level
      omega

theorem isFatCompactGrid_translate_of_atlas_avoidance {nearFactor gap A : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (R : ↥P) (g : Site 4) (depth : ℤ)
    (hg : ∀ i, g i ∈ actualEndpointLevels F x A C.lower i)
    (hwidth : ∀ i, depth ≤ C.upper i - C.lower i)
    (hdiv : ∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i)
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x A C.lower i →
      depth ≤ |C.lower i - level| ∧ depth ≤ |C.upper i - level|) :
    IsFatCompactGrid depth R (C.translate (-g)) := by
  intro i
  have ha := havoid i (g i) (hg i)
  have he : (C.translate (-g)).upper i - (C.translate (-g)).lower i = C.upper i - C.lower i := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    ring
  rw [he]
  refine ⟨hwidth i, hdiv i, ?_, ?_⟩
  · intro _
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using ha.1
  · intro _
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using ha.2

theorem compactInverseComponent_actual_cuts_subset {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + collar ≤ C.lower i ∨ C.upper i + collar ≤ level) :
    actualCoreCuts F x B ⊆ Finset.univ.filter (B.translate (-g)).CrossesZero := by
  intro i hi
  obtain ⟨_, level, hl, hcross⟩ := Finset.mem_filter.mp hi
  have hl' := compactComponent_atlas_subset F x C B collar hc hwidth hbudget hn i hl
  have he : level = g i := by
    by_contra hne
    have hb := hn i
    rcases hf i level hl' hne with h | h <;>
      simp only [compactPacketWorkBox] at hb <;> omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [HalfOpenLatticeBox.CrossesZero, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
  constructor <;> omega

theorem compactInverseComponent_actual_cuts_card_le_three {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + collar ≤ C.lower i ∨ C.upper i + collar ≤ level)
    (hmiss : ∃ j, ¬ (B.translate (-g)).CrossesZero j) :
    (actualCoreCuts F x B).card ≤ 3 :=
  (Finset.card_le_card (compactInverseComponent_actual_cuts_subset F x C B g collar hc hwidth hbudget hn hf)).trans
    (HalfOpenLatticeBox.crossesZeroCount_le_three hmiss)

/-- Literal contact with the selected plane is retained. Every positive
endpoint gap, including against foreign actual planes, is at least `a`. -/
theorem compactInverseComponent_actual_endpoint_padding {nearFactor gap width reserve : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (R : ↥P) (collar a : ℤ)
    (hc : 0 ≤ collar) (ha : 0 ≤ a) (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hfat : IsFatCompactGrid a R (B.translate (-g)))
    (hreserve : collar + a ≤ (reserve : ℤ))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (B.lower i = level ∨ a ≤ |B.lower i - level|) ∧
        (B.upper i = level ∨ a ≤ |B.upper i - level|) := by
  intro i level hl
  have hl' := compactComponent_atlas_subset F x C B collar hc hwidth hbudget hn i hl
  by_cases he : level = g i
  · subst level
    have hp := (hfat i).2.2
    constructor
    · by_cases hz : B.lower i = g i
      · exact Or.inl hz
      · right
        have hh : (B.translate (-g)).lower i ≠ 0 := by
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
          omega
        simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using hp.1 hh
    · by_cases hz : B.upper i = g i
      · exact Or.inl hz
      · right
        have hh : (B.translate (-g)).upper i ≠ 0 := by
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
          omega
        simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using hp.2 hh
  · have hb := hn i
    change C.lower i - collar ≤ B.lower i ∧ B.lower i ≤ B.upper i ∧ B.upper i ≤ C.upper i + collar at hb
    rcases hf i level hl' he with hf | hf
    · constructor <;> right <;> rw [abs_of_nonneg (by omega)] <;> omega
    · constructor <;> right <;> rw [abs_of_nonpos (by omega)] <;> omega

theorem ActualAtomicStratum.source_endpoints_padded_of_zero_or_avoidance
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap}
    {x : FreeBinaryShift 4} {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (padding : ℤ)
    (hwidth : ∀ i, padding ≤ B.upper i - B.lower i)
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (B.lower i = level ∨ padding ≤ |B.lower i - level|) ∧
        (B.upper i = level ∨ padding ≤ |B.upper i - level|)) :
    BoxEndpointsPadded B S.box padding := by
  apply boxEndpointsPadded_of_outer_gaps S.nested hwidth
  intro i
  by_cases hi : i ∈ cuts
  · exact ⟨Or.inl (S.cut_interval i hi).1.symm, Or.inl (S.cut_interval i hi).2.symm⟩
  · have hl := (havoid i _ (S.free_atom i hi).lower_mem).1
    have hu := (havoid i _ (S.free_atom i hi).upper_mem).2
    have hn := S.nested i
    constructor
    · rcases hl with he | hl
      · exact Or.inl he
      · right
        rw [abs_of_nonneg (by omega)] at hl
        omega
    · rcases hu with he | hu
      · exact Or.inl he
      · right
        rw [abs_of_nonpos (by omega)] at hu
        omega

end ContinuousRectangleTilings
