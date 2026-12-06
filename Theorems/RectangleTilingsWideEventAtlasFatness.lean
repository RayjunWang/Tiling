import Theorems.RectangleTilingsLiteralLeadAtlas
import Theorems.RectangleTilingsForeignPaddingSeparation

/-! Upgrade literal native cuts to the late atlas fatness from the physical margins. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
noncomputable section

namespace ContinuousRectangleTilings

/-- A node containing the actual physical footprint inherits its literal
wall contacts. Any other endpoint remains fat by the physical clearance
minus the actual enlargement, with no new phase requirement. -/
theorem coarseAtlasCuts_strengthen_of_raw_growth
    (B F R : HalfOpenLatticeBox 3) (phase : Site 3)
    (mesh oldFat fat : ℕ) (growth : ℤ) (hFat : 0 < fat)
    (hFR : F.IsNestedIn R) (hRB : R.IsNestedIn B)
    (hWidth : ∀ j, (fat : ℤ) ≤ R.upper j - R.lower j)
    (hGrowth : ∀ j, F.lower j - R.lower j ≤ growth ∧ R.upper j - F.upper j ≤ growth)
    (hRaw : ∀ j, (F.lower j = B.lower j ∨ growth + (fat : ℤ) ≤ F.lower j - B.lower j) ∧
      (F.upper j = B.upper j ∨ growth + (fat : ℤ) ≤ B.upper j - F.upper j))
    (hCut : ∀ j, IsCoarseAtlasCut B phase mesh oldFat j (R.lower j) ∧
      IsCoarseAtlasCut B phase mesh oldFat j (R.upper j)) :
    ∀ j, IsCoarseAtlasCut B phase mesh fat j (R.lower j) ∧
      IsCoarseAtlasCut B phase mesh fat j (R.upper j) := by
  intro j
  have hPos := Int.natCast_pos.mpr hFat
  have hR := hRB j
  have hF := hFR j
  have hW := hWidth j
  have hg := hGrowth j
  have hl : R.lower j = B.lower j ∨ B.lower j + (fat : ℤ) ≤ R.lower j := by
    rcases (hRaw j).1 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hu : R.upper j = B.upper j ∨ R.upper j + (fat : ℤ) ≤ B.upper j := by
    rcases (hRaw j).2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  constructor
  · rcases hl with h | h
    · exact Or.inl h
    · rcases (hCut j).1 with hwall | hwall | hphase
      · exact Or.inl hwall
      · omega
      · exact Or.inr (Or.inr ⟨hphase.1, h, by omega⟩)
  · rcases hu with h | h
    · exact Or.inr (Or.inl h)
    · rcases (hCut j).2 with hwall | hwall | hphase
      · omega
      · exact Or.inr (Or.inl hwall)
      · exact Or.inr (Or.inr ⟨hphase.1, by omega, h⟩)

/-- The late raw-node spacing allowance is independent of the earlier
native aperture, and applies to every bounded subenclosure of the
actual guard family. -/
theorem nativeEnclosures_separated_of_raw_clearance {V : Type}
    (F R G : V → HalfOpenLatticeBox 3) (growth clearance margin : ℤ)
    (hRaw : Pairwise fun v u => (F v).SeparatedBy (F u) clearance)
    (hNest : ∀ v, (R v).IsNestedIn (G v))
    (hGrowth : ∀ v j, (F v).lower j - (G v).lower j ≤ growth ∧
      (G v).upper j - (F v).upper j ≤ growth)
    (hClear : margin + growth + growth ≤ clearance) :
    Pairwise fun v u => (R v).SeparatedBy (R u) margin := by
  intro v u hne
  apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions ((hRaw hne).lower_gap hClear)
  · intro j
    have h := hNest v j
    have hg := hGrowth v j
    exact ⟨by omega, by omega⟩
  · intro j
    have h := hNest u j
    have hg := hGrowth u j
    exact ⟨by omega, by omega⟩

end ContinuousRectangleTilings
