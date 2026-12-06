import Theorems.RectangleTilingsActualNumericalAssembly

/-!
# End-to-end canonical assembly on actual regulated geometry

The shared whole-class selectors, all original-run routes and their
finite lookup catalogues are constructed canonically. The theorem now
requires only macro arithmetic, actual regulated exclusion, explicit
numerical room bounds and the terminal directional filler.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem four_dimensional_tiling_of_canonical_regulated_data
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance G B0 reach margin meshBound base h0 fillerL : ℕ}
      (palette : Finset (Box 4)) (macroA macroB : ℕ+) (c : Box 4 → ℤ)
      (_hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
        (c R * macroVariantWeight e) * (volume (expandedBox macroA macroB R e) : ℤ)) = 1)
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (_hexcl : ∀ x (tag : MacroCoefficientCopy palette c) phase,
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box macroA macroB) phase reach margin))
      (original : MacroCoefficientCopy palette c → ↥P),
      (∀ (tag : MacroCoefficientCopy palette c) j, h0 ≤ (tag.box macroA macroB j : ℕ)) →
      (∀ (tag : MacroCoefficientCopy palette c) j, (tag.box macroA macroB j : ℕ) ≤ meshBound) →
      2 * meshBound ≤ base → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → reach ≤ A * F.scale → margin ≤ F.scale →
      (∀ tag j, ((original tag).val j : ℤ) ∣ (tag.box macroA macroB j : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width → width ≤ 3 * F.scale →
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun
        (actualSourceColorBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB) A components)
        pitch clearance G B0 →
      DirectionalFillerAt P terminal 3 g0
        (actualCoarseChartBound 4 14 * actualSourceCarrierBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB)
          A components Kcompact Krun) B0 G fillerL →
      fillerL ≤ gap → HasContinuousTiling P := by
  obtain ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, gen⟩ :=
    four_dimensional_tiling_of_actual_numerical_data hV hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance G B0 reach margin meshBound base h0 fillerL
    palette macroA macroB c hweights F hexcl original hminmesh hmesh hmeshBase hscale
    hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize
  have h0pos : 0 < h0 := hg0.trans_le (ha.trans (hdepth.trans hpad))
  have hMg : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hmeshScale (tag : MacroCoefficientCopy palette c) (j : Fin 4) :
      (tag.box macroA macroB j : ℕ) ≤ F.scale := (hmesh tag j).trans hscale
  let selected := fun tag : MacroCoefficientCopy palette c =>
    actualWholeClassSelectorFamily F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  have hspec (tag : MacroCoefficientCopy palette c) :=
    actualWholeClassSelectorFamily_spec F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  have hfinite (tag : MacroCoefficientCopy palette c) :=
    actualWholeClassSelectorFamily_finite_ranges F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  exact gen palette macroA macroB c hweights F hexcl selected
    (fun tag => (hspec tag).1) (fun tag => (hspec tag).2.1) (fun tag => (hspec tag).2.2)
    hfinite original hmesh hscale hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize

end ContinuousRectangleTilings
