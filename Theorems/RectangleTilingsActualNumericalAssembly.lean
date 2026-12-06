import Theorems.RectangleTilingsActualPointwiseTagFamilies
import Theorems.RectangleTilingsActualSourceColoring

/-!
# End-to-end assembly from actual regulated data and numerical budgets

The actual private colors, finite selector keys, simultaneous positive
families, continuous equivariant selection, exact owner residuals and
global tiling are constructed. No positive placement, family existence,
charge-balance or continuity certificate is supplied as a premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def actualSourceCarrierBound {I : Type*} [Fintype I] (boxes : I → Box 4)
    (A components Kcompact Krun : ℕ) : ℕ :=
  (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) *
    max (components * (1 + (8 * (actualCoarseChartBound 4 3)^2) * Kcompact)) Krun

theorem four_dimensional_tiling_of_actual_numerical_data
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance G B0 reach margin meshBound base h0 window N fillerL : ℕ}
      (palette : Finset (Box 4)) (macroA macroB : ℕ+) (c : Box 4 → ℤ)
      (_hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
        (c R * macroVariantWeight e) * (volume (expandedBox macroA macroB R e) : ℤ)) = 1)
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (hexcl : ∀ x (tag : MacroCoefficientCopy palette c) phase,
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box macroA macroB) phase reach margin))
      (selected : ∀ tag : MacroCoefficientCopy palette c,
        WholeClassSelectorFamily P (tag.box macroA macroB) (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ tag phase rank x p, WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase)
        phase rank x p (selected tag phase rank x p))
      (_hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
      (_hshift : ∀ tag phase rank g x p, selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
      (_hfinite : ∀ tag phase rank, ∃ S : Finset (Option (WholeClassRunTuple P (tag.box macroA macroB)
        (augmentedRoutingPeriod g0 terminal) base h0 A window N)), ∀ x p, selected tag phase rank x p ∈ S)
      (original : MacroCoefficientCopy palette c → ↥P),
      (∀ (tag : MacroCoefficientCopy palette c) j, (tag.box macroA macroB j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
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
    exists_actual_pointwise_tag_family hV hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance G B0 reach margin meshBound base h0 window N fillerL
    palette macroA macroB c hweights F hexcl selected hvalid hlocal hshift hfinite original
    hmesh hscale hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize
  let boxes := fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB
  let colors := actualSourceColorBound boxes A components
  let bound := actualSourceCarrierBound boxes A components Kcompact Krun
  have hmeshScale (tag : MacroCoefficientCopy palette c) (j : Fin 4) : (boxes tag j : ℕ) ≤ F.scale :=
    (hmesh tag j).trans hscale
  obtain ⟨color, hcolorLocal, hcolorShift, hcolorBound, hcolorProper⟩ :=
    exists_continuous_actual_source_packet_coloring (components := components) F boxes margin hmeshScale hreachUpper hexcl
  have hcolorInj (x : FreeBinaryShift 4) (p : Site 4) : Set.InjOn (color x p)
      (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ) := by
    intro k hk l hl he
    by_contra hn
    have hp := hcolorProper x p p k l hk hl (fun he => hn (congrArg Prod.snd he)) (by
      intro i
      simp only [sub_self, abs_zero]
      exact Nat.cast_nonneg _)
    exact hp he
  have hpointwise (x : FreeBinaryShift 4) (p : Site 4) := gen F boxes hexcl selected hvalid x p original
    MacroCoefficientCopy.negative (color x p) (hcolorBound x p) (hcolorInj x p) hmesh hscale hreach hreachUpper
    hmarginScale hAR hpad hmargin hwidth hcoreWidth budget
  have hcode (tag : MacroCoefficientCopy palette c) :=
    exists_actualRunCandidateCatalogue F (boxes tag) margin (hmeshScale tag) (fun x phase => hexcl x tag phase)
  choose codes hcodes using hcode
  have hlookup (tag : MacroCoefficientCopy palette c) := exists_wholeClassLookupCatalogue (selected tag) (hfinite tag) (codes tag)
  choose catalogue hnone hlookupBound using hlookup
  let keyRadius := reach + 12 * F.scale + (base + augmentedRoutingPeriod g0 terminal + h0)
  obtain ⟨family, hcount, hreal, hmeta, hslotsLocal, hcanonical, hphysical, hcurrent, hl, hs, hindices, _⟩ :=
    exists_actual_coherent_source_family (L := keyRadius) F boxes hexcl selected hlocal hshift codes catalogue hlookupBound hcodes
      hmeshScale (by dsimp only [keyRadius]; omega) (by dsimp only [keyRadius]; omega) hM
      MacroCoefficientCopy.negative color hcolorBound hcolorLocal hcolorShift hcolorProper (by
        intro x p
        obtain ⟨T, hc, hr, hm, hs, _, hd, hv⟩ := hpointwise x p
        exact ⟨T, hc, hr, hm, hs, hd, hv⟩)
  have hproper (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) := (hmeta x p U hU).1
  have hslots (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) :
      ∃ k < colors, U.slot = 3 * k + 1 := by
    obtain ⟨code, hc, he⟩ := (hmeta x p U hU).2.2.2
    exact ⟨color x p code, hcolorBound x p code hc, he⟩
  have hinternal (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) : G ≤ U.internal_margin :=
    ((hmeta x p U hU).2.2.1).symm.le
  have hcoreSize : 3 * F.scale + (base + augmentedRoutingPeriod g0 terminal + h0) ≤ 11 * F.scale := by omega
  exact F.hasContinuousTiling_of_actual_tagged_family palette P macroA macroB c hweights hmesh hscale
    (by have hp := F.scale_pos; nlinarith) hexcl selected hvalid hP (Nat.mul_pos hg0 ht) hM hcoreSize family le_rfl
    (fun x p U hU => hreal x p U.center ((family x p).center_mem hU)) hproper hslots hindices hinternal
    budget.near budget.clear budget.guard budget.budget hcanonical hcount hl hs hphysical hcurrent filler hfillerSize

end ContinuousRectangleTilings
