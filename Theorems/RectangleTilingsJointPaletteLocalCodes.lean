import Theorems.RectangleTilingsDirectionalResidualTranslation
import Theorems.RectangleTilingsCoherentPositivePaletteSelection

/-!
# Finite local codes for the actual joint private colors

Candidate descriptors admit a global finite catalogue at each fixed
regulated scale. Restricting bounded private colors to that catalogue on
a finite relative cube gives a finite, locally constant, equivariant key.
This catalogue is used for coherent selection only; physical carrier-count
and bounded-width constants continue to be chosen before `G` and scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem exists_jointPalettePotentialCatalogue
    {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin)) :
    ∃ catalogue : Finset ℕ, ∀ x p,
      jointPalettePotentialRequests F R reach margin components vertices x p ⊆ catalogue := by
  obtain ⟨old, hold⟩ := exists_actualRunCandidateCatalogue F R margin hmesh hexcl
  refine ⟨old.biUnion (fun k => (Finset.univ : Finset (JointPaletteDecoration components vertices)).image
    (decoratedPaletteCode k)), ?_⟩
  intro x p k hk
  obtain ⟨code, hc, hk⟩ := Finset.mem_biUnion.mp hk
  exact Finset.mem_biUnion.mpr ⟨code, hold x p hc, hk⟩

theorem exists_taggedRunRequestCatalogue {v : ℕ}
    (requests : Fin v → FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (hcatalogue : ∀ variant, ∃ S : Finset ℕ, ∀ x p, requests variant x p ⊆ S) :
    ∃ catalogue : Finset ℕ, ∀ x p, taggedRunRequests requests x p ⊆ catalogue := by
  choose S hS using hcatalogue
  refine ⟨Finset.univ.biUnion (fun variant => (S variant).image (taggedRunRequestCode variant)), ?_⟩
  intro x p code hc
  obtain ⟨variant, _, hc⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨old, hold, rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_biUnion.mpr ⟨variant, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨old, hS variant x p hold, rfl⟩⟩

abbrev ColoredRequestLocalCode (window : ℕ) (catalogue : Finset ℕ) (colors : ℕ) :=
  ↥(latticeCube 4 window) → ↥catalogue → Option (Fin colors)

def coloredRequestLocalCode
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) : ColoredRequestLocalCode window catalogue colors :=
  fun delta code => if h : code.val ∈ requests x (p + delta.val) then
    some ⟨color x (p + delta.val) code.val, hbound x _ _ h⟩ else none

theorem coloredRequestLocalCode_isLocallyConstant
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (hrequests : ∀ p, IsLocallyConstant (fun x => requests x p))
    (hcolor : ∀ p k, IsLocallyConstant (fun x => color x p k)) (p : Site 4) :
    IsLocallyConstant (fun x => coloredRequestLocalCode requests color window colors catalogue hbound x p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hr (delta : ↥(latticeCube 4 window)) : ∀ᶠ y in 𝓝 x,
      requests y (p + delta.val) = requests x (p + delta.val) := (hrequests _).eventually_eq x
  have hc (delta : ↥(latticeCube 4 window)) (code : ↥catalogue) : ∀ᶠ y in 𝓝 x,
      color y (p + delta.val) code.val = color x (p + delta.val) code.val := (hcolor _ _).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hr, Filter.eventually_all.mpr
    (fun delta => Filter.eventually_all.mpr (hc delta))] with y hy hyc
  funext delta code
  simp only [coloredRequestLocalCode, hy delta, hyc delta code]

theorem coloredRequestLocalCode_translate
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (hrequests : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcolor : ∀ g x p k, color (shiftFree g x) (g + p) k = color x p k)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    coloredRequestLocalCode requests color window colors catalogue hbound (shiftFree g x) (g + p) =
      coloredRequestLocalCode requests color window colors catalogue hbound x p := by
  funext delta code
  have hp : g + p + delta.val = g + (p + delta.val) := by abel
  simp only [coloredRequestLocalCode, hp, hrequests, hcolor]

theorem coloredRequestLocalCode_readback
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : coloredRequestLocalCode requests color window colors catalogue hbound x p =
      coloredRequestLocalCode requests color window colors catalogue hbound y q)
    (delta : ↥(latticeCube 4 window)) (code : ↥catalogue)
    (hx : code.val ∈ requests x (p + delta.val)) :
    code.val ∈ requests y (q + delta.val) ∧
      color x (p + delta.val) code.val = color y (q + delta.val) code.val := by
  have h := congrFun (congrFun he delta) code
  by_cases hy : code.val ∈ requests y (q + delta.val)
  · rw [coloredRequestLocalCode, dif_pos hx, coloredRequestLocalCode, dif_pos hy] at h
    exact ⟨hy, congrArg (fun k : Fin colors => k.val) (Option.some.inj h)⟩
  · rw [coloredRequestLocalCode, dif_pos hx, coloredRequestLocalCode, dif_neg hy] at h
    cases h

end ContinuousRectangleTilings
