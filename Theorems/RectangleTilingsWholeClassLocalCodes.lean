import Theorems.RectangleTilingsActualSelectedEdgeCatalogue

/-!
# Finite local codes retaining actual selected whole-class tuples

Only finitely many descriptor lookups occur in a fixed candidate catalogue.
Their selected values lie in a finite union of the selector's finite ranges.
Recording those values in the source key proves exact tuple readback without
assuming that every local selector factors through the coarse chart alone.
The catalogue is used for selection after scale, never for packet bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)

def wholeClassLookupValue (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) :
    Option (WholeClassRunTuple P R M base h0 A window N) :=
  match decodeRunCandidateCoordinates R code with
  | none => none
  | some c => selected c.sourcePhase c.rank x (p + c.source.lower)

theorem wholeClassLookupValue_isLocallyConstant
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (p : Site 4) (code : ℕ) :
    IsLocallyConstant (fun x => wholeClassLookupValue selected x p code) := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [wholeClassLookupValue, hc]; exact IsLocallyConstant.const none
  | some c => simpa only [wholeClassLookupValue, hc] using hlocal c.sourcePhase c.rank (p + c.source.lower)

theorem wholeClassLookupValue_translate
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) :
    wholeClassLookupValue selected (shiftFree g x) (g + p) code = wholeClassLookupValue selected x p code := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [wholeClassLookupValue, hc]
  | some c =>
    simp only [wholeClassLookupValue, hc]
    rw [show g + p + c.source.lower = g + (p + c.source.lower) by abel, hshift]

theorem exists_wholeClassLookupCatalogue
    (hcatalogue : ∀ phase rank, ∃ S : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      ∀ x p, selected phase rank x p ∈ S) (codes : Finset ℕ) :
    ∃ catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      none ∈ catalogue ∧ ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue := by
  have hex (code : ↥codes) : ∃ S : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      ∀ x p, wholeClassLookupValue selected x p code.val ∈ S := by
    cases hc : decodeRunCandidateCoordinates R code.val with
    | none => exact ⟨{none}, by intro x p; simp only [wholeClassLookupValue, hc, Finset.mem_singleton]⟩
    | some c =>
      obtain ⟨S, hS⟩ := hcatalogue c.sourcePhase c.rank
      refine ⟨S, ?_⟩
      intro x p
      simpa only [wholeClassLookupValue, hc] using hS x (p + c.source.lower)
  choose S hS using hex
  refine ⟨insert none (Finset.univ.biUnion S), Finset.mem_insert_self _ _, ?_⟩
  intro x p code hc
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨code, hc⟩, Finset.mem_univ _, hS ⟨code, hc⟩ x p⟩)

abbrev WholeClassLookupCode (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N))) := ↥codes → ↥catalogue

def wholeClassLookupCode (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (x : FreeBinaryShift 4) (p : Site 4) : WholeClassLookupCode codes catalogue :=
  fun code => ⟨wholeClassLookupValue selected x p code.val, hbound x p code.val code.property⟩

theorem wholeClassLookupCode_isLocallyConstant (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (p : Site 4) :
    IsLocallyConstant (fun x => wholeClassLookupCode selected codes catalogue hbound x p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hf (code : ↥codes) : ∀ᶠ y in 𝓝 x,
      wholeClassLookupValue selected y p code.val = wholeClassLookupValue selected x p code.val :=
    (wholeClassLookupValue_isLocallyConstant selected hlocal p code.val).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hf] with y hy
  funext code
  exact Subtype.ext (hy code)

theorem wholeClassLookupCode_translate (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    wholeClassLookupCode selected codes catalogue hbound (shiftFree g x) (g + p) =
      wholeClassLookupCode selected codes catalogue hbound x p := by
  funext code
  exact Subtype.ext (wholeClassLookupValue_translate selected hshift g x p code.val)

theorem wholeClassLookupCode_readback (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) {c : RunCandidateCoordinates R}
    (hdecode : decodeRunCandidateCoordinates R code = some c) :
    selected c.sourcePhase c.rank x (p + c.source.lower) = selected c.sourcePhase c.rank y (q + c.source.lower) := by
  have hh := congrArg Subtype.val (congrFun he ⟨code, hc⟩)
  simpa only [wholeClassLookupCode, wholeClassLookupValue, hdecode] using hh

end

theorem actualWholeClassSelectorFamily_finite_ranges
    {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2 * meshBound ≤ base) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    let selected := actualWholeClassSelectorFamily F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM
    ∀ phase rank, ∃ catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A
      (reach + 5 * F.scale) (actualCoarseChartBound 4 (4 + A)))), ∀ x p, selected phase rank x p ∈ catalogue := by
  dsimp only
  intro phase rank
  exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
    hscale hreachScale hP original hAR hM phase rank).choose_spec.2.2.2

end ContinuousRectangleTilings
