import Theorems.RectangleTilingsActualSelectedCorePadding

/-!
# Literal all-phase macrocurrent with signed coefficient-copy tags

An integer macro coefficient is represented by finitely many distinct
outer tags, each of sign +1 or -1. These tags remain distinct even when
their physical macrobox and their natural request descriptor coincide.
The exact merged phase intersections, with every literal cell charge,
sum to the original owner charge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def integerCopySign (z : ℤ) : ℤ := if z < 0 then -1 else 1

theorem sum_integerCopySigns (z : ℤ) : (∑ _k : Fin z.natAbs, integerCopySign z) = z := by
  by_cases hz : z < 0
  · simp [integerCopySign, hz, abs_of_neg hz]
  · simp [integerCopySign, hz, abs_of_nonneg (le_of_not_gt hz)]

theorem sum_signedCoefficientCopies {A : Type*} [AddCommGroup A] (z : ℤ) (a : A) :
    (∑ _k : Fin z.natAbs, integerCopySign z • a) = z • a := by
  rw [← Finset.sum_smul, sum_integerCopySigns]

/-- Original palette type, independent a/b side variant, and one signed
copy of its fixed integer coefficient. -/
abbrev MacroCoefficientCopy {d : ℕ} (palette : Finset (Box d)) (c : Box d → ℤ) :=
  Σ index : ↥palette × MacroVariant d, Fin (c index.1.val * macroVariantWeight index.2).natAbs

def MacroCoefficientCopy.box {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) (a b : ℕ+) : Box d :=
  expandedBox a b tag.1.1.val tag.1.2

def MacroCoefficientCopy.coefficient {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : ℤ := c tag.1.1.val * macroVariantWeight tag.1.2

def MacroCoefficientCopy.sign {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : ℤ := integerCopySign tag.coefficient

def MacroCoefficientCopy.outerRequestCode {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) (inner : ℕ) : ℕ :=
  taggedRunRequestCode (Fintype.equivFin (MacroCoefficientCopy palette c) tag) inner

theorem macroCoefficient_outerRequestCode_injective {d : ℕ} {palette : Finset (Box d)}
    {c : Box d → ℤ} :
    Function.Injective (fun p : MacroCoefficientCopy palette c × ℕ => p.1.outerRequestCode p.2) := by
  intro a b h
  have hp : (Fintype.equivFin (MacroCoefficientCopy palette c) a.1, a.2) =
      (Fintype.equivFin (MacroCoefficientCopy palette c) b.1, b.2) := Encodable.encode_injective h
  have ht : a.1 = b.1 :=
    (Fintype.equivFin (MacroCoefficientCopy palette c)).injective (congrArg Prod.fst hp)
  have hi : a.2 = b.2 := congrArg (fun p : Fin (Fintype.card (MacroCoefficientCopy palette c)) × ℕ => p.2) hp
  exact Prod.ext ht hi

theorem sum_finite_signed_copies {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (Phase : ι → Type*) [∀ i, Fintype (Phase i)] (coefficient : ι → ℤ)
    (current : ∀ i, Phase i → A) :
    (∑ tag : (Σ i : ι, Fin (coefficient i).natAbs), ∑ phase : Phase tag.1,
      integerCopySign (coefficient tag.1) • current tag.1 phase) =
      ∑ i : ι, ∑ phase : Phase i, coefficient i • current i phase := by
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k : Fin (coefficient i).natAbs, ∑ phase : Phase i,
    integerCopySign (coefficient i) • current i phase) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro phase _
  exact sum_signedCoefficientCopies (coefficient i) (current i phase)

theorem sum_macroCoefficientCopies {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (current : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) → A) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      tag.sign • current tag.1.1.val tag.1.2 phase) =
      ∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
        (c R * macroVariantWeight e) • current R e phase := by
  have h := sum_finite_signed_copies
    (fun index : ↥palette × MacroVariant d => Offset (expandedBox a b index.1.val index.2))
    (fun index => c index.1.val * macroVariantWeight index.2)
    (fun index phase => current index.1.val index.2 phase)
  change (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
    tag.sign • current tag.1.1.val tag.1.2 phase) =
      ∑ index : ↥palette × MacroVariant d, ∑ phase : Offset (expandedBox a b index.1.val index.2),
        (c index.1.val * macroVariantWeight index.2) • current index.1.val index.2 phase at h
  rw [Fintype.sum_prod_type] at h
  exact h.trans (Finset.sum_coe_sort palette (fun R =>
    ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
      (c R * macroVariantWeight e) • current R e phase))

/-- The full signed merged current, with literal finite intersections and
one separate outer identity for every integer coefficient copy. -/
theorem signed_copy_mergedRegion_charge {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
      Site d → Fin d → Prop) (S : Finset (Site d)) (charge : Site d → A) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ q ∈ mergedRegionClasses (tag.box a b) phase (marks tag.1.1.val tag.1.2 phase) S,
        tag.sign • (∑ u ∈ mergedRegionPiece (tag.box a b) phase
          (marks tag.1.1.val tag.1.2 phase) S q, charge u)) = ∑ u ∈ S, charge u := by
  have hcopy := sum_macroCoefficientCopies palette a b c
    (fun R e phase => ∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) S,
      ∑ u ∈ mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) S q, charge u)
  simp only [Finset.smul_sum] at hcopy
  have hcurrent := signed_mergedRegion_charge palette a b c hweights marks S charge
  simp only [Finset.smul_sum] at hcurrent
  simpa only [Finset.smul_sum] using hcopy.trans hcurrent

theorem signed_copy_mergedRegion_rectangleCharge {d : ℕ}
    (palette P : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
      Site d → Fin d → Prop) (S : Finset (Site d)) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ q ∈ mergedRegionClasses (tag.box a b) phase (marks tag.1.1.val tag.1.2 phase) S,
        tag.sign • finiteRegionCharge P (mergedRegionPiece (tag.box a b) phase
          (marks tag.1.1.val tag.1.2 phase) S q)) = finiteRegionCharge P S := by
  exact signed_copy_mergedRegion_charge palette a b c hweights marks S _

/-- Volume gcd one supplies coefficients whose signed-copy current is
exact on every actual coarse owner, for every physical marked phase grid. -/
theorem VolumeGCDOne.exists_tagged_actual_macrocurrent {d : ℕ} {palette : Finset (Box d)}
    (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ (a b : ℕ+), 2 * (a : ℤ) - (b : ℤ) = 1 →
      ∀ {nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
        (reach margin : ℕ) (reference : Site d),
      let S := runGeometryCells (F.boxAt x reference)
      (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
        ∑ q ∈ mergedRegionClasses (tag.box a b) phase
          (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin) S,
          tag.sign • finiteRegionCharge palette (mergedRegionPiece (tag.box a b) phase
            (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin) S q)) =
          finiteRegionCharge palette S := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  refine ⟨c, fun a b hab nearFactor gap F x reach margin reference => ?_⟩
  exact signed_copy_mergedRegion_rectangleCharge palette palette a b c (hc a b hab)
    (fun R e phase => MacroGridFaceMarked (F.boxAt x) (expandedBox a b R e) phase reach margin) _

end ContinuousRectangleTilings
