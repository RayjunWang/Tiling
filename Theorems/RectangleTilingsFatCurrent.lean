import Theorems.RectangleTilingsMacroFatness
import Mathlib.Logic.Equiv.Sum

/-!
# Signed currents after replacing phase grids by fat hull classes

The quotient classes of the completed grid merging give an exact partition
of physical lattice sites. Under the regulated hypotheses their fibers
are precisely the fat rectangular carriers already constructed. Finite
regions split into finitely many such fibers, so signed all-phase weights
preserve every additive cell charge, without a positivity assumption.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def macroMergeSetoid {d : ℕ} (mark : Site d → Fin d → Prop) : Setoid (Site d) where
  r := MacroMergeEquivalent mark
  iseqv := ⟨MacroMergeEquivalent.refl mark, fun h => h.symm, fun h k => h.trans k⟩

abbrev MacroMergedClass {d : ℕ} (mark : Site d → Fin d → Prop) := Quotient (macroMergeSetoid mark)

def macroMergedClass {d : ℕ} (mark : Site d → Fin d → Prop) (u : Site d) : MacroMergedClass mark :=
  Quotient.mk (macroMergeSetoid mark) u

theorem macroMergedClass_eq_iff {d : ℕ} (mark : Site d → Fin d → Prop) (u v : Site d) :
    macroMergedClass mark u = macroMergedClass mark v ↔ MacroMergeEquivalent mark u v :=
  Quotient.eq

def mergedGridClassAt {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (u : Site d) : MacroMergedClass mark :=
  macroMergedClass mark (periodicGridEquiv R phase u).1

def mergedGridFiber {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (q : MacroMergedClass mark) : Set (Site d) :=
  {u | mergedGridClassAt R phase mark u = q}

/-- Each phase remains an actual disjoint partition after merging. -/
def mergedGridPartitionEquiv {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) :
    Site d ≃ Σ q : MacroMergedClass mark, ↥(mergedGridFiber R phase mark q) :=
  (Equiv.sigmaFiberEquiv (mergedGridClassAt R phase mark)).symm

theorem mergedGrid_unique_cover {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (u : Site d) :
    ∃! q : MacroMergedClass mark, u ∈ mergedGridFiber R phase mark q := by
  exact ⟨mergedGridClassAt R phase mark u, rfl, fun _ h => h.symm⟩

theorem grid_index_in_block_iff_mem_carrier {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (u : Site d) :
    B.Contains (periodicGridEquiv R phase u).1 ↔ u ∈ (macroCarrierBox R phase B).cells := by
  have hu := (periodicGridEquiv R phase).symm_apply_apply u
  rw [periodicGridEquiv_symm_apply] at hu
  constructor
  · intro hk i
    have hki := hk i
    have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
    have ho0 : 0 ≤ (((periodicGridEquiv R phase u).2 i).val : ℤ) := Nat.cast_nonneg _
    have ho : (((periodicGridEquiv R phase u).2 i).val : ℤ) < (R i : ℤ) := by
      exact_mod_cast ((periodicGridEquiv R phase u).2 i).isLt
    have hui := congrFun hu i
    change (offsetVector phase i + (periodicGridEquiv R phase u).1 i * (R i : ℤ)) +
      (((periodicGridEquiv R phase u).2 i).val : ℤ) = u i at hui
    have hlo := mul_le_mul_of_nonneg_right hki.1 hpos.le
    have hhi := mul_le_mul_of_nonneg_right hki.2 hpos.le
    change offsetVector phase i + B.lower i * (R i : ℤ) ≤ u i ∧
      u i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ)
    constructor <;> nlinarith
  · intro hp i
    have hpi := hp i
    have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
    have ho0 : 0 ≤ (((periodicGridEquiv R phase u).2 i).val : ℤ) := Nat.cast_nonneg _
    have ho : (((periodicGridEquiv R phase u).2 i).val : ℤ) < (R i : ℤ) := by
      exact_mod_cast ((periodicGridEquiv R phase u).2 i).isLt
    have hui := congrFun hu i
    change (offsetVector phase i + (periodicGridEquiv R phase u).1 i * (R i : ℤ)) +
      (((periodicGridEquiv R phase u).2 i).val : ℤ) = u i at hui
    change offsetVector phase i + B.lower i * (R i : ℤ) ≤ u i ∧
      u i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ) at hpi
    constructor
    · by_contra hbad
      have hstep := mul_le_mul_of_nonneg_right
        (show (periodicGridEquiv R phase u).1 i + 1 ≤ B.lower i by omega) hpos.le
      nlinarith
    · by_contra hbad
      have hstep := mul_le_mul_of_nonneg_right
        (show B.upper i + 1 ≤ (periodicGridEquiv R phase u).1 i by omega) hpos.le
      nlinarith

theorem mergedGridFiber_eq_carrier {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (center : Site d) (B : MacroIndexBlock d)
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) :
    mergedGridFiber R phase mark (macroMergedClass mark center) = (macroCarrierBox R phase B).cells := by
  ext u
  change macroMergedClass mark (periodicGridEquiv R phase u).1 = macroMergedClass mark center ↔ _
  rw [macroMergedClass_eq_iff, ← grid_index_in_block_iff_mem_carrier]
  exact ⟨fun h => (hclass _).mpr h.symm, fun h => ((hclass _).mp h).symm⟩

/-- The quotient fibers in the physical partition really are fat carriers. -/
theorem RegulatedFaceFamily.mergedGridFiber_fat
    {d nearFactor gap M reach margin : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M) (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ nearFactor * F.scale) (hreach : 3 * M ≤ reach)
    (q : MacroMergedClass (MacroGridFaceMarked (F.boxAt x) R phase reach margin)) :
    ∃ B : MacroIndexBlock d,
      mergedGridFiber R phase (MacroGridFaceMarked (F.boxAt x) R phase reach margin) q =
        (macroCarrierBox R phase B).cells ∧ B.WidthAtMost 1 ∧
      ∀ (s z : Site d), z ∈ (F.boxAt x s).cells → z ∈ (macroCarrierBox R phase B).cells →
        ∀ i : Fin d, (margin : ℤ) ≤
          min ((macroCarrierBox R phase B).upper i) ((F.boxAt x s).upper i) -
            max ((macroCarrierBox R phase B).lower i) ((F.boxAt x s).lower i) := by
  refine Quotient.inductionOn q ?_
  intro center
  obtain ⟨B, _, hwidth, hclass, hfat⟩ :=
    F.exists_fat_macro_block x R phase hmesh hmargin hgap hcomparison hreach center
  exact ⟨B, mergedGridFiber_eq_carrier R phase _ center B hclass, hwidth, hfat⟩

def mergedRegionClasses {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (S : Finset (Site d)) : Finset (MacroMergedClass mark) := by
  classical
  exact S.image (mergedGridClassAt R phase mark)

def mergedRegionPiece {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (S : Finset (Site d)) (q : MacroMergedClass mark) :
    Finset (Site d) := by
  classical
  exact S.filter (fun u => mergedGridClassAt R phase mark u = q)

theorem mem_mergedRegionPiece {d : ℕ} (R : Box d) (phase : Offset R)
    (mark : Site d → Fin d → Prop) (S : Finset (Site d)) (q : MacroMergedClass mark)
    (u : Site d) : u ∈ mergedRegionPiece R phase mark S q ↔
      u ∈ S ∧ u ∈ mergedGridFiber R phase mark q := by
  classical
  simp [mergedRegionPiece, mergedGridFiber]

/-- Exact finite-region charge splitting, valid for every additive charge. -/
theorem sum_mergedRegionPieces {d : ℕ} {A : Type*} [AddCommMonoid A]
    (R : Box d) (phase : Offset R) (mark : Site d → Fin d → Prop)
    (S : Finset (Site d)) (charge : Site d → A) :
    (∑ q ∈ mergedRegionClasses R phase mark S, ∑ u ∈ mergedRegionPiece R phase mark S q,
      charge u) = ∑ u ∈ S, charge u := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem _ hu) _

theorem sum_all_phase_macro_weights {d : ℕ} (palette : Finset (Box d))
    (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1) :
    (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ _phase : Offset (expandedBox a b R e),
      c R * macroVariantWeight e) = 1 := by
  have hphase : ∀ R : Box d, ∀ e : MacroVariant d,
      (∑ _phase : Offset (expandedBox a b R e), c R * macroVariantWeight e) =
        (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ) := by
    intro R e
    simp only [Finset.sum_const, Finset.card_univ, periodicGrid_phase_count, nsmul_eq_mul]
    ring
  simpa only [hphase] using hweights

/-- Signed all-phase current identity on a finite region. The terms are
actual intersections with distinct completed grid classes. The charge can
take values in any additive commutative group. -/
theorem signed_mergedRegion_charge {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
      Site d → Fin d → Prop) (S : Finset (Site d)) (charge : Site d → A) :
    (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
      ∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) S,
        (c R * macroVariantWeight e) •
          (∑ u ∈ mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) S q,
            charge u)) = ∑ u ∈ S, charge u := by
  have hphase : ∀ (R : Box d) (e : MacroVariant d) (phase : Offset (expandedBox a b R e)),
      (∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) S,
        (c R * macroVariantWeight e) •
          (∑ u ∈ mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) S q,
            charge u)) = (c R * macroVariantWeight e) • (∑ u ∈ S, charge u) := by
    intro R e phase
    rw [← Finset.smul_sum, sum_mergedRegionPieces]
  simp_rw [hphase]
  calc
    _ = (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ _phase : Offset (expandedBox a b R e),
        c R * macroVariantWeight e) • (∑ u ∈ S, charge u) := by
      simp only [Finset.sum_smul]
    _ = _ := by rw [sum_all_phase_macro_weights palette a b c hweights, one_smul]

theorem signed_mergedRegion_card {d : ℕ} (palette : Finset (Box d))
    (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
      Site d → Fin d → Prop) (S : Finset (Site d)) :
    (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
      ∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) S,
        (c R * macroVariantWeight e) *
          ((mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) S q).card : ℤ)) =
      (S.card : ℤ) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, zsmul_eq_mul] using
    signed_mergedRegion_charge palette a b c hweights marks S (fun _ => (1 : ℤ))

/-- Pointwise signed covering by the actual merged phase pieces. -/
theorem signed_mergedGrid_pointwise {d : ℕ} (palette : Finset (Box d))
    (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
      Site d → Fin d → Prop) (u : Site d) :
    (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
      ∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) {u},
        (c R * macroVariantWeight e) *
          ((mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) {u} q).card : ℤ)) = 1 := by
  simpa only [Finset.card_singleton, Nat.cast_one] using
    signed_mergedRegion_card palette a b c hweights marks {u}

/-- Fixed integer coefficients work on every region and every phase-grid
merging. For the physical marks, `RegulatedFaceFamily.mergedGridFiber_fat`
identifies every term with a fat carrier intersection. -/
theorem VolumeGCDOne.exists_signed_merged_current_weights {d : ℕ} {A : Type*}
    [AddCommGroup A] {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ a b : ℕ+, 2 * (a : ℤ) - (b : ℤ) = 1 →
      ∀ (marks : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) →
          Site d → Fin d → Prop) (S : Finset (Site d)) (charge : Site d → A),
        (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
          ∑ q ∈ mergedRegionClasses (expandedBox a b R e) phase (marks R e phase) S,
            (c R * macroVariantWeight e) •
              (∑ u ∈ mergedRegionPiece (expandedBox a b R e) phase (marks R e phase) S q,
                charge u)) = ∑ u ∈ S, charge u := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  exact ⟨c, fun a b hab marks S charge =>
    signed_mergedRegion_charge palette a b c (hc a b hab) marks S charge⟩

end ContinuousRectangleTilings
