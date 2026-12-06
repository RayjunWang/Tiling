import Theorems.RectangleTilingsMacroWeights
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact periodic grid partitions and their signed all-phase covering

Integer Euclidean division supplies a unique grid cell and offset at every
lattice site. Every phase is an exact partition. Summing the fixed macro
coefficients over all phases therefore has pointwise multiplicity one.
No merging or fatness claim is made here.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

def boxCoordinateDivMod {d : ℕ} (R : Box d) (i : Fin d) :
    ℤ ≃ ℤ × Fin (R i : ℕ) := by
  letI : NeZero (R i : ℕ) := ⟨(R i).property.ne'⟩
  exact Int.divModEquiv (R i : ℕ)

/-- A phase translates the ordinary coordinatewise Euclidean grid. -/
def periodicGridEquiv {d : ℕ} (R : Box d) (phase : Offset R) :
    Site d ≃ Site d × Offset R where
  toFun u :=
    (fun i => (boxCoordinateDivMod R i (u i - offsetVector phase i)).1,
     fun i => (boxCoordinateDivMod R i (u i - offsetVector phase i)).2)
  invFun p := fun i => offsetVector phase i +
    (boxCoordinateDivMod R i).symm (p.1 i, p.2 i)
  left_inv u := by
    funext i
    exact (congrArg (offsetVector phase i + ·)
      ((boxCoordinateDivMod R i).symm_apply_apply (u i - offsetVector phase i))).trans
      (by omega)
  right_inv p := by
    apply Prod.ext
    · funext i
      dsimp
      rw [show offsetVector phase i +
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) - offsetVector phase i =
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) by omega]
      exact congrArg Prod.fst ((boxCoordinateDivMod R i).apply_symm_apply (p.1 i, p.2 i))
    · funext i
      dsimp
      rw [show offsetVector phase i +
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) - offsetVector phase i =
        (boxCoordinateDivMod R i).symm (p.1 i, p.2 i) by omega]
      exact congrArg Prod.snd ((boxCoordinateDivMod R i).apply_symm_apply (p.1 i, p.2 i))

def periodicGridAnchor {d : ℕ} (R : Box d) (phase : Offset R) (k : Site d) : Site d :=
  fun i => offsetVector phase i + k i * (R i : ℤ)

theorem periodicGridEquiv_symm_apply {d : ℕ} (R : Box d) (phase : Offset R)
    (k : Site d) (o : Offset R) :
    (periodicGridEquiv R phase).symm (k, o) = periodicGridAnchor R phase k + offsetVector o := by
  funext i
  change offsetVector phase i + (k i * (R i : ℤ) + offsetVector o i) =
    (offsetVector phase i + k i * (R i : ℤ)) + offsetVector o i
  omega

/-- Unique grid-cell index and offset, giving an exact disjoint partition. -/
theorem periodicGrid_partition {d : ℕ} (R : Box d) (phase : Offset R) (u : Site d) :
    ∃! p : Site d × Offset R, u = periodicGridAnchor R phase p.1 + offsetVector p.2 := by
  refine ⟨periodicGridEquiv R phase u, ?_, ?_⟩
  · change u = periodicGridAnchor R phase (periodicGridEquiv R phase u).1 +
      offsetVector (periodicGridEquiv R phase u).2
    rw [← periodicGridEquiv_symm_apply]
    exact ((periodicGridEquiv R phase).symm_apply_apply u).symm
  · intro p hp
    apply (periodicGridEquiv R phase).symm.injective
    rw [periodicGridEquiv_symm_apply, ← hp]
    exact ((periodicGridEquiv R phase).symm_apply_apply u).symm

def periodicGridMultiplicity {d : ℕ} (R : Box d) (phase : Offset R) (u : Site d) : ℕ := by
  classical
  exact (Finset.univ.filter (fun o : Offset R =>
    u = periodicGridAnchor R phase (periodicGridEquiv R phase u).1 + offsetVector o)).card

theorem periodicGridMultiplicity_eq_one {d : ℕ} (R : Box d) (phase : Offset R)
    (u : Site d) : periodicGridMultiplicity R phase u = 1 := by
  classical
  obtain ⟨p, hp, huniq⟩ := periodicGrid_partition R phase u
  have heq : p = periodicGridEquiv R phase u := by
    apply (periodicGridEquiv R phase).symm.injective
    rw [periodicGridEquiv_symm_apply, ← hp]
    exact ((periodicGridEquiv R phase).symm_apply_apply u).symm
  subst p
  unfold periodicGridMultiplicity
  have hs : (Finset.univ.filter (fun o : Offset R =>
      u = periodicGridAnchor R phase (periodicGridEquiv R phase u).1 + offsetVector o)) =
      {(periodicGridEquiv R phase u).2} := by
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ho
      exact congrArg Prod.snd (huniq ((periodicGridEquiv R phase u).1, o) ho)
    · intro ho
      simpa only [ho] using hp
  rw [hs, Finset.card_singleton]

theorem periodicGrid_phase_count {d : ℕ} (R : Box d) :
    Fintype.card (Offset R) = volume R := by
  simp [Offset, volume, Fintype.card_pi]

theorem sum_phase_periodicGridMultiplicity {d : ℕ} (R : Box d) (u : Site d) :
    (∑ phase : Offset R, (periodicGridMultiplicity R phase u : ℤ)) = (volume R : ℤ) := by
  simp [periodicGridMultiplicity_eq_one, volume]

/-- The fixed coefficient vector covers every lattice site with total
coefficient one after summing all phases of every expanded macro type. -/
theorem VolumeGCDOne.exists_pointwise_macrogrid_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ a b : ℕ+, 2 * (a : ℤ) - (b : ℤ) = 1 → ∀ u : Site d,
      (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
        (c R * macroVariantWeight e) *
          (periodicGridMultiplicity (expandedBox a b R e) phase u : ℤ)) = 1 := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  refine ⟨c, fun a b hab u => ?_⟩
  have hphase : ∀ R : Box d, ∀ e : MacroVariant d,
      (∑ phase : Offset (expandedBox a b R e), (c R * macroVariantWeight e) *
        (periodicGridMultiplicity (expandedBox a b R e) phase u : ℤ)) =
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ) := by
    intro R e
    rw [← Finset.mul_sum, sum_phase_periodicGridMultiplicity]
  simp_rw [hphase]
  exact hc a b hab

end ContinuousRectangleTilings
