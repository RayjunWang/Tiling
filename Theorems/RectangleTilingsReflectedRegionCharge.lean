import Theorems.RectangleTilingsReflections
import Theorems.RectangleTilingsReindexFiniteCharge
import Theorems.RectangleTilingsAssembly

/-! Reflection acts on the genuine rectangle charge quotient. The
linear part preserves the tile ideal because every reflected tile is
again an actual tile of the same palette. The affine part is its
literal translation monomial, rather than an identification of the
two unreflected charges. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def axisNegation {d : ℕ} (axis : Fin d) : Site d →+ Site d where
  toFun u := Function.update u axis (-u axis)
  map_zero' := by funext j; by_cases h : j = axis <;> simp [h]
  map_add' u v := by
    funext j
    by_cases h : j = axis
    · subst j; simp only [Function.update_self, Pi.add_apply]; abel
    · simp only [Function.update_of_ne h, Pi.add_apply]

def axisNegationLaurent {d : ℕ} (axis : Fin d) : LaurentRing d →+* LaurentRing d :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (axisNegation axis)

theorem axisNegationLaurent_monomial {d : ℕ} (axis : Fin d) (u : Site d) :
    axisNegationLaurent axis (latticeMonomial u) = latticeMonomial (axisNegation axis u) := by
  exact AddMonoidAlgebra.mapDomain_single

private theorem axisNegation_eq_reflectSite {d : ℕ} (axis : Fin d) (u : Site d) :
    axisNegation axis u = reflectSite axis 1 u := by
  funext j
  by_cases h : j = axis
  · subst j; simp [axisNegation, reflectSite]
  · simp [axisNegation, reflectSite, Function.update_of_ne h]

private theorem axisNegationLaurent_originTile {d : ℕ} (axis : Fin d)
    (P : Finset (Box d)) (R : Box d) (hR : R ∈ P) :
    Ideal.Quotient.mk (rectangleChargeIdeal P)
      (axisNegationLaurent axis (rectangleLaurentPolynomial fun j => (R j : ℕ))) = 0 := by
  let T : AnchoredBox P := ⟨⟨R, hR⟩, 0⟩
  have hRegion : reflectRegion axis 1 T.finsetCells = (T.reflect axis 1).finsetCells := by
    ext u
    rw [mem_reflectRegion]
    exact (T.reflect_mem_finsetCells_iff axis 1 (reflectSite axis 1 u)).symm.trans (by
      rw [reflectSite_involutive])
  have hQ := (T.reflect axis 1).finiteRegionCharge_eq_zero
  rw [← hRegion] at hQ
  rw [rectangleLaurentPolynomial_eq_sum_offsets, map_sum, map_sum]
  convert hQ using 1
  unfold finiteRegionCharge reflectRegion AnchoredBox.finsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply,
    axisNegationLaurent_monomial, axisNegation_eq_reflectSite, reflectSiteEquiv, T, zero_add]
  rfl

def axisNegationChargeMap {d : ℕ} (axis : Fin d) (P : Finset (Box d)) :
    RectangleChargeRing P →+* RectangleChargeRing P :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (rectangleChargeIdeal P)).comp (axisNegationLaurent axis)) (by
      intro x hx
      have hLe : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (rectangleChargeIdeal P)).comp (axisNegationLaurent axis)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        exact RingHom.mem_ker.mpr (axisNegationLaurent_originTile axis P R hR)
      exact RingHom.mem_ker.mp (hLe hx))

theorem axisNegationChargeMap_monomial {d : ℕ} (axis : Fin d) (P : Finset (Box d))
    (u : Site d) :
    axisNegationChargeMap axis P (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (axisNegation axis u)) := by
  unfold axisNegationChargeMap
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, axisNegationLaurent_monomial]

def reflectedChargeMap {d : ℕ} (P : Finset (Box d)) (axis : Fin d) (center : ℤ) :
    RectangleChargeRing P →+ RectangleChargeRing P where
  toFun q := Ideal.Quotient.mk (rectangleChargeIdeal P)
    (latticeMonomial (Pi.single axis (center - 1))) * axisNegationChargeMap axis P q
  map_zero' := by rw [map_zero, mul_zero]
  map_add' a b := by rw [map_add, mul_add]

theorem reflectedChargeMap_finiteRegion {d : ℕ} (P : Finset (Box d)) (axis : Fin d)
    (center : ℤ) (U : Finset (Site d)) :
    reflectedChargeMap P axis center (finiteRegionCharge P U) =
      finiteRegionCharge P (reflectRegion axis center U) := by
  change _ * axisNegationChargeMap axis P (∑ u ∈ U, _) = _
  rw [map_sum, Finset.mul_sum]
  unfold finiteRegionCharge reflectRegion
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u hu
  rw [axisNegationChargeMap_monomial, ← map_mul, ← latticeMonomial_add]
  congr 2
  funext j
  by_cases h : j = axis
  · subst j; simp [axisNegation, reflectSiteEquiv, reflectSite, sub_eq_add_neg]
  · simp [axisNegation, reflectSiteEquiv, reflectSite, h]

theorem finiteRegionCharge_reflect_sum_zero {d : ℕ} (P : Finset (Box d))
    (axis : Fin d) (center : ℤ) (U V : Finset (Site d))
    (h : finiteRegionCharge P U + finiteRegionCharge P V = 0) :
    finiteRegionCharge P (reflectRegion axis center U) +
      finiteRegionCharge P (reflectRegion axis center V) = 0 := by
  have hh := congrArg (reflectedChargeMap P axis center) h
  simpa only [map_add, map_zero, reflectedChargeMap_finiteRegion] using hh

theorem finiteRegionCharge_reflect_zero {d : ℕ} (P : Finset (Box d))
    (axis : Fin d) (center : ℤ) (U : Finset (Site d))
    (h : finiteRegionCharge P U = 0) :
    finiteRegionCharge P (reflectRegion axis center U) = 0 := by
  rw [← reflectedChargeMap_finiteRegion, h, map_zero]

end ContinuousRectangleTilings
