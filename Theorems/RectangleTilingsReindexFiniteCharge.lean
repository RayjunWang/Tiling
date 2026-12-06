import Theorems.RectangleTilingsReindexFiniteTiling
import Theorems.RectangleTilingsProjectedChargeLift

/-! Exact region charge is equivariant under ambient axis permutations. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

def reindexLaurent (e : Fin m ≃ Fin n) : LaurentRing n →+* LaurentRing m :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (reindexSite e).toAddMonoidHom

theorem reindexLaurent_monomial (e : Fin m ≃ Fin n) (u : Site n) :
    reindexLaurent e (latticeMonomial u) = latticeMonomial (reindexSite e u) := by
  change AddMonoidAlgebra.mapDomain (reindexSite e).toAddMonoidHom
    (AddMonoidAlgebra.single u (1 : ℤ)) = AddMonoidAlgebra.single (reindexSite e u) 1
  exact AddMonoidAlgebra.mapDomain_single

theorem reindexLaurent_coordinate (e : Fin m ≃ Fin n) (i : Fin n) :
    reindexLaurent e (coordinateMonomial i : LaurentRing n) =
      (coordinateMonomial (e.symm i) : LaurentRing m) := by
  change reindexLaurent e (latticeMonomial (Pi.single i 1)) =
    latticeMonomial (Pi.single (e.symm i) 1)
  rw [reindexLaurent_monomial]
  congr 1
  funext j
  have h : e j = i ↔ j = e.symm i := by
    rw [← Equiv.apply_eq_iff_eq e, Equiv.apply_symm_apply]
  simp [Pi.single_apply, h]

theorem reindexLaurent_rectangle (e : Fin m ≃ Fin n) (side : Fin n → ℕ) :
    reindexLaurent e (rectangleLaurentPolynomial side) = rectangleLaurentPolynomial (side ∘ e) := by
  unfold rectangleLaurentPolynomial
  rw [map_prod, ← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_geometricFactor, reindexLaurent_coordinate, Equiv.symm_apply_apply]
  rfl

def reindexChargeMap (e : Fin m ≃ Fin n) (P : Finset (Box n)) :
    RectangleChargeRing P →+* RectangleChargeRing (reindexPalette e P) :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P))).comp (reindexLaurent e)) (by
      intro x hx
      have hLe : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P))).comp (reindexLaurent e)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        apply RingHom.mem_ker.mpr
        rw [RingHom.comp_apply, reindexLaurent_rectangle]
        exact rectangleCharge_eq_zero_of_mem (Finset.mem_map.mpr ⟨R, hR, rfl⟩ :
          reindexBox e R ∈ reindexPalette e P)
      exact RingHom.mem_ker.mp (hLe hx))

@[simp] theorem reindexChargeMap_monomial (e : Fin m ≃ Fin n) (P : Finset (Box n)) (u : Site n) :
    reindexChargeMap e P (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P)) (latticeMonomial (reindexSite e u)) := by
  unfold reindexChargeMap
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, reindexLaurent_monomial]

theorem reindexChargeMap_finiteRegion (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    reindexChargeMap e P (finiteRegionCharge P U) =
      finiteRegionCharge (reindexPalette e P) (reindexRegion e U) := by
  unfold finiteRegionCharge reindexRegion
  simp only [map_sum, Finset.sum_map, reindexChargeMap_monomial, Equiv.toEmbedding_apply]
  rfl

theorem finiteRegionCharge_reindex_zero_iff (e : Fin m ≃ Fin n) (P : Finset (Box n)) (U : Finset (Site n)) :
    finiteRegionCharge (reindexPalette e P) (reindexRegion e U) = 0 ↔ finiteRegionCharge P U = 0 := by
  constructor
  · intro h
    have hz := congrArg (reindexChargeMap e.symm (reindexPalette e P)) h
    have hh : finiteRegionCharge (reindexPalette e.symm (reindexPalette e P)) U = 0 := by
      simpa only [reindexChargeMap_finiteRegion, map_zero, reindexRegion_symm_reindex] using hz
    exact (congrArg (fun R : Finset (Box n) => finiteRegionCharge R U = 0)
      (reindexPalette_symm_reindex e P)) ▸ hh
  · intro h
    rw [← reindexChargeMap_finiteRegion, h, map_zero]

end ContinuousRectangleTilings

