import Theorems.RectangleTilingsCohortCoreCover
import Theorems.RectangleTilingsCohortPhysicalOverlay
import Theorems.RectangleTilingsStationaryEnclosureAnnuli

/-! Exact projected charge of the literal event exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open LiteralCohortTags

/-- Every actual disjoint periodic piece of a cohort lower core has
zero charge in the original projected palette. -/
theorem CohortCoreCover.projected_charge_zero {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    {M width : ℕ} (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    {U : Finset (Site 3)} (C : CohortCoreCover M width U) : finiteRegionCharge Q U = 0 := by
  rw [← C.cover]
  unfold finiteRegionCharge
  rw [Finset.sum_biUnion (fun _ _ _ _ h => C.disjoint h)]
  apply Finset.sum_eq_zero
  intro t _
  obtain ⟨free, hSide⟩ := C.periodic t
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ free := by
    by_cases h : free = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  exact hQ.latticeBoxCharge_zero_of_one_multiple_side_three M hM (C.box t)
    (fun j => sub_nonneg.mp ((Int.natCast_nonneg width).trans (C.fat t j))) j (hSide j hj)

/-- For a physical band, the last slice fixes the exact charge of its
parked holes. Deleting the positively covered native and regular cores
then leaves zero projected charge at the literal exterior. -/
theorem CohortCoreCover.parkedBandExterior_charge_zero {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) {M width : ℕ} (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    {ι : Type} (S : Finset ι) (i : Fin 4) (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3))
    (originalStart : ℤ) (originalHeight : ℕ) (base : Finset (Site 3)) (start : ℤ) (H : ℕ)
    (hLower : originalStart < start + (H : ℤ))
    (hUpper : start + (H : ℤ) ≤ originalStart + (originalHeight : ℤ))
    (hFit : S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t)) ⊆
      extrudedRegion i originalStart originalHeight base)
    (hZero : finiteRegionCharge P (extrudedRegion i originalStart originalHeight base \
      S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t))) = 0)
    (core excluded : Finset (Site 3)) (C : CohortCoreCover M width core) (hCore : core ⊆ base) :
    let parked := (parkedBandPorts S start H level len).biUnion F
    Disjoint parked core → excluded = parked ∪ core →
    finiteRegionCharge (deleteAxisPalette P i) (base \ excluded) = 0 := by
  intro parked hParkCore hexcl
  obtain ⟨hPark, hParkCharge⟩ := parkedBandPorts_charge_eq_ambient i S level len F originalStart
    originalHeight base start H hLower hUpper hFit hZero
  have hM' : ∀ R ∈ deleteAxisPalette P i, ∀ j, (R j : ℕ) ∣ M := by
    intro R hR j
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (i.succAbove j)
  have hCharge := C.projected_charge_zero (hP.deleteAxisPalette i) hM'
  rw [hexcl, finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.union_subset hPark hCore),
    finiteRegionCharge_union _ _ _ hParkCore, hCharge, add_zero, hParkCharge, sub_self]

end ContinuousRectangleTilings
