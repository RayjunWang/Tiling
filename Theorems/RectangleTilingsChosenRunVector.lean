import Theorems.RectangleTilingsChosenClassRunPackets

/-!
# The complete actual owner vector of a coherently selected run

Normal owner invariance makes the bottom owner list complete for the
whole literal rod. The lifted route then gives an exact vector identity
at every coarse box, including boxes outside that list.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem NormalOwnerInvariant.slots_eq_bottom {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d} {B : HalfOpenLatticeBox d} {i : Fin d}
    (h : NormalOwnerInvariant F x B i) (hheight : B.lower i < B.upper i) :
    actualCarrierSlots F x (runGeometryCells B) =
      actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) := by
  ext D
  constructor
  · intro hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    have huB := (mem_runGeometryCells B u).mp hu
    let v := Function.update u i (B.lower i)
    have hvB : v ∈ B.cells := by
      intro j
      by_cases hji : j=i
      · subst j
        simpa only [v, Function.update_self] using (And.intro (le_refl (B.lower i)) hheight)
      · simpa only [v, Function.update_of_ne hji] using huB j
    have hvSlice : v ∈ runGeometryCells (literalSliceBox B i (B.lower i)) := by
      apply (mem_runGeometryCells _ _).mpr
      exact (mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ v).mpr ⟨hvB, Function.update_self _ _ _⟩
    have he : F.boxAt x u = F.boxAt x v := h u huB v hvB (fun j hji => by simp only [v, Function.update_of_ne hji])
    exact Finset.mem_image.mpr ⟨v, hvSlice, he.symm⟩
  · intro hD
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_image.mpr ⟨u, (mem_runGeometryCells B u).mpr
      (((mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hheight⟩ u).mp ((mem_runGeometryCells _ _).mp hu)).1), rfl⟩

theorem WholeClassRunTuple.full_actual_owner_cover
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    actualCarrierSlots F x (runGeometryCells ((data.route i hi).region.translate anchor)) =
      Finset.univ.image (fun D => (((data.route i hi).owner D).translate anchor)) := by
  have hheight : ((data.route i hi).region.translate anchor).lower i < ((data.route i hi).region.translate anchor).upper i := by
    have h := (data.route i hi).region_positive i
    change anchor i+(data.route i hi).region.lower i < anchor i+(data.route i hi).region.upper i
    omega
  have h := (data.normalOwnerInvariant F margin hexcl hmesh hreach x anchor hreal i hi).slots_eq_bottom hheight
  have hs := literalSliceBox_translate (data.route i hi).region anchor i ((data.route i hi).region.lower i)
  change literalSliceBox ((data.route i hi).region.translate anchor) i (((data.route i hi).region.translate anchor).lower i) =
    ((data.route i hi).bottom).translate anchor at hs
  rw [hs, runGeometryCells_translate_image (data.route i hi).bottom anchor] at h
  exact h.trans ((data.route i hi).routing_owner_cover F x anchor (hreal.2 i hi))

/-- The selected common route gives the full literal target vector for
the positive edge packets, not only its values at enumerated owners. -/
theorem WholeClassRunTuple.full_actual_edge_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    let B := (data.route i hi).region.translate anchor
    let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
    let weight := fun D E => projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
      (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)
    ∀ H : HalfOpenLatticeBox 4, actualCarrierVector F x P (runGeometryCells B) H =
      ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
        ((if H = (((data.route i hi).owner e.2).translate anchor) then weight e.1 e.2 else 0)-
         (if H = (((data.route i hi).owner e.1).translate anchor) then weight e.1 e.2 else 0)) := by
  let B := (data.route i hi).region.translate anchor
  let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
  let weight := fun D E => projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
    (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)
  change ∀ H : HalfOpenLatticeBox 4, actualCarrierVector F x P (runGeometryCells B) H =
    ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      ((if H = (((data.route i hi).owner e.2).translate anchor) then weight e.1 e.2 else 0)-
       (if H = (((data.route i hi).owner e.1).translate anchor) then weight e.1 e.2 else 0))
  have hinj : Function.Injective (fun D => ((data.route i hi).owner D).translate anchor) := by
    intro D E he
    exact (data.route i hi).owner_injective (HalfOpenLatticeBox.translate_injective anchor he)
  intro H
  by_cases hm : ∃ D, ((data.route i hi).owner D).translate anchor = H
  · obtain ⟨D, rfl⟩ := hm
    simp only [hinj.eq_iff]
    rw [sum_edge_transfer_vector weight D]
    exact (data.lifted_actual_run_balance F margin hexcl hmesh hreach x anchor hreal hMpos hM i hi D).symm
  · have hout : H ∉ actualCarrierSlots F x (runGeometryCells B) := by
      rw [data.full_actual_owner_cover F margin hexcl hmesh hreach x anchor hreal i hi]
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hm
    rw [actualCarrierVector_eq_zero_outside F x P (runGeometryCells B) hout]
    have hne (D : Fin (data.route i hi).count) : H ≠ ((data.route i hi).owner D).translate anchor :=
      fun he => hm ⟨D, he.symm⟩
    simp only [hne, if_false, sub_self, Finset.sum_const_zero]

end ContinuousRectangleTilings
