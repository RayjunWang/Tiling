import Theorems.RectangleTilingsOriginalRunPacketFamilies

/-!
# Exact signed current of the selected original run requests

Positive packet targets use the signed projected route weight. Summing
the literal face-owner vectors gives precisely the signed complete run
vector, including at owners outside the route. Zero edges may be discarded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem integerCopySign_smul_eq_signedRunTransfer {A : Type*} [AddCommGroup A] (z : ℤ) (v : A) :
    integerCopySign z • v = signedRunTransfer (decide (z < 0)) v := by
  by_cases hz : z < 0 <;> simp [integerCopySign, signedRunTransfer, hz]

theorem faceOwnerCharge_neg {P : Finset (Box 4)} (D E H : HalfOpenLatticeBox 4) (c : RectangleChargeRing P) :
    faceOwnerCharge D E H (-c) = -faceOwnerCharge D E H c := by
  unfold faceOwnerCharge
  split <;> split <;> simp_all

theorem WholeClassRunTuple.full_actual_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (negative : Bool) (H : HalfOpenLatticeBox 4) :
    let B := (data.route i hi).region.translate source
    let routing := (data.route i hi).routing F x source (hreal.2 i hi)
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i)
      (M * data.template.tails i) (dvd_mul_right M _)
    (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (signedRunTransfer negative (routing.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells B) H) := by
  let B := (data.route i hi).region.translate source
  let routing := (data.route i hi).routing F x source (hreal.2 i hi)
  let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i)
    (M * data.template.tails i) (dvd_mul_right M _)
  have hv := data.full_actual_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM i hi H
  have hsum : (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      ((if H = (((data.route i hi).owner e.2).translate source) then Φ (routing.weight e.1 e.2) else 0) -
       (if H = (((data.route i hi).owner e.1).translate source) then Φ (routing.weight e.1 e.2) else 0))) =
    ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (routing.weight e.1 e.2)) := by
    apply Finset.sum_congr rfl
    intro e _
    unfold faceOwnerCharge
    split_ifs <;> abel
  have hv' := hv.trans hsum
  cases negative
  · exact hv'.symm
  · change (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (-(routing.weight e.1 e.2)))) = _
    simp only [map_neg, faceOwnerCharge_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hv'.symm

theorem WholeClassRunTuple.full_actual_nonzero_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (negative : Bool) (H : HalfOpenLatticeBox 4) :
    let B := (data.route i hi).region.translate source
    let routing := (data.route i hi).routing F x source (hreal.2 i hi)
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i)
      (M * data.template.tails i) (dvd_mul_right M _)
    (∑ e ∈ (Finset.univ : Finset (Fin (data.route i hi).count × Fin (data.route i hi).count)).filter
        (fun e => (data.route i hi).weight e.1 e.2 ≠ 0),
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (signedRunTransfer negative (routing.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells B) H) := by
  dsimp only
  rw [Finset.sum_filter_of_ne]
  · exact data.full_actual_signed_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM i hi negative H
  · intro e _ hn
    by_contra hw
    have hz : (data.route i hi).weight e.1 e.2 = 0 := hw
    have hpz := (data.route i hi).routing_weight F x source (hreal.2 i hi) e.1 e.2
    rw [hz, map_zero] at hpz
    exact hn (by simp [hpz, signedRunTransfer, faceOwnerCharge])

end ContinuousRectangleTilings
