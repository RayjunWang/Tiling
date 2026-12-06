import Theorems.RectangleTilingsActualPrivateCompactCorrections

/-!
# Conservation after independently placing actual compact corrections

The requested positive regions may use different private slots. Their
entire actual owner vectors still sum to the same literal signed move
correction. Zero moves and zero routing weights contribute empty regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem SignedCompactMove.correction_eq_zero_of_distance_zero {d nearFactor gap : ℕ}
    (move : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (H : HalfOpenLatticeBox d)
    (hzero : move.distance = 0) (hbase : ∀ j, move.base.lower j ≤ move.base.upper j) :
    move.correction F x P H = 0 := by
  have h := move.exact_owner_vector F x P hbase H
  rw [move.source_eq_target_of_distance_zero hzero] at h
  exact add_left_cancel (show actualCarrierVector F x P (runGeometryCells move.target) H +
    move.correction F x P H = actualCarrierVector F x P (runGeometryCells move.target) H + 0 by simpa using h)

theorem ActualPrivateCompactComponent.positive_corrections_exact_owner_vector
    {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (region : ActualCompactCorrectionRequest C → Finset (Site 4))
    (hzeroMove : ∀ i, (C.placement.move i).distance = 0 → ∀ r,
      region ⟨i, r⟩ = ∅)
    (hzeroWeight : ∀ i hD endpoint D E, (route i hD).weight D E = 0 →
      region ⟨i, endpoint, D, E⟩ = ∅)
    (hcharge : ∀ i hD endpoint D E, (route i hD).weight D E ≠ 0 → ∀ H,
      actualCarrierVector F x P (region ⟨i, endpoint, D, E⟩) H = faceOwnerCharge E.val D.val H
        (projectedRunChargeMap P (C.placement.move i).axis M (fun R hR => hM R hR (C.placement.move i).axis)
          (((C.placement.move i).endpointRun endpoint).lower (C.placement.move i).axis)
          (C.placement.move i).distance (C.placement.move_distance_dvd i)
          (signedRunTransfer (relocationEndpointSign (C.placement.move i).forward endpoint)
            ((route i hD).weight D E))))
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P C.packet.region H +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (region r) H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  have haxis (i : Fin 4) :
      (∑ r : Bool × (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
          CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis),
        actualCarrierVector F x P (region ⟨i, r⟩) H) = (C.placement.move i).correction F x P H := by
    let move := C.placement.move i
    have hb (j : Fin 4) : move.base.lower j < move.base.upper j := by
      have hw := C.placement.move_base_width i j
      have hp := hB j
      change move.base.upper j - move.base.lower j = _ at hw
      omega
    by_cases hD : 0 < move.distance
    · let T := route i hD
      have hstable := normalOwnerInvariant_of_full_interval F x move.hull move.axis
        (fun E hE => C.move_full_normal_owner_interval i hD hE)
      have heach (endpoint : Bool) :
          (∑ e : CommonIntervalSlot F x move.hull move.axis × CommonIntervalSlot F x move.hull move.axis,
            actualCarrierVector F x P (region ⟨i, endpoint, e⟩) H) =
          signedRunTransfer (relocationEndpointSign move.forward endpoint)
            (actualCarrierVector F x P (runGeometryCells (move.endpointRun endpoint)) H) := by
        trans ∑ e : CommonIntervalSlot F x move.hull move.axis × CommonIntervalSlot F x move.hull move.axis,
          faceOwnerCharge e.2.val e.1.val H
            (projectedRunChargeMap P move.axis M (fun R hR => hM R hR move.axis)
              ((move.endpointRun endpoint).lower move.axis) move.distance (C.placement.move_distance_dvd i)
              (signedRunTransfer (relocationEndpointSign move.forward endpoint) (T.weight e.1 e.2)))
        · apply Finset.sum_congr rfl
          intro e _
          by_cases he : T.weight e.1 e.2 = 0
          · rw [hzeroWeight i hD endpoint e.1 e.2 he]
            simp only [he, signedRunTransfer, neg_zero, ite_self, map_zero, faceOwnerCharge]
            simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
          · exact hcharge i hD endpoint e.1 e.2 he H
        · exact literalEndpoint_signed_edge_sum F x M hM move.base move.axis move.distance hD
            (C.placement.move_distance_dvd i) (fun j => (hb j).le) endpoint
            (relocationEndpointSign move.forward endpoint) hstable T H
      rw [Fintype.sum_prod_type, Fintype.sum_bool, heach true, heach false]
      change _ = move.correction F x P H
      cases hf : move.forward <;>
        simp only [relocationEndpointSign, hf, Bool.false_eq_true, if_false, if_true,
          Bool.not_false, Bool.not_true, signedRunTransfer, SignedCompactMove.correction,
          sub_eq_add_neg, add_comm]
    · have hz : move.distance = 0 := by omega
      have hr (r : Bool × (CommonIntervalSlot F x move.hull move.axis ×
          CommonIntervalSlot F x move.hull move.axis)) : region ⟨i, r⟩ = ∅ := hzeroMove i hz r
      simp_rw [hr]
      rw [move.correction_eq_zero_of_distance_zero F x P H hz (fun j => (hb j).le)]
      simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
  rw [show (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (region r) H) =
      ∑ i : Fin 4, (C.placement.move i).correction F x P H by
    change (∑ r : (Σ i : Fin 4, Bool ×
        (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
          CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)),
        actualCarrierVector F x P (region r) H) = _
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => haxis i)]
  exact C.exact_owner_vector H

end ContinuousRectangleTilings
