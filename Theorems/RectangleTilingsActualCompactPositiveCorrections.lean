import Theorems.RectangleTilingsActualCompactCorrectionGeometry

/-!
# Positive literal correction requests from actual compact placements

The invariant normal-owner intervals and bounded routing vertices come
from the actual stratum. The packet bound is fixed before scale, placement
or physical endpoints. Each request retains its literal endpoint interval;
the complete sum is the original signed move correction at every owner.
Independent private-lane placement of the requests is a later operation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_positive_compact_corrections
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance slot : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
      (R : ↥P) (guard : ℕ) (i : Fin 4),
      let move := C.placement.move i
      let W := move.hull
      let V := CommonIntervalSlot F x W move.axis
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < move.distance → 6 ≤ nearFactor → a * M ≤ gap →
      2 * clearance + K * positiveFacePacketPitch M a guard ≤ gap →
      ∃ (T : CommonIntervalOwnerRouting F x P W move.axis (fun E : V => E.val))
        (region : Bool → V × V → Finset (Site 4)),
        (∀ endpoint e, FiniteRegionTiling P (region endpoint e)) ∧
        (∀ endpoint e, T.weight e.1 e.2 = 0 → region endpoint e = ∅) ∧
        (∀ endpoint e, T.weight e.1 e.2 ≠ 0 →
          let start := (move.endpointRun endpoint).lower move.axis
          let charge := projectedRunChargeMap P move.axis M (fun A hA => hM A hA move.axis)
            start move.distance (C.placement.move_distance_dvd i)
              (signedRunTransfer (relocationEndpointSign move.forward endpoint) (T.weight e.1 e.2))
          ∃ packet : LiteralOwnerTransferPacket F x P move.axis start move.distance e.1.val e.2.val charge,
            packet.count ≤ K ∧ region endpoint e = packet.region) ∧
        (∀ H, (∑ e : V × V, actualCarrierVector F x P (region false e) H) +
          (∑ e : V × V, actualCarrierVector F x P (region true e) H) = move.correction F x P H) := by
  have hex (i : Fin 4) := exists_positive_signedCompactMoveCorrections hP M a
    (actualCoarseChartBound 4 3) hMpos ha haM hM i
  choose count hcount using hex
  let K := ∑ i : Fin 4, count i
  have hle (i : Fin 4) : count i ≤ K := Finset.single_le_sum
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance slot F x B C R guard i
  dsimp only
  intro hB hgrid hD hnear hgap hcap
  let move := C.placement.move i
  have hbasePos (j : Fin 4) : move.base.lower j < move.base.upper j := by
    have hw := C.placement.move_base_width i j
    have hp := hB j
    change move.base.upper j - move.base.lower j = _ at hw
    omega
  have hbaseGrid (j : Fin 4) : (R.val j : ℤ) ∣ move.base.upper j - move.base.lower j := by
    rw [C.placement.move_base_width i j]
    exact hgrid j
  have hn : 1 ≤ nf * F.scale := by have hs := F.scale_pos; nlinarith
  have hcap' : 2 * clearance + count move.axis * positiveFacePacketPitch M a guard ≤ gap :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hle move.axis)) _).trans hcap
  obtain ⟨T, region, hTile, hZero, hPacket, hVector⟩ := hcount move.axis F x move.base move.distance R
    clearance guard move.forward hbasePos hbaseGrid hD (C.placement.move_distance_dvd i)
    (fun E hE => C.move_full_normal_owner_interval i hD hE)
    (C.move_commonSlots_card_le i hB) hn hgap hcap'
  refine ⟨T, region, hTile, hZero, ?_, ?_⟩
  · intro endpoint e he
    obtain ⟨packet, hpacket, hreg⟩ := hPacket endpoint e he
    exact ⟨packet, hpacket.trans (hle move.axis), hreg⟩
  · intro H
    have hp := hVector H
    have hs := move.exact_owner_vector F x P (fun j => (hbasePos j).le) H
    change actualCarrierVector F x P (runGeometryCells move.target) H +
      (∑ e, actualCarrierVector F x P (region false e) H) +
      (∑ e, actualCarrierVector F x P (region true e) H) =
        actualCarrierVector F x P (runGeometryCells move.source) H at hp
    apply add_left_cancel (a := actualCarrierVector F x P (runGeometryCells move.target) H)
    rw [← add_assoc]
    exact hp.trans hs.symm

end ContinuousRectangleTilings
