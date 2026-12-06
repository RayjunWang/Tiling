import Theorems.RectangleTilingsPrivateRoutedEdgePalette

/-!
# Actual compact correction routes with arbitrary private packet indices

The selected common route lies in the fixed finite actual charge catalogue.
Every active endpoint/edge request may then use its independently colored
private slot. Actual geometry supplies the face witnesses and room; the
literal normal interval, coefficient sign and full owner vector persist.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem move_commonSlot_mem_chart
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hB : ∀ j, B.lower j < B.upper j)
    (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis) :
    E.val ∈ nearbyAssignedBoxes F x 3 B.lower := by
  let move := C.placement.move i
  have hw : move.hull.lower move.axis < move.hull.upper move.axis := by
    have he := C.placement.move_base_width i move.axis
    have hp := hB move.axis
    have hd : (0 : ℤ) ≤ move.distance := Nat.cast_nonneg _
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_self]
    change move.base.upper move.axis - move.base.lower move.axis = _ at he
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp E.property
  have hzW := ((mem_literalSliceBox move.hull move.axis (move.hull.lower move.axis)
    ⟨le_rfl, hw⟩ z).mp ((mem_runGeometryCells _ _).mp hz)).1
  have hzS : z ∈ C.stratum.box.cells := by
    intro j
    have hn := C.placement.sweep i j
    exact ⟨hn.1.trans (hzW j).1, (hzW j).2.trans_le hn.2.2⟩
  exact he ▸ nearbyAssignedBoxes_mem F x 3 B.lower z (C.stratum.near z hzS)

theorem exists_correctionRouting_in_catalogue
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (R : ↥P) (hB : ∀ j, B.lower j < B.upper j)
    (hgrid : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j)
    (i : Fin 4) (hD : 0 < (C.placement.move i).distance) :
    let move := C.placement.move i
    let V := CommonIntervalSlot F x move.hull move.axis
    ∃ T : CommonIntervalOwnerRouting F x P move.hull move.axis (fun E : V => E.val),
      ∀ E H, T.weight E H ∈ actualRunWeightCatalogue P move.axis M (actualCoarseChartBound 4 3) := by
  let move := C.placement.move i
  have hbasePos (j : Fin 4) : move.base.lower j < move.base.upper j := by
    have he := C.placement.move_base_width i j
    have hp := hB j
    change move.base.upper j - move.base.lower j = _ at he
    omega
  have hbaseGrid (j : Fin 4) : (R.val j : ℤ) ∣ move.base.upper j - move.base.lower j := by
    rw [C.placement.move_base_width i j]
    exact hgrid j
  have hstable := normalOwnerInvariant_of_full_interval F x move.hull move.axis
    (fun E hE => C.move_full_normal_owner_interval i hD hE)
  exact exists_compactRelocation_commonRouting F x hP M hMpos hM move.base move.axis move.distance R
    hbasePos hbaseGrid hstable _ (C.move_commonSlots_card_le i hB)

end ActualPrivateCompactComponent

theorem exists_actual_private_compact_correction_routes
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
      (R : ↥P) (i : Fin 4),
      let move := C.placement.move i
      let V := CommonIntervalSlot F x move.hull move.axis
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < move.distance → 6 ≤ nearFactor → a * M ≤ gap →
      2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∃ T : CommonIntervalOwnerRouting F x P move.hull move.axis (fun E : V => E.val),
        (∀ D E, T.weight D E ∈ actualRunWeightCatalogue P move.axis M (actualCoarseChartBound 4 3)) ∧
        ∀ (endpoint : Bool) (D E : V), T.weight D E ≠ 0 → ∀ slot : Fin slots,
          ∃ face : Fin 4, face ≠ move.axis ∧
            ∃ packet : ActualProtectedPositivePacket F x P 3 6 (a * M) pitch clearance B.lower
              slot.val (.rod face move.axis), packet.packet.count ≤ K ∧
              (∀ k, (packet.packet.box k).lower move.axis = (move.endpointRun endpoint).lower move.axis ∧
                (packet.packet.box k).upper move.axis = (move.endpointRun endpoint).upper move.axis) ∧
              (∀ k j, j ≠ move.axis → (a : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
                (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
              (∀ k, (a : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
                (a : ℤ) ≤ (packet.packet.box k).upper face - packet.center face) ∧
              (∀ k, FitsOrientedSharedFace D.val E.val face (packet.center face) (packet.packet.box k) ∨
                FitsOrientedSharedFace E.val D.val face (packet.center face) (packet.packet.box k)) ∧
              (Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (guard : ℤ)) ∧
              ∀ H, actualCarrierVector F x P packet.region H = faceOwnerCharge E.val D.val H
                (projectedRunChargeMap P move.axis M (fun R hR => hM R hR move.axis)
                  ((move.endpointRun endpoint).lower move.axis) move.distance (C.placement.move_distance_dvd i)
                    (signedRunTransfer (relocationEndpointSign move.forward endpoint) (T.weight D E))) := by
  let alphabet (j : Fin 4) := actualRunWeightCatalogue P j M (actualCoarseChartBound 4 3)
  let signed (j : Fin 4) := alphabet j ∪ (alphabet j).image Neg.neg
  have hex (j : Fin 4) := hP.exists_privateRoutedEdgePalette_bound j M a hMpos ha haM hM (signed j)
  choose count gen using hex
  let K := ∑ j : Fin 4, count j
  have hle (j : Fin 4) : count j ≤ K := Finset.single_le_sum
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots guard F x B C R i
  dsimp only
  intro hB hgrid hD hnear hextent hbudget hpitch
  let move := C.placement.move i
  obtain ⟨T, hcat⟩ := C.exists_correctionRouting_in_catalogue hP hMpos hM R hB hgrid i hD
  refine ⟨T, hcat, ?_⟩
  intro endpoint D E hDE slot
  let run := move.endpointRun endpoint
  let sign := relocationEndpointSign move.forward endpoint
  let c := signedRunTransfer sign (T.weight D E)
  have hsign (negate : Bool) : signedRunTransfer negate (T.weight D E) ∈ signed move.axis := by
    cases negate
    · exact Finset.mem_union_left _ (hcat D E)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hcat D E, rfl⟩)
  have hc : c ∈ signed move.axis := hsign sign
  have hnc : -c ∈ signed move.axis := by
    cases hs : sign
    · simpa only [c, hs, signedRunTransfer, Bool.false_eq_true, if_false] using hsign true
    · simpa only [c, hs, signedRunTransfer, if_true, neg_neg] using hsign false
  have hb (j : Fin 4) : move.base.lower j < move.base.upper j := by
    have he := C.placement.move_base_width i j
    have hp := hB j
    change move.base.upper j - move.base.lower j = _ at he
    omega
  let Tr := T.compactRelocationRun (hb move.axis).le endpoint
  have hrange : run.upper move.axis = run.lower move.axis + (move.distance : ℤ) := by
    obtain ⟨hl, hu⟩ := compactRelocationRun_endpoints move.base move.axis move.distance endpoint
    exact hu.trans (congrArg (fun z : ℤ => z + (move.distance : ℤ)) hl.symm)
  have hDEr : Tr.weight D E ≠ 0 := hDE
  have hn : 1 ≤ nf * F.scale := by have hs := F.scale_pos; nlinarith
  have hpitch' : (count move.axis : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch := by
    have hh : (count move.axis : ℤ) ≤ K := by exact_mod_cast hle move.axis
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hpitch
  obtain ⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, hinternal, hcharge⟩ := gen move.axis F x B.lower run _ Tr D E hDEr
    (C.move_commonSlot_mem_chart i hB D) (C.move_commonSlot_mem_chart i hB E) c hc hnc
    move.distance (C.placement.move_distance_dvd i) hD hrange hn hextent hbudget hpitch' slot
  refine ⟨face, hface, packet, hcount.trans (hle move.axis), ?_, hwidths, hdepths, hfits, hinternal, hcharge⟩
  intro k
  exact ⟨(hnormal k).1, (hnormal k).2.trans hrange.symm⟩

end ContinuousRectangleTilings
