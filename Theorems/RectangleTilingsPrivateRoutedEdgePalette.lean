import Theorems.RectangleTilingsActualCompactCorrectionRequests
import Theorems.RectangleTilingsPacketWidthBounds

/-!
# Actual routed edges in arbitrary protected private slots

A nonzero common-interval transfer is placed at its genuine transverse
coarse face. The finite charge alphabet fixes the packet bound before
positions and private indices. Both orientations preserve the original
literal run interval and the entire owner-charge vector.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

private theorem actualAdjacent_symm_private {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {U : Finset (Site d)} {D E : HalfOpenLatticeBox d}
    (h : ActualCarrierOwnersAdjacent F x U D E) : ActualCarrierOwnersAdjacent F x U E D := by
  obtain ⟨hne, u, hu, v, hv, ⟨j, hj, ht⟩, huD, hvE⟩ := h
  exact ⟨hne.symm, v, hv, u, hu, ⟨j, hj.symm, fun k hk => (ht k hk).symm⟩, hvE, huD⟩

theorem TwoAxisCondition.exists_privateRoutedEdgePalette_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap A slots pitch clearance guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
      (B : HalfOpenLatticeBox 4) {V : Type} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
      (T : CommonIntervalOwnerRouting F x P B run owner) (D E : V),
      T.weight D E ≠ 0 → (owner D ∈ nearbyAssignedBoxes F x A anchor) →
      (owner E ∈ nearbyAssignedBoxes F x A anchor) →
      ∀ (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)), c ∈ W → -c ∈ W →
      ∀ (L : ℕ) (hL : M ∣ L), 0 < L → B.upper run = B.lower run + (L : ℤ) →
      1 ≤ nearFactor * F.scale → a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch → ∀ slot : Fin slots,
      ∃ face : Fin 4, face ≠ run ∧
        ∃ packet : ActualProtectedPositivePacket F x P A (A + 3) (a * M) pitch clearance anchor
          slot.val (.rod face run), packet.packet.count ≤ K ∧
          (∀ k, (packet.packet.box k).lower run = B.lower run ∧
            (packet.packet.box k).upper run = B.lower run + (L : ℤ)) ∧
          (∀ k j, j ≠ run → (a : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
            (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
          (∀ k, (a : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
            (a : ℤ) ≤ (packet.packet.box k).upper face - packet.center face) ∧
          (∀ k, FitsOrientedSharedFace (owner D) (owner E) face (packet.center face) (packet.packet.box k) ∨
            FitsOrientedSharedFace (owner E) (owner D) face (packet.center face) (packet.packet.box k)) ∧
          (Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (guard : ℤ)) ∧
          ∀ H, actualCarrierVector F x P packet.region H = faceOwnerCharge (owner E) (owner D) H
            (projectedRunChargeMap P run M (fun R hR => hM R hR run) (B.lower run) L hL c) := by
  obtain ⟨K, gen⟩ := hP.exists_actualRunPalette_bound run M a hMpos ha haM hM W
  refine ⟨K, ?_⟩
  intro nf gap A slots pitch clearance guard F x anchor B V _ owner T D E hDE hDc hEc c hc hnc
    L hL hpos hend hnear hextent hbudget hpitch slot
  have hBpos : B.lower run < B.upper run := by
    rw [hend]
    exact lt_add_of_pos_right _ (by exact_mod_cast hpos)
  obtain ⟨face, hface, horient, hoverlap⟩ := T.transverse D E hDE
  obtain ⟨f, hf⟩ := Fin.exists_succAbove_eq hface
  let axes : Fin 3 ≃ Fin 3 := Equiv.swap 0 f
  have haxis : run.succAbove (axes 0) = face := by simpa only [axes, Equiv.swap_apply_left] using hf
  have hadj := T.adjacent D E hDE (B.lower run) le_rfl hBpos
  have hrange := T.interval_inside_edge_owners hBpos D E hDE
  rw [hend] at hrange
  rcases horient with h | h
  · let level := (owner D).upper face
    have hDf : (owner D).upper (run.succAbove (axes 0)) = level := by rw [haxis]
    have hEf : (owner E).lower (run.succAbove (axes 0)) = level := by rw [haxis]; exact h.symm
    have ho : ∀ j ≠ run.succAbove (axes 0), sharedFaceLower (owner D) (owner E) j < sharedFaceUpper (owner D) (owner E) j := by
      simpa only [haxis] using hoverlap
    obtain ⟨m, hm, raw, hTile, hcharge⟩ := gen F x axes (-c) hnc _ (owner D) (owner E) hadj level
      (B.lower run) L hL hnear hDf hEf ho hextent hbudget hpitch slot hrange
    let packet := raw.toActualProtectedPositivePacket F x anchor level hadj hnear hDc hEc hDf hEf ho
      hextent hbudget slot hm hpitch hrange
    have hreg : packet.region = raw.shiftedRegion level := by
      change (Finset.univ.biUnion (fun k => (protectedRunBox raw
        (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))) k).finsetCells)) = _
      simp only [actualFacePaletteBase, if_true]
      exact protectedRunBox_union raw level
    refine ⟨run.succAbove (axes 0), Fin.succAbove_ne _ _, packet, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hn := raw.normal k
      change ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
        (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))))).lower run = B.lower run ∧
        ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
          (actualFacePaletteBase (owner D) (owner E) (run.succAbove (axes 0)) level
            (run.succAbove (axes 0))))).upper run = B.lower run + (L : ℤ)
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm, zero_add] using hn
    · intro k j hj
      exact raw.protectedRun_transverse_width_bounds ha _ k j hj
    · intro k
      exact raw.protectedRun_face_depths _ k
    · intro k
      have room := actual_protectedRunFaceRoom hadj hnear (run.succAbove (axes 0)) run level (B.lower run) L
        hDf hEf ho hextent hbudget slot hrange
      exact Or.inl (raw.protected_fits _ pitch clearance slot.val (fun _ => true) hm hpitch (owner D) (owner E)
        room.negative_face room.positive_face room.negative_room room.positive_room room.literal_interval room.private_room k)
    · exact raw.protectedRun_separated _
    · intro H
      rw [hreg]
      simpa only [faceOwnerCharge, map_neg, neg_neg, add_comm] using hcharge H
  · let level := (owner E).upper face
    have hEf : (owner E).upper (run.succAbove (axes 0)) = level := by rw [haxis]
    have hDf : (owner D).lower (run.succAbove (axes 0)) = level := by rw [haxis]; exact h.symm
    have ho : ∀ j ≠ run.succAbove (axes 0), sharedFaceLower (owner E) (owner D) j < sharedFaceUpper (owner E) (owner D) j := by
      intro j hj
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hoverlap j (by rwa [← haxis])
    have hrange' : sharedFaceLower (owner E) (owner D) run ≤ B.lower run ∧
        B.lower run + (L : ℤ) ≤ sharedFaceUpper (owner E) (owner D) run := by
      simpa only [sharedFaceLower, sharedFaceUpper, max_comm, min_comm] using hrange
    have hadj' := actualAdjacent_symm_private hadj
    obtain ⟨m, hm, raw, hTile, hcharge⟩ := gen F x axes c hc _ (owner E) (owner D) hadj' level
      (B.lower run) L hL hnear hEf hDf ho hextent hbudget hpitch slot hrange'
    let packet := raw.toActualProtectedPositivePacket F x anchor level hadj' hnear hEc hDc hEf hDf ho
      hextent hbudget slot hm hpitch hrange'
    have hreg : packet.region = raw.shiftedRegion level := by
      change (Finset.univ.biUnion (fun k => (protectedRunBox raw
        (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))) k).finsetCells)) = _
      simp only [actualFacePaletteBase, if_true]
      exact protectedRunBox_union raw level
    refine ⟨run.succAbove (axes 0), Fin.succAbove_ne _ _, packet, hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hn := raw.normal k
      change ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
        (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
          (run.succAbove (axes 0))))).lower run = B.lower run ∧
        ((raw.box k).translate (Pi.single (run.succAbove (axes 0))
          (actualFacePaletteBase (owner E) (owner D) (run.succAbove (axes 0)) level
            (run.succAbove (axes 0))))).upper run = B.lower run + (L : ℤ)
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne (Fin.succAbove_ne _ _).symm, zero_add] using hn
    · intro k j hj
      exact raw.protectedRun_transverse_width_bounds ha _ k j hj
    · intro k
      exact raw.protectedRun_face_depths _ k
    · intro k
      have room := actual_protectedRunFaceRoom hadj' hnear (run.succAbove (axes 0)) run level (B.lower run) L
        hEf hDf ho hextent hbudget slot hrange'
      exact Or.inr (raw.protected_fits _ pitch clearance slot.val (fun _ => true) hm hpitch (owner E) (owner D)
        room.negative_face room.positive_face room.negative_room room.positive_room room.literal_interval room.private_room k)
    · exact raw.protectedRun_separated _
    · intro H
      rw [hreg]
      exact hcharge H

end ContinuousRectangleTilings
