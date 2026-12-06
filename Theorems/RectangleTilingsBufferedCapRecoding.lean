import Theorems.RectangleTilingsCapReceiverRecodingJoin

/-! The original cap packet is preserved exactly through buffered recoding. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem fixedReceiverBuffer_packet_readback (cap receiver : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (buffer : ℕ)
    (hR : ∀ j, receiver.lower j ≤ receiver.upper j)
    (hMeet : if reflected then receiver.upper axis = cap.lower axis else cap.upper axis = receiver.lower axis)
    (packet : Finset (Site 3)) (hIncident : packet ⊆ cap.finsetCells ∪ receiver.finsetCells) :
    (fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∩ packet = receiver.finsetCells ∩ packet := by
  classical
  have hContains := fixedReceiverBuffer_contains receiver axis reflected buffer hR
  have hFace := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).1
  have hDisjoint : Disjoint cap.finsetCells (fixedReceiverBuffer receiver axis reflected buffer).finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hc hr
    have hc := (cap.mem_finsetCells_iff u).mp hc axis
    have hr := ((fixedReceiverBuffer receiver axis reflected buffer).mem_finsetCells_iff u).mp hr axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet hFace <;> omega
  ext u
  constructor
  · rintro hu
    obtain ⟨hf, hp⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp (hIncident hp) with hc | hr
    · exact (Finset.disjoint_left.mp hDisjoint hc hf).elim
    · exact Finset.mem_inter.mpr ⟨hr, hp⟩
  · rintro hu
    obtain ⟨hr, hp⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨hContains.finsetCells_subset hr, hp⟩

theorem FiniteRegionTiling.join_buffered_cap_receiver_recoding
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (cap receiver later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool) (buffer : ℕ)
    (hR : ∀ j, receiver.lower j ≤ receiver.upper j) (hLater : ∀ j, later.lower j ≤ later.upper j)
    (hCapMeet : if reflected then receiver.upper axis = cap.lower axis else cap.upper axis = receiver.lower axis)
    (hLaterMeet : if reflected then later.upper axis = (fixedReceiverBuffer receiver axis reflected buffer).lower axis
      else (fixedReceiverBuffer receiver axis reflected buffer).upper axis = later.lower axis)
    (hTangent : ∀ j ≠ axis, later.lower j ≤ receiver.lower j ∧ receiver.upper j ≤ later.upper j)
    (packet holes : Finset (Site 3)) (hIncident : packet ⊆ cap.finsetCells ∪ receiver.finsetCells)
    (hLiteral : holes = receiver.finsetCells ∩ packet)
    (X : ExteriorReceiver P M a K gap
      (receiverExtensionEnclosure (fixedReceiverBuffer receiver axis reflected buffer) later axis))
    (hAxis : X.axis = axis) (hReflected : X.reflected = reflected)
    (hCapOutside : FiniteRegionTiling P (cap.finsetCells \ packet))
    (hCapPacket : FiniteRegionTiling P packet)
    (hRecoder : FiniteRegionTiling P
      ((((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells) \ holes) ∪ X.output)) :
    FiniteRegionTiling P
      ((cap.finsetCells ∪ ((fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∪ later.finsetCells)) ∪ X.output) := by
  have hContains := fixedReceiverBuffer_contains receiver axis reflected buffer hR
  have hFace := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).1
  have hBufferedOrder (j) : (fixedReceiverBuffer receiver axis reflected buffer).lower j ≤
      (fixedReceiverBuffer receiver axis reflected buffer).upper j := by
    have hh := fixedReceiverBuffer_fat receiver axis reflected buffer 0 (Nat.zero_le _) (hR axis)
      (fun j _ => sub_nonneg.mpr (hR j)) j
    omega
  have hCapMeetBuffered : if reflected then (fixedReceiverBuffer receiver axis reflected buffer).upper axis = cap.lower axis
      else cap.upper axis = (fixedReceiverBuffer receiver axis reflected buffer).lower axis := by
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hCapMeet hFace ⊢ <;> omega
  have hTangentBuffered (j) (hj : j ≠ axis) : later.lower j ≤
      (fixedReceiverBuffer receiver axis reflected buffer).lower j ∧
      (fixedReceiverBuffer receiver axis reflected buffer).upper j ≤ later.upper j := by
    obtain ⟨hl, hu⟩ := (fixedReceiverBuffer_keeps_cap_face receiver axis reflected buffer).2 j hj
    rw [hl, hu]
    exact hTangent j hj
  have hIncidentBuffered : packet ⊆ cap.finsetCells ∪ (fixedReceiverBuffer receiver axis reflected buffer).finsetCells :=
    hIncident.trans (Finset.union_subset_union_right hContains.finsetCells_subset)
  have hLiteralBuffered : holes = (fixedReceiverBuffer receiver axis reflected buffer).finsetCells ∩ packet :=
    hLiteral.trans (fixedReceiverBuffer_packet_readback cap receiver axis reflected buffer hR hCapMeet packet hIncident).symm
  exact FiniteRegionTiling.join_cap_receiver_recoding cap (fixedReceiverBuffer receiver axis reflected buffer) later
    axis reflected hBufferedOrder hLater hCapMeetBuffered hLaterMeet hTangentBuffered packet holes
    hIncidentBuffered hLiteralBuffered X hAxis hReflected hCapOutside hCapPacket hRecoder

end ContinuousRectangleTilings
