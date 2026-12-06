import Theorems.RectangleTilingsDepartureReceivers

/-! Whole native outlets give actual legal old fragments in the positive comb. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours TerminalEscapes

theorem RawWholeFingerGeometry.outlet_inventory_in_remainderChart {κ ι : Type} [Fintype κ]
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
    {N rodCount gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
    (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N rodCount mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)
    {fat : ℤ} (A : ExteriorFatChart fat
      (PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
        level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
            (nativeRoomStart room) (nativeRoomHeight room))))
    (hFat : 0 < fat) (i : κ) (mark : Fin A.count)
    (hCell : A.cell mark = nativeDepartureColumn mesh room q level length i)
    {P : Finset (Box 3)} {M a K packetGap clear : ℕ}
    (X : ExteriorReceiver P M a K packetGap (wholeNativeEnclosure mesh room q y i)) (ha : 0 < a)
    (hAxis : X.axis = 0)
    (hReflected : X.reflected = decide (level + (length : ℤ) ≤ nativeRoomStart room i))
    (hHeight : X.height ≤ gap) (hGap : clear ≤ packetGap)
    (hFrame : ∀ j : Fin 2, q i j ≤ X.frame.frame.box.lower j.succ ∧
      X.frame.frame.box.upper j.succ ≤ q i j + (mesh : ℤ)) :
    ∃ H : Fin X.packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = X.output ∧
      (∀ p, (H p).IsNestedIn (A.cell mark)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear mark (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
  classical
  let old := tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (square mesh (q i))
  have hFit := G.outlet_normal_fits_departureColumn S i X hAxis hReflected hHeight
  have hFA : X.frame.frame.axis = 0 := X.frame_axis.trans hAxis
  have hOldSub : old.finsetCells ⊆ PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room) i := by
    intro u hu
    change u ∈ (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (square mesh (q i))).finsetCells at hu
    rw [← tailPrismCells_box] at hu
    obtain ⟨hl, hh, hp⟩ := (mem_tailPrismCells _ _ _ u).mp hu
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hl, hh,
      piece_subset_cells mesh (nativeRoomBase room i) (q i) (y i) 2
        (target_mem mesh (nativeRoomBase room i) (q i) (y i) hp)⟩
  have hOmit : Disjoint
      (PrivateWrapper.arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
        level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
        (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY \
          Finset.univ.biUnion (PrivateWrapper.localArena mesh (nativeRoomBase room) q y
            (nativeRoomStart room) (nativeRoomHeight room))) old.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hu ho
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hOldSub ho⟩)
  have hOldPos (j : Fin 3) : old.lower j < old.upper j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · change nativeRoomStart room i < nativeRoomStart room i + (nativeRoomHeight room i : ℤ)
      have hh := G.fat i 0
      rw [← G.source_height_cast i] at hh
      have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
      omega
    · change q i j < q i j + (mesh : ℤ)
      have hm : (0 : ℤ) < mesh := Int.natCast_pos.mpr mesh.pos
      omega
  have hOldEnd : old.upper 0 = (room i).upper 0 := by
    change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = _
    rw [G.source_height_cast]
    dsimp [nativeRoomStart]
    omega
  have hClose : A.closedFace mark 0 X.reflected := by
    apply A.closedFace_of_full_obstacle hFat mark old 0 X.reflected hOmit hOldPos
    · intro j hj
      rw [hCell]
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨le_rfl, le_rfl⟩
    · rw [hCell]
      have hh := hFit.2.2.1
      cases hb : X.reflected <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hh ⊢
      · exact hh.trans hOldEnd.symm
      · exact hh
  apply X.packet.exists_closedFaceWindowInventory X.frame ha A mark X.reflected hGap
  · change (A.cell mark).lower X.frame.frame.axis ≤ X.receivingBox.lower X.frame.frame.axis ∧
      X.receivingBox.upper X.frame.frame.axis ≤ (A.cell mark).upper X.frame.frame.axis
    rw [hFA, hCell]
    exact ⟨hFit.1, hFit.2.1⟩
  · intro j hj
    rw [hFA] at hj
    rw [hCell]
    fin_cases j
    · exact (hj rfl).elim
    · exact hFrame 0
    · exact hFrame 1
  · change X.frame.frame.level = if X.reflected then X.receivingBox.upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis
    rw [X.frame_level, hFA, hAxis]
    cases hb : X.reflected <;>
      simp [hb, ExteriorReceiver.receivingBox, hAxis, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab]
  · change if X.reflected then X.receivingBox.upper X.frame.frame.axis = (A.cell mark).upper X.frame.frame.axis
      else X.receivingBox.lower X.frame.frame.axis = (A.cell mark).lower X.frame.frame.axis
    rw [hFA, hCell]
    exact hFit.2.2.2
  · simpa only [hFA] using hClose
  · change X.receivingBox.lower X.frame.frame.axis < X.receivingBox.upper X.frame.frame.axis
    rw [hFA]
    have hh : (0 : ℤ) < X.height := Int.natCast_pos.mpr X.height_pos
    cases hb : X.reflected <;>
      simp [ExteriorReceiver.receivingBox, hAxis, hb, HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] <;> omega

end ContinuousRectangleTilings
