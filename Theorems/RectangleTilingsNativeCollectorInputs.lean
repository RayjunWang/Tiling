import Theorems.RectangleTilingsNativeCapPartition

/-! Whole old physical boxes remain in their native nodes, which avoid every full foreign carrier. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G

theorem RawWholeFingerGeometry.nativeSourceBox_eq_room (i : κ) :
    tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i) = room i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl
  · change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) = (room i).upper 0
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    omega
  · rfl

theorem RawWholeFingerGeometry.wholePhysical_subset_nativeArena (i : κ) :
    (physical i).finsetCells ⊆ PrivateWrapper.localArena mesh (nativeRoomBase room) q y
      (nativeRoomStart room) (nativeRoomHeight room) i := by
  apply native_port_subset_localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) physical
  intro j
  rw [G.nativeSourceBox_eq_room]
  exact G.contains j

include S

theorem RawWholeFingerGeometry.native_inside_foreign_complement
    (I : Finset ι) (hIJ : I ⊆ J) (hOther : ∀ r ∈ I, ∀ i, r ≠ own i)
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0) (i : κ) :
    PrivateWrapper.localArena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room) i ⊆
      ambient.finsetCells \ I.biUnion (fun r => (R r).finsetCells) := by
  intro u hu
  have hInside : u ∈ ambient.finsetCells := G.selected_arena_inside S hLo hHi
    (PrivateWrapper.local_subset_arena mesh (nativeRoomBase room) q y (nativeRoomStart room) (nativeRoomHeight room)
      level length (PrivateWrapper.leftEdge (RodPrivateColumns.transverse ambient) margin)
      (PrivateWrapper.rightEdge (RodPrivateColumns.transverse ambient) margin) spineY
      (fun i j => (G.inside i j.succ).2.1) S.sourceX i hu)
  apply Finset.mem_sdiff.mpr ⟨hInside, ?_⟩
  intro hf
  obtain ⟨r, hr, hR⟩ := Finset.mem_biUnion.mp hf
  exact Finset.disjoint_left.mp (S.native.localArena_protected i (Finset.mem_univ _) r (hIJ hr) (hOther r hr i)) hu hR

end ContinuousRectangleTilings
