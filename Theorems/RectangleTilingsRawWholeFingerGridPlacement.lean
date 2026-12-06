import Theorems.RectangleTilingsRawWholeFingerPlacement
import Theorems.RectangleTilingsSelectedGridMargin

/-! Actual selected whole-finger placements retain the final coarse-grid margin. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem RawWholeFingerGeometry.exists_selectedPlacement_gridMargin {κ ι : Type} [Fintype κ]
    {ambient : HalfOpenLatticeBox 3} {physical room : κ → HalfOpenLatticeBox 3}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (J : Finset ι) (R : ι → HalfOpenLatticeBox 3) (normal : ι → Fin 3) (own : κ → ι)
    (N K gap margin length : ℕ)
    (hN : Fintype.card κ ≤ N) (hK : J.card ≤ K) (hLength : (mesh : ℕ) ∣ length)
    (hRodWidth : ∀ r ∈ J, ∀ j, j ≠ normal r → (R r).upper j - (R r).lower j ≤
      (wholeFingerWidth bound mesh capDepth : ℤ))
    (hColumnRoom : ∀ j : Fin 2,
      2 * (lookupWidth N (N + K) mesh (wholeFingerWidth bound mesh capDepth) mesh gap : ℤ) + mesh + 2 * margin ≤
        ambient.upper j.succ - ambient.lower j.succ)
    (hEscapeRoom : 2 * reach N mesh mesh mesh gap + mesh ≤ ambient.upper 2 - ambient.lower 2)
    (hSpineRoom : 2 * PrivateSpinePlacement.searchRadius N K mesh
      (wholeFingerWidth bound mesh capDepth) mesh gap + mesh + 2 * margin ≤ ambient.upper 2 - ambient.lower 2)
    (hRawCarrier : ∀ i r, r ∈ J → r ≠ own i →
      (physical i).SeparatedBy (R r)
        (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap +
          3 * (wholeFingerExpansion mesh capDepth : ℤ)))
    (hRawPair : Pairwise fun i k => (physical i).SeparatedBy (physical k)
      (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap +
        6 * (wholeFingerExpansion mesh capDepth : ℤ)))
    (hMovieRoom : (PrivateCommonInterval.budget N K mesh length
      (wholeFingerWidth bound mesh capDepth) gap : ℤ) + mesh + 2 * margin ≤ hi - lo) :
    ∃ q y level spineY, PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
      (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
      N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY ∧
      ∀ i, y i + 2 * (mesh : ℤ) ≤ ambient.upper 2 := by
  classical
  have hOrder (i : κ) : (room i).lower 0 ≤ (room i).upper 0 := (G.inside i 0).2.1
  have hEq (i : κ) := nativeRoom_prism_eq room hOrder i
  have hCarrier (i : κ) (r : ι) (hr : r ∈ J) (hri : r ≠ own i) :
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).SeparatedBy (R r)
        (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap) := by
    rw [hEq i]
    exact controlled_enclosure_avoids (physical i) (room i) (R r) (wholeFingerExpansion mesh capDepth)
      (radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap)
      (G.expansion i) (by simpa only [add_comm, add_left_comm, add_assoc] using hRawCarrier i r hr hri)
  have hPair : Pairwise fun i k =>
      (tailPrismBox (nativeRoomStart room i) (nativeRoomHeight room i) (nativeRoomBase room i)).SeparatedBy
        (tailPrismBox (nativeRoomStart room k) (nativeRoomHeight room k) (nativeRoomBase room k))
        (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap) := by
    intro i k hik
    rw [hEq i, hEq k]
    exact controlled_enclosures_separated (physical i) (physical k) (room i) (room k)
      (wholeFingerExpansion mesh capDepth)
      (2 * radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + gap)
      (G.expansion i) (G.expansion k) (by simpa only [add_comm, add_left_comm, add_assoc] using hRawPair hik)
  have hHeight (i : κ) : nativeRoomHeight room i ≤ wholeFingerWidth bound mesh capDepth := by
    have hc : (nativeRoomHeight room i : ℤ) = (room i).upper 0 - (room i).lower 0 :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hOrder i))
    have hh := G.width i 0
    exact Int.ofNat_le.mp (by omega)
  obtain ⟨q, y, level, spineY, hS, hMargin⟩ := PrivateWrapper.exists_selectedPlacement_gridMargin J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length (wholeFingerWidth bound mesh capDepth)
    hN hK hLength (fun i j => G.inside i j.succ) (fun i j => G.fat i j.succ)
    (fun i j => G.width i j.succ) hRodWidth hColumnRoom hEscapeRoom hSpineRoom hCarrier hPair hHeight
    (fun r hr hn => hRodWidth r hr 0 (Ne.symm hn)) hMovieRoom
  refine ⟨q, y, level, spineY, hS, ?_⟩
  intro i
  have hh := hMargin i
  change y i + (mesh : ℤ) + (mesh : ℤ) ≤ ambient.upper 2 at hh
  omega


end ContinuousRectangleTilings
