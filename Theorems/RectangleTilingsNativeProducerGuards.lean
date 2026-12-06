import Theorems.RectangleTilingsWholeFingerPositiveOutlets
import Theorems.RectangleTilingsSelectedWrapperPhaseSlices
import Theorems.RectangleTilingsProducerWindowGeometry

/-! Actual first native producers inherit arbitrarily strong later guards
from the original physical spacing. Their local escape gap stays fixed;
no later radius is fed back into that first gap or producer width. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

variable {κ ι : Type} [Fintype κ]
  {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
  {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
  (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
  {J : Finset ι} {R : ι → HalfOpenLatticeBox 3} {normal : ι → Fin 3} {own : κ → ι}
  {N K gap margin length : ℕ} {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : PrivateWrapper.SelectedPlacement J (nativeRoomBase room) R normal own
    (nativeRoomStart room) (nativeRoomHeight room) (RodPrivateColumns.transverse ambient) lo hi phase
    N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin length q y level spineY)

include G S

theorem RawWholeFingerGeometry.nativeProducer_room_expansion :
    let radius := RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    ∀ i j, (wholeNativeEnclosure mesh room q y i).upper j - (room i).upper j ≤ radius ∧
      (room i).lower j - (wholeNativeEnclosure mesh room q y i).lower j ≤ radius := by
  intro radius i j
  have hRadius : 0 ≤ radius := by
    change 0 ≤ RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    rw [← S.radiusNat_cast]
    exact Int.natCast_nonneg _
  refine Fin.cases ?_ (fun k => ?_) j
  · change nativeRoomStart room i + (nativeRoomHeight room i : ℤ) - (room i).upper 0 ≤ radius ∧
      (room i).lower 0 - nativeRoomStart room i ≤ radius
    rw [G.source_height_cast]
    dsimp only [nativeRoomStart]
    constructor <;> omega
  · have hb := hull_local_bound mesh (nativeRoomBase room i) (q i) (y i)
      ((PrivateColumnPlacement.lookupWidth N (N + K) mesh (wholeFingerWidth bound mesh capDepth) mesh gap : ℤ) + margin)
      (reach N mesh mesh mesh gap) (by positivity) (reach_nonneg _ _ _ _ _ mesh.pos)
      (S.sourceFat i) (fun j => (S.native.columns i (Finset.mem_univ _) j).2.2.1)
      (S.native.escape.near i (Finset.mem_univ _)) k
    change (hull mesh (nativeRoomBase room i) (q i) (y i)).upper k - (room i).upper k.succ ≤ radius ∧
      (room i).lower k.succ - (hull mesh (nativeRoomBase room i) (q i) (y i)).lower k ≤ radius
    dsimp only [nativeRoomBase, RodPrivateColumns.transverse] at hb ⊢
    dsimp only [radius, RodTerminalEscapes.radius]
    omega

theorem RawWholeFingerGeometry.nativeProducer_physical_expansion :
    let expansion := 3 * (wholeFingerExpansion mesh capDepth : ℤ) +
      RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin
    ∀ i j, (wholeNativeEnclosure mesh room q y i).upper j - (physical i).upper j ≤ expansion ∧
      (physical i).lower j - (wholeNativeEnclosure mesh room q y i).lower j ≤ expansion := by
  intro expansion i j
  have hr := G.nativeProducer_room_expansion S i j
  have hp := G.expansion i j
  dsimp only [expansion]
  omega

theorem RawWholeFingerGeometry.nativeProducer_pair_guard (clear : ℤ)
    (hPair : Pairwise fun i k => (physical i).SeparatedBy (physical k)
      (2 * (3 * (wholeFingerExpansion mesh capDepth : ℤ) +
        RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin) + clear)) :
    Pairwise fun i k => (wholeNativeEnclosure mesh room q y i).SeparatedBy
      (wholeNativeEnclosure mesh room q y k) clear := by
  intro i k hik
  obtain ⟨j, hh | hh⟩ := hPair hik
  all_goals
    have hi := G.nativeProducer_physical_expansion S i j
    have hk := G.nativeProducer_physical_expansion S k j
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

theorem RawWholeFingerGeometry.nativeProducer_foreign_guard (clear : ℤ) (W : HalfOpenLatticeBox 3)
    (hGuard : ∀ i, (physical i).SeparatedBy W
      (3 * (wholeFingerExpansion mesh capDepth : ℤ) +
        RodTerminalEscapes.radius N K mesh (wholeFingerWidth bound mesh capDepth) mesh gap margin + clear)) :
    ∀ i, (wholeNativeEnclosure mesh room q y i).SeparatedBy W clear := by
  intro i
  obtain ⟨j, hh | hh⟩ := hGuard i
  all_goals
    have he := G.nativeProducer_physical_expansion S i j
  · exact ⟨j, Or.inl (by omega)⟩
  · exact ⟨j, Or.inr (by omega)⟩

end ContinuousRectangleTilings
