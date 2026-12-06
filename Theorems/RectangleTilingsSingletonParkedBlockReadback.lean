import Theorems.RectangleTilingsSingletonParkedCollectorBlocks

/-! Enumerate the truly parked original terminals in a phase block.
Each catalogue key retains exactly its own projected port. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_singletonParkedBlockData {ν ε τ : Type}
    (minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ)
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (F : Finset ε) (T : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (old : τ → HalfOpenLatticeBox 3) (upper : τ → Bool)
    (hNative : N.card ≤ nativeCount) (hCarrier : F.card + T.card ≤ carrierCount)
    (G : ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
        B N F T W foreign (fun p => T.filter fun q => q = p) old
        (fun p => parkedTerminalFrame oldClear (old p)) upper) :
    Nonempty (BoundaryGroupedBlockData minimum nativeCount carrierCount 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      B (N.biUnion (fun p => (W p).finsetCells) ∪ F.biUnion (fun p => (foreign p).finsetCells))
      (T.biUnion (fun p => (old p).finsetCells))) := by
  have hRead : (T.biUnion fun p => (T.filter fun q => q = p).biUnion (fun q => (old q).finsetCells)) =
      T.biUnion (fun p => (old p).finsetCells) := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨q, hq, hOld⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_biUnion.mpr ⟨q, (Finset.mem_filter.mp hq).1, hOld⟩
    · intro hu
      obtain ⟨p, hp, hOld⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, hOld⟩⟩
  have h := G.toBlockData hNative hCarrier
  rw [hRead] at h
  exact h

end ContinuousRectangleTilings
