import Theorems.RectangleTilingsProtectedPuncturePartition

/-! Join early positive native pieces and late positive packet-avoiding bulk. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Each native piece positively fills its local complement together
with its literal outgoing packet. The bulk avoids exactly those
packets. Its neutrality follows from the full physical charge equation,
without requiring any individual native charge to vanish. -/
theorem FiniteRegionTiling.close_nativePacketBulk {d : ℕ} {P : Finset (Box d)} {κ : Type*}
    (I : Finset κ) (B reserved : Finset (Site d))
    (node old output : κ → Finset (Site d))
    (hNodeInside : ∀ i ∈ I, node i ⊆ B \ reserved)
    (hOld : ∀ i ∈ I, old i ⊆ node i)
    (hNodePair : (I : Set κ).PairwiseDisjoint node)
    (hOutput : ∀ i ∈ I, output i ⊆ B \ (reserved ∪ I.biUnion node))
    (hOutputPair : (I : Set κ).PairwiseDisjoint output)
    (hNative : ∀ i ∈ I, FiniteRegionTiling P ((node i \ old i) ∪ output i))
    (hBulk : finiteRegionCharge P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output) = 0 →
      FiniteRegionTiling P ((B \ (reserved ∪ I.biUnion node)) \ I.biUnion output))
    (hWhole : finiteRegionCharge P (B \ (reserved ∪ I.biUnion old)) = 0) :
    FiniteRegionTiling P (B \ (reserved ∪ I.biUnion old)) := by
  classical
  let exterior := B \ (reserved ∪ I.biUnion node)
  let outputs := I.biUnion output
  let native := I.biUnion fun i => (node i \ old i) ∪ output i
  let pieces := I.biUnion fun i => node i \ old i
  have hOutputs : outputs ⊆ exterior := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact hOutput i hi hx
  have hExteriorNode (i : κ) (hi : i ∈ I) : Disjoint exterior (node i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩))
  have hNativePair : (I : Set κ).PairwiseDisjoint (fun i => (node i \ old i) ∪ output i) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp (hNodePair hi hj hij) (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (hOutput j hj hy) (Finset.mem_sdiff.mp hx).1
    · exact Finset.disjoint_left.mp (hExteriorNode j hj) (hOutput i hi hx) (Finset.mem_sdiff.mp hy).1
    · exact Finset.disjoint_left.mp (hOutputPair hi hj hij) hx hy
  have hNativeTile : FiniteRegionTiling P native := FiniteRegionTiling.biUnion I _ hNativePair hNative
  have hNativeExact : native = pieces ∪ outputs := by
    ext x
    simp only [native, pieces, outputs, Finset.mem_biUnion, Finset.mem_union]
    aesop
  have hCorePartition : pieces ∪ exterior = B \ (reserved ∪ I.biUnion old) := by
    rw [Finset.union_comm]
    exact protected_enclosure_partition B reserved I node old hNodeInside hOld hNodePair
  have hPartition : native ∪ (exterior \ outputs) = B \ (reserved ∪ I.biUnion old) := by
    rw [hNativeExact, ← hCorePartition]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hOut : x ∈ outputs → x ∈ exterior := fun hx => hOutputs hx
    tauto
  have hApart : Disjoint native (exterior \ outputs) := by
    apply Finset.disjoint_left.mpr
    intro x hx hb
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hx with hn | ho
    · exact Finset.disjoint_left.mp (hExteriorNode i hi) (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hn).1
    · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨i, hi, ho⟩)
  have hCharge := finiteRegionCharge_union P native (exterior \ outputs) hApart
  rw [hPartition, hWhole, hNativeTile.charge_eq_zero, zero_add] at hCharge
  have hBulkTile : FiniteRegionTiling P (exterior \ outputs) := hBulk hCharge.symm
  exact hPartition ▸ hNativeTile.union hBulkTile hApart

end ContinuousRectangleTilings
