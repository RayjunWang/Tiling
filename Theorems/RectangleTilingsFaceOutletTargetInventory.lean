import Theorems.RectangleTilingsFaceOutletReceiverInventory

/-! Read the actual outgoing packet in the receiving regular box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- The positive packet gives literal outgoing holes in its target cell.
This is the same geometric inventory as the source record after
reversing the directed incidence and charge. -/
theorem DirectedFacePacket.exists_targetFragmentInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap : ℕ} {src dst : V} (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell dst).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (cell dst)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p j, ((H p).lower j = (cell dst).lower j ∨ (gap : ℤ) ≤ (H p).lower j - (cell dst).lower j) ∧
        ((H p).upper j = (cell dst).upper j ∨ (gap : ℤ) ≤ (cell dst).upper j - (H p).upper j)) ∧
      (Pairwise fun p r => (H p).SeparatedBy (H r) (gap : ℤ)) := by
  let X : OrientedFatFaceFrame cell (a * M + gap) dst src := ⟨W.frame, W.incident.symm⟩
  let Q : DirectedFacePacket (K := K) P (X.trim (a * M) gap le_rfl) (-q) gap :=
    { count := packet.count
      count_le := packet.count_le
      boxes := packet.boxes
      disjoint := packet.disjoint
      separated := packet.separated
      thickness := packet.thickness
      cross := packet.cross
      inside := packet.inside
      incident := by rw [Finset.union_comm]; exact packet.incident
      positive := packet.positive
      sourceCharge := by rw [neg_neg]; exact packet.targetCharge
      targetCharge := packet.sourceCharge }
  exact Q.exists_sourceFragmentInventory X ha

end ContinuousRectangleTilings
