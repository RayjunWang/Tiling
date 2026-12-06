import Theorems.RectangleTilingsReceiverWindowInventory

/-! Incoming source fragments may occupy a chosen proper emitting subwindow. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.exists_closedFaceSourceWindowInventory
    {P : Finset (Box 3)} {V : Type} {cell : V → HalfOpenLatticeBox 3}
    {M a K gap clear : ℕ} {src dst : V}
    (W : OrientedFatFaceFrame cell (a * M + gap) src dst)
    {q : RectangleChargeRing P}
    (packet : DirectedFacePacket (K := K) P (W.trim (a * M) gap le_rfl) q gap) (ha : 0 < a)
    {fat : ℤ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (v : Fin A.count) (upper : Bool) (hGap : clear ≤ gap)
    (hNormal : (A.cell v).lower W.frame.axis ≤ (cell src).lower W.frame.axis ∧
      (cell src).upper W.frame.axis ≤ (A.cell v).upper W.frame.axis)
    (hTangent : ∀ j ≠ W.frame.axis, (A.cell v).lower j ≤ W.frame.box.lower j ∧
      W.frame.box.upper j ≤ (A.cell v).upper j)
    (hLevel : W.frame.level = if upper then (cell src).upper W.frame.axis
      else (cell src).lower W.frame.axis)
    (hShared : if upper then (cell src).upper W.frame.axis = (A.cell v).upper W.frame.axis
      else (cell src).lower W.frame.axis = (A.cell v).lower W.frame.axis)
    (hClosed : A.closedFace v W.frame.axis upper)
    (hPos : (cell src).lower W.frame.axis < (cell src).upper W.frame.axis) :
    ∃ H : Fin packet.count → HalfOpenLatticeBox 3,
      (Finset.univ.biUnion fun p => (H p).finsetCells) = (cell src).finsetCells ∩ packet.region ∧
      (∀ p, (H p).IsNestedIn (A.cell v)) ∧
      (∀ p j, (a : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
      (∀ p, A.HoleClear clear v (H p)) ∧
      Pairwise (fun p r => (H p).SeparatedBy (H r) (clear : ℤ)) := by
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
  exact Q.exists_closedFaceWindowInventory X ha A v upper hGap hNormal hTangent hLevel hShared hClosed hPos

end ContinuousRectangleTilings
