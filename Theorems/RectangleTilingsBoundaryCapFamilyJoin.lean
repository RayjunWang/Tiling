import Theorems.RectangleTilingsBoundaryFullCapSources
import Theorems.RectangleTilingsNativePacketBulkJoin

/-! Join the actual full-face cap family to the packet-avoiding central bulk. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem ExteriorFatChart.close_boundaryCapFamily
    {P : Finset (Box 3)} {coarse : ℤ} {bulk : Finset (Site 3)}
    (A : ExteriorFatChart coarse bulk) (hCoarse : 0 < coarse)
    (ambient : HalfOpenLatticeBox 3) (hInside : bulk ⊆ ambient.finsetCells)
    (axis : Fin 3) (reflected : Bool) (oldHeight buffer wing capHeight : ℕ)
    (late : ↥(boundaryHostCells A ambient axis reflected) → HalfOpenLatticeBox 3)
    (hLate : ∀ v, (late v).finsetCells ⊆ (A.cell v).finsetCells)
    (reserved : Finset (Site 3)) (output : ↥(boundaryHostCells A ambient axis reflected) → Finset (Site 3)) :
    let caps := fun v : ↥(boundaryHostCells A ambient axis reflected) =>
      (boundaryFullCap (A.cell v) axis reflected oldHeight buffer wing capHeight).finsetCells
    let allCaps := Finset.univ.biUnion caps
    let allLate := Finset.univ.biUnion fun v => (late v).finsetCells
    let allOutput := Finset.univ.biUnion output
    reserved ⊆ bulk \ allLate →
    (∀ v, output v ⊆ (bulk \ allLate) \ reserved) →
    Pairwise (fun v w => Disjoint (output v) (output w)) →
    (∀ v, FiniteRegionTiling P ((caps v ∪ (late v).finsetCells) ∪ output v)) →
    (finiteRegionCharge P (((bulk \ allLate) \ reserved) \ allOutput) = 0 →
      FiniteRegionTiling P (((bulk \ allLate) \ reserved) \ allOutput)) →
    finiteRegionCharge P ((bulk ∪ allCaps) \ reserved) = 0 →
    FiniteRegionTiling P ((bulk ∪ allCaps) \ reserved) := by
  classical
  intro caps allCaps allLate allOutput hReserved hOutput hOutputPair hPositive hFill hWhole
  let β := ↥(boundaryHostCells A ambient axis reflected)
  let node (v : β) := caps v ∪ (late v).finsetCells
  let allNode := Finset.univ.biUnion node
  let whole := bulk ∪ allCaps
  have hEmpty : (Finset.univ : Finset β).biUnion (fun _ => (∅ : Finset (Site 3))) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_, _, hh⟩ := Finset.mem_biUnion.mp hu
    exact Finset.notMem_empty u hh
  have hLateBulk (v : β) : (late v).finsetCells ⊆ bulk := (hLate v).trans (A.cell_subset v)
  have hCapOutside (v : β) : Disjoint (caps v) bulk := by
    apply Finset.disjoint_left.mpr
    intro u hc hb
    have ha := (ambient.mem_finsetCells_iff u).mp (hInside hb) axis
    have hf := (mem_boundaryHostCells A ambient axis reflected v).mp v.property
    change u ∈ (boundaryFullCap (A.cell v) axis reflected oldHeight buffer wing capHeight).finsetCells at hc
    rw [boundaryFullCap_as_slab] at hc
    have hn := ((A.cell v).mem_axisSlab_finsetCells axis _ _ u).mp hc
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hf hn <;> omega
  have hCapPair : Pairwise fun v w : β => Disjoint (caps v) (caps w) := by
    intro v w hne
    apply Finset.disjoint_left.mpr
    intro u hv hw
    apply Set.disjoint_left.mp (A.disjoint (fun he => hne (Subtype.ext he)))
    · apply ((A.cell v).mem_finsetCells_iff _).mp
      apply (A.boundaryHost_update_mem hCoarse ambient axis reflected v v.property u).mpr
      change u ∈ (boundaryFullCap (A.cell v) axis reflected oldHeight buffer wing capHeight).finsetCells at hv
      rw [boundaryFullCap_as_slab] at hv
      exact (((A.cell v).mem_axisSlab_finsetCells axis _ _ u).mp hv).2.2
    · apply ((A.cell w).mem_finsetCells_iff _).mp
      apply (A.boundaryHost_update_mem hCoarse ambient axis reflected w w.property u).mpr
      change u ∈ (boundaryFullCap (A.cell w) axis reflected oldHeight buffer wing capHeight).finsetCells at hw
      rw [boundaryFullCap_as_slab] at hw
      exact (((A.cell w).mem_axisSlab_finsetCells axis _ _ u).mp hw).2.2
  have hNodePair : Pairwise fun v w : β => Disjoint (node v) (node w) := by
    intro v w hne
    apply Finset.disjoint_left.mpr
    intro u hv hw
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.disjoint_left.mp (hCapPair hne) hv hw
    · exact Finset.disjoint_left.mp (hCapOutside v) hv (hLateBulk w hw)
    · exact Finset.disjoint_left.mp (hCapOutside w) hw (hLateBulk v hv)
    · exact Set.disjoint_left.mp (A.disjoint (fun he => hne (Subtype.ext he)))
        (((A.cell v).mem_finsetCells_iff _).mp (hLate v hv))
        (((A.cell w).mem_finsetCells_iff _).mp (hLate w hw))
  have hNodeInside (v : β) : node v ⊆ whole \ reserved := by
    intro u hu
    rcases Finset.mem_union.mp hu with hc | hl
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hc⟩), ?_⟩
      intro hr
      exact Finset.disjoint_left.mp (hCapOutside v) hc (Finset.mem_sdiff.mp (hReserved hr)).1
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hLateBulk v hl), ?_⟩
      intro hr
      exact (Finset.mem_sdiff.mp (hReserved hr)).2 (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hl⟩)
  have hBulkEq : whole \ (reserved ∪ allNode) = (bulk \ allLate) \ reserved := by
    ext u
    constructor
    · intro hu
      obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hu
      have hBulk : u ∈ bulk := by
        rcases Finset.mem_union.mp hw with hb | hc
        · exact hb
        · obtain ⟨v, _, hc⟩ := Finset.mem_biUnion.mp hc
          exact (hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_union_left _ hc⟩))).elim
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hBulk, ?_⟩, ?_⟩
      · intro hl
        obtain ⟨v, _, hl⟩ := Finset.mem_biUnion.mp hl
        exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_union_right _ hl⟩))
      · exact fun hr => hn (Finset.mem_union_left _ hr)
    · intro hu
      obtain ⟨hb, hr⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hb, hl⟩ := Finset.mem_sdiff.mp hb
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hb, ?_⟩
      intro hn
      rcases Finset.mem_union.mp hn with hn | hn
      · exact hr hn
      · obtain ⟨v, _, hn⟩ := Finset.mem_biUnion.mp hn
        rcases Finset.mem_union.mp hn with hc | hn
        · exact Finset.disjoint_left.mp (hCapOutside v) hc hb
        · exact hl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hn⟩)
  have hResult := FiniteRegionTiling.close_nativePacketBulk (P := P) (Finset.univ : Finset β)
    whole reserved node (fun _ => ∅) output
    (fun v _ => hNodeInside v) (fun _ _ => Finset.empty_subset _)
    (fun v _ w _ hne => hNodePair hne)
    (fun v _ => by rw [hBulkEq]; exact hOutput v)
    (fun v _ w _ hne => hOutputPair hne)
    (fun v _ => by simpa only [Finset.sdiff_empty] using hPositive v)
    (by rw [hBulkEq]; exact hFill)
    (by simpa only [hEmpty, Finset.union_empty] using hWhole)
  simpa only [hEmpty, Finset.union_empty] using hResult

end ContinuousRectangleTilings
