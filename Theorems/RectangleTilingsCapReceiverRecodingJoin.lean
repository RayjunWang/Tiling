import Theorems.RectangleTilingsBufferedReceiverRecoding

/-! Preserve the original positive cap outlet while adjoining its positive recoder. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

theorem FiniteRegionTiling.join_receiver_recoding {d : ℕ} {P : Finset (Box d)}
    (cap body holes output : Finset (Site d)) (hHoles : holes ⊆ body)
    (hCapBody : Disjoint cap body) (hCapOutput : Disjoint cap output) (hBodyOutput : Disjoint body output)
    (hPrefix : FiniteRegionTiling P (cap ∪ holes))
    (hRecoder : FiniteRegionTiling P ((body \ holes) ∪ output)) :
    FiniteRegionTiling P ((cap ∪ body) ∪ output) := by
  classical
  have hApart : Disjoint (cap ∪ holes) ((body \ holes) ∪ output) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rcases Finset.mem_union.mp hu with hc | hh <;> rcases Finset.mem_union.mp hv with hb | ho
    · exact Finset.disjoint_left.mp hCapBody hc (Finset.mem_sdiff.mp hb).1
    · exact Finset.disjoint_left.mp hCapOutput hc ho
    · exact (Finset.mem_sdiff.mp hb).2 hh
    · exact Finset.disjoint_left.mp hBodyOutput (hHoles hh) ho
  have hExact : (cap ∪ holes) ∪ ((body \ holes) ∪ output) = (cap ∪ body) ∪ output := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hu | hu
      · rcases Finset.mem_union.mp hu with hc | hh
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hHoles hh))
      · rcases Finset.mem_union.mp hu with hb | ho
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hb).1)
        · exact Finset.mem_union_right _ ho
    · intro hu
      rcases Finset.mem_union.mp hu with hu | ho
      · rcases Finset.mem_union.mp hu with hc | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
        · by_cases hh : u ∈ holes
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hh⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ ho)
  exact hExact ▸ hPrefix.union hRecoder hApart

theorem FiniteRegionTiling.cap_outlet_prefix {d : ℕ} {P : Finset (Box d)}
    (cap receiver packet : Finset (Site d)) (hIncident : packet ⊆ cap ∪ receiver)
    (hOutside : FiniteRegionTiling P (cap \ packet)) (hPacket : FiniteRegionTiling P packet) :
    FiniteRegionTiling P (cap ∪ (receiver ∩ packet)) := by
  classical
  have hExact : (cap \ packet) ∪ packet = cap ∪ (receiver ∩ packet) := by
    ext u
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hc | hp
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hc).1
      · rcases Finset.mem_union.mp (hIncident hp) with hc | hr
        · exact Finset.mem_union_left _ hc
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hr, hp⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with hc | hp
      · by_cases h : u ∈ packet
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp hp).2
  have hApart : Disjoint (cap \ packet) packet := by
    apply Finset.disjoint_left.mpr
    intro u hu hp
    exact (Finset.mem_sdiff.mp hu).2 hp
  exact hExact ▸ hOutside.union hPacket hApart

theorem cap_receiver_recoding_disjoint
    (cap old later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hOld : ∀ j, old.lower j ≤ old.upper j) (hLater : ∀ j, later.lower j ≤ later.upper j)
    (hCapMeet : if reflected then old.upper axis = cap.lower axis else cap.upper axis = old.lower axis)
    (hLaterMeet : if reflected then later.upper axis = old.lower axis else old.upper axis = later.lower axis)
    (hTangent : ∀ j ≠ axis, later.lower j ≤ old.lower j ∧ old.upper j ≤ later.upper j)
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (X : ExteriorReceiver P M a K gap (receiverExtensionEnclosure old later axis))
    (hAxis : X.axis = axis) (hReflected : X.reflected = reflected) :
    Disjoint cap.finsetCells (old.finsetCells ∪ later.finsetCells) ∧
      Disjoint cap.finsetCells X.output ∧ Disjoint (old.finsetCells ∪ later.finsetCells) X.output := by
  have hCapOld : Disjoint cap.finsetCells old.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hc ho
    have hc := (cap.mem_finsetCells_iff u).mp hc axis
    have ho := (old.mem_finsetCells_iff u).mp ho axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hCapMeet <;> omega
  have hCapLater : Disjoint cap.finsetCells later.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro u hc hl
    have hc := (cap.mem_finsetCells_iff u).mp hc axis
    have hl := (later.mem_finsetCells_iff u).mp hl axis
    have ho := hOld axis
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hCapMeet hLaterMeet <;> omega
  have hCapOutput : Disjoint cap.finsetCells X.output := by
    apply Finset.disjoint_left.mpr
    intro u hc hx
    have hc := (cap.mem_finsetCells_iff u).mp hc axis
    have hx := (X.receivingBox.mem_finsetCells_iff u).mp (X.output_subset_receivingBox hx) axis
    have ho := hOld axis
    have hl := hLater axis
    cases reflected <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hCapMeet hLaterMeet <;>
      simp only [ExteriorReceiver.receivingBox, hAxis, hReflected, receiverExtensionEnclosure,
        HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab, Function.update_self,
        Bool.false_eq_true, if_false, if_true] at hx <;> omega
  have hInside : old.finsetCells ∪ later.finsetCells ⊆
      (receiverExtensionEnclosure old later axis).finsetCells := by
    obtain ⟨ho, hl, _⟩ := receiverExtensionEnclosure_geometry old later axis reflected hOld hLater hLaterMeet hTangent
    exact Finset.union_subset ho.finsetCells_subset hl.finsetCells_subset
  have hBodyOutput : Disjoint (old.finsetCells ∪ later.finsetCells) X.output :=
    ((receiverExtensionEnclosure old later axis).disjoint_farLayerBox X.axis X.reflected X.height).mono
      hInside X.output_subset_receivingBox
  exact ⟨Finset.disjoint_union_right.mpr ⟨hCapOld, hCapLater⟩, hCapOutput, hBodyOutput⟩

/-- The old cap packet is used unchanged. Its incoming receiver boxes
are subtracted once from the new positive two-cell recoder. -/
theorem FiniteRegionTiling.join_cap_receiver_recoding
    {P : Finset (Box 3)} {M a K gap : ℕ}
    (cap old later : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hOld : ∀ j, old.lower j ≤ old.upper j) (hLater : ∀ j, later.lower j ≤ later.upper j)
    (hCapMeet : if reflected then old.upper axis = cap.lower axis else cap.upper axis = old.lower axis)
    (hLaterMeet : if reflected then later.upper axis = old.lower axis else old.upper axis = later.lower axis)
    (hTangent : ∀ j ≠ axis, later.lower j ≤ old.lower j ∧ old.upper j ≤ later.upper j)
    (packet holes : Finset (Site 3)) (hIncident : packet ⊆ cap.finsetCells ∪ old.finsetCells)
    (hLiteral : holes = old.finsetCells ∩ packet)
    (X : ExteriorReceiver P M a K gap (receiverExtensionEnclosure old later axis))
    (hAxis : X.axis = axis) (hReflected : X.reflected = reflected)
    (hCapOutside : FiniteRegionTiling P (cap.finsetCells \ packet))
    (hCapPacket : FiniteRegionTiling P packet)
    (hRecoder : FiniteRegionTiling P (((old.finsetCells ∪ later.finsetCells) \ holes) ∪ X.output)) :
    FiniteRegionTiling P ((cap.finsetCells ∪ (old.finsetCells ∪ later.finsetCells)) ∪ X.output) := by
  obtain ⟨hCapBody, hCapOutput, hBodyOutput⟩ :=
    cap_receiver_recoding_disjoint cap old later axis reflected hOld hLater hCapMeet hLaterMeet hTangent X hAxis hReflected
  have hPrefix := FiniteRegionTiling.cap_outlet_prefix cap.finsetCells old.finsetCells packet
    hIncident hCapOutside hCapPacket
  rw [← hLiteral] at hPrefix
  apply FiniteRegionTiling.join_receiver_recoding cap.finsetCells (old.finsetCells ∪ later.finsetCells)
    holes X.output ?_ hCapBody hCapOutput hBodyOutput hPrefix hRecoder
  rw [hLiteral]
  exact Finset.inter_subset_left.trans Finset.subset_union_left

end ContinuousRectangleTilings
