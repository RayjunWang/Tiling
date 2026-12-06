import Theorems.RectangleTilingsProjectedCornerTubeClearance
import Theorems.RectangleTilingsReceiverNeighborGeometry
import Theorems.RectangleTilingsWideNativeLeadTube

/-! Discover the literal coarse receiving cell from physical corridor data. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

/-- An owned wide lead leaves the near corner unused when its actual
center core has a positive transverse margin. -/
theorem nativeWideLead_innerCorner_not_end (R : HalfOpenLatticeBox 3) (T : ℕ)
    (q : Site 3) (side : Bool) (hMargin : R.lower 0 < (RectilinearNetworkSkeleton.placedGridCore T q).lower 0) :
    enclosureFaceInnerCornerSite R 2 side ∉ StraightCorridorShell.endSites
      (nativeWideLeadTube R T q side false) (nativeWideLeadTube R T q side true) 2 := by
  intro h
  have hb := h.2 0 (by decide)
  simp only [enclosureFaceInnerCornerSite, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab,
    if_true, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] at hb
  omega

/-- A free registered corner stays available in the actual network
grid. The adjacent cell has the normal depth and actual tangent
overlap needed by the positive projected outlet. -/
theorem exists_nativeExteriorCornerReceiver {ι ε : Type}
    (I : Finset ι) (T : Finset ε) (B free : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (tubeAxis : ε → Fin 3) (tubeWidth : ε → ℤ)
    (r : ι) (hr : r ∈ I) (axis : Fin 3) (side : Bool)
    (levels : Fin 3 → Finset ℤ) (fat required : ℤ) (depth : ℕ)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hNodes : ∀ p ∈ I, ∀ j, (node p).lower j ∈ levels j ∧ (node p).upper j ∈ levels j)
    (hCores : ∀ e ∈ T, ∀ j, (core e).lower j ∈ levels j ∧ (core e).upper j ∈ levels j)
    (hGap : ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → fat ≤ y - x)
    (hNest : (node r).IsNestedIn B) (hPos : ∀ j, (node r).lower j < (node r).upper j)
    (hFace : if side then B.lower axis < (node r).lower axis else (node r).upper axis < B.upper axis)
    (hApart : ∀ p ∈ I, p ≠ r → (node r).SeparatedBy (node p) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (tubeAxis e) (tubeWidth e))
    (hWidth : ∀ e ∈ T, 0 < tubeWidth e)
    (hOuter : ∀ e ∈ T, Disjoint (outer e).cells (node r).cells)
    (hMouth : ∀ e ∈ T, enclosureFaceInnerCornerSite (node r) axis side ∉
      StraightCorridorShell.endSites (outer e) (core e) (tubeAxis e))
    (hDepth : (depth : ℤ) ≤ fat) (hRequired : required < fat)
    (hFree : ∀ j ≠ axis, free.lower j = (node r).lower j ∧ required < free.upper j - free.lower j) :
    let R := node r
    let background := B.finsetCells \ (I.biUnion (fun p => (node p).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells)
    ∃ receiver : HalfOpenLatticeBox 3, receiver.IsGridCell levels ∧ receiver.lower ∈ background ∧
      (if side then receiver.upper axis = R.lower axis else receiver.lower axis = R.upper axis) ∧
      (receiver.lower axis ≤ (R.farLayerBox axis side depth).lower axis ∧
        (R.farLayerBox axis side depth).upper axis ≤ receiver.upper axis) ∧
      (∀ j ≠ axis, R.lower j = receiver.lower j ∧ receiver.upper j ≤ R.upper j) ∧
      ∀ j ≠ axis, required < min (free.upper j) (receiver.upper j) - max (free.lower j) (receiver.lower j) := by
  intro R background
  have hRaw := enclosureFaceNeighborSite_mem_exterior B I node r hr R rfl axis side hNest hPos hFace hApart
  have hCorner : enclosureFaceNeighborSite R axis side ∈ background := by
    obtain ⟨hA, hOmit⟩ := Finset.mem_sdiff.mp hRaw
    refine Finset.mem_sdiff.mpr ⟨hA, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with ho | ht
    · exact hOmit ho
    · obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp ht
      exact (hShell e he).cornerNeighbor_avoids_core (hWidth e he) axis side hPos (hOuter e he) (hMouth e he)
        (((core e).mem_finsetCells_iff _).mp hx)
  obtain ⟨receiver, hGrid, hIn, hFace, hTang⟩ := exists_cornerReceiverGridCell I T B R node core levels axis side
    hB hNodes hCores (hNodes r hr) hPos hCorner
  have hWide (j : Fin 3) : fat ≤ receiver.upper j - receiver.lower j :=
    hGap j _ _ (hGrid j).1 (hGrid j).2.1 (hGrid j).2.2.1
  refine ⟨receiver, hGrid, hIn, hFace, ?_, hTang, ?_⟩
  · have hw := hWide axis
    cases side <;> simp [HalfOpenLatticeBox.farLayerBox, HalfOpenLatticeBox.axisSlab] at hFace ⊢ <;> omega
  · intro j hj
    obtain ⟨hl, hu⟩ := hFree j hj
    have he := (hTang j hj).1
    change (node r).lower j = receiver.lower j at he
    rw [hl, ← he, max_self]
    apply lt_sub_iff_add_lt.mpr
    apply lt_min <;> have h := hWide j <;> omega

end ContinuousRectangleTilings
