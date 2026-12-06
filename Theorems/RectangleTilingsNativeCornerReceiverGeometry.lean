import Theorems.RectangleTilingsRegularNetworkExteriorAssembly
import Theorems.RectangleTilingsReceiverNeighborGeometry

/-! Literal free-window receivers for the exact projected exterior. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

/-- The inside neighbor used at the original lower transverse corner. -/
def enclosureExitCornerSite (R : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool) : Site 3 :=
  Function.update R.lower i (if reflected then R.lower i else R.upper i - 1)

/-- The outside corner site is available in the actual endpoint
chart once the corresponding inside corner avoids the literal ends
of the tubes. The lateral collars exclude all side approaches. -/
theorem enclosureCornerNeighbor_mem_networkBackground {ι ε : Type}
    (I : Finset ι) (T : Finset ε) (B : HalfOpenLatticeBox 3)
    (node : ι → HalfOpenLatticeBox 3) (outer core : ε → HalfOpenLatticeBox 3)
    (axis : ε → Fin 3) (g : ε → ℤ) (p : ι) (hp : p ∈ I) (i : Fin 3) (reflected : Bool)
    (hNest : (node p).IsNestedIn B) (hPos : ∀ j, (node p).lower j < (node p).upper j)
    (hFace : if reflected then B.lower i < (node p).lower i else (node p).upper i < B.upper i)
    (hPair : (I : Set ι).Pairwise fun p q => (node p).SeparatedBy (node q) 1)
    (hShell : ∀ e ∈ T, StraightCorridorShell (outer e) (core e) (axis e) (g e))
    (hg : ∀ e ∈ T, 0 < g e)
    (hOutside : ∀ e ∈ T, Disjoint (outer e).cells (node p).cells)
    (hEnds : ∀ e ∈ T,
      enclosureExitCornerSite (node p) i reflected ∉ StraightCorridorShell.endSites (outer e) (core e) (axis e)) :
    enclosureFaceNeighborSite (node p) i reflected ∈ B.finsetCells \
      (I.biUnion (fun q => (node q).finsetCells) ∪ T.biUnion fun e => (core e).finsetCells) := by
  let R := node p
  let x := enclosureExitCornerSite R i reflected
  let y := enclosureFaceNeighborSite R i reflected
  have hx : x ∈ R.cells := by
    intro j
    have h := hPos j
    by_cases hj : j = i
    · subst j
      cases reflected <;> simp [x, enclosureExitCornerSite, R] <;> omega
    · simpa [x, enclosureExitCornerSite, Function.update_of_ne hj, R] using h
  have hStep : WireGridAdjacent x y := by
    refine ⟨i, ?_, ?_⟩
    · cases reflected <;> simp [x, y, enclosureExitCornerSite, enclosureFaceNeighborSite]
    · intro j hj
      simp [x, y, enclosureExitCornerSite, enclosureFaceNeighborSite, Function.update_of_ne hj]
  have hy : y ∈ B.cells := by
    intro j
    have h := hNest j
    by_cases hj : j = i
    · subst j
      have hF := hFace
      cases reflected <;>
        simp [y, R, enclosureFaceNeighborSite] at hF ⊢ <;> omega
    · simpa [y, R, enclosureFaceNeighborSite, Function.update_of_ne hj] using
        And.intro h.1 ((hPos j).trans_le h.2.2)
  have hNone (q : ι) (hq : q ∈ I) : y ∉ (node q).cells := by
    intro h
    by_cases he : p = q
    · subst q
      have h' := h i
      cases reflected <;> simp [y, R, enclosureFaceNeighborSite] at h'
    · obtain ⟨j, hGap | hGap⟩ := hPair hp hq he
      all_goals
        have hc := hx j
        have hd := h j
        obtain ⟨k, hMove, hFixed⟩ := hStep
        have hDist : x j - 1 ≤ y j ∧ y j ≤ x j + 1 := by
          by_cases heq : j = k
          · subst j
            rcases hMove with h | h <;> omega
          · rw [hFixed j heq]
            omega
        change (node p).lower j ≤ x j ∧ x j < (node p).upper j at hc
        omega
  have hTube (e : ε) (he : e ∈ T) : y ∉ (core e).cells := by
    intro h
    have hxO : x ∉ (outer e).cells := fun hx' => Set.disjoint_left.mp (hOutside e he) hx' hx
    have hxC : x ∉ (core e).cells := by
      intro hc
      apply hxO
      intro j
      have hN := (hShell e he).nested (hg e he).le j
      exact ⟨hN.1.trans (hc j).1, (hc j).2.trans_le hN.2.2⟩
    rcases (hShell e he).neighbour_mem_collar_or_end (hg e he) hxC h hStep with h | h
    · exact hxO h.1
    · exact hEnds e he h
  refine Finset.mem_sdiff.mpr ⟨(B.mem_finsetCells_iff y).mpr hy, ?_⟩
  rintro ho
  rcases Finset.mem_union.mp ho with ho | ho
  · obtain ⟨q, hq, ho⟩ := Finset.mem_biUnion.mp ho
    exact hNone q hq (((node q).mem_finsetCells_iff y).mp ho)
  · obtain ⟨e, he, ho⟩ := Finset.mem_biUnion.mp ho
    exact hTube e he (((core e).mem_finsetCells_iff y).mp ho)

/-- The actual retained grid cell adjacent to a corner is a receiver
inside the whole transverse face. A free window starting in that same
corner has the required literal overlap once both sides are wide. -/
theorem ExteriorFatChart.exists_cornerReceiver {fat : ℤ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (R window : HalfOpenLatticeBox 3) (i : Fin 3) (side : Bool) (required : ℤ)
    (hR : ∀ j, R.lower j ∈ levels j ∧ R.upper j ∈ levels j)
    (hPos : ∀ j, R.lower j < R.upper j)
    (hSite : enclosureFaceNeighborSite R i side ∈ region) (hFat : required < fat)
    (hWindow : ∀ j ≠ i, window.lower j = R.lower j ∧ required < window.upper j - window.lower j) :
    ∃ v, (if side then (A.cell v).upper i = R.lower i else (A.cell v).lower i = R.upper i) ∧
      (∀ j ≠ i, R.lower j = (A.cell v).lower j ∧ (A.cell v).upper j ≤ R.upper j) ∧
      ∀ j ≠ i, required < min (window.upper j) ((A.cell v).upper j) -
        max (window.lower j) ((A.cell v).lower j) := by
  obtain ⟨v, hNorm, hTangent⟩ := A.enclosure_face_grid_neighbor_bounded levels hGrid R i side hR hPos hSite
  refine ⟨v, ?_, fun j hj => ⟨(hTangent j hj).1.symm, (hTangent j hj).2⟩, ?_⟩
  · cases side <;> exact hNorm.symm
  · intro j hj
    obtain ⟨hLo, hHi⟩ := hWindow j hj
    have hV := A.width v j
    have hShift := (hTangent j hj).1
    rw [hLo, hShift, max_self]
    apply lt_sub_iff_add_lt.mpr
    apply lt_min
    · omega
    · omega

/-- The lower transverse corner stays outside the actual lead's
central opening whenever the full outer lead cross section fits. -/
theorem nativeWideLead_avoids_nativeExitCorner (R : HalfOpenLatticeBox 3)
    (T : ℕ) (hT : 0 < T) (coarse : Site 3) (reflected : Bool)
    (hFit : R.lower 0 ≤ (RectilinearNetworkSkeleton.placedGridRoom T coarse).lower 0) :
    enclosureExitCornerSite R 2 reflected ∉ StraightCorridorShell.endSites
      (nativeWideLeadTube R T coarse reflected false) (nativeWideLeadTube R T coarse reflected true) 2 := by
  intro h
  have hx := h.2 (0 : Fin 3) (by decide)
  have hp := Int.natCast_pos.mpr hT
  simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, enclosureExitCornerSite,
    RectilinearNetworkSkeleton.placedGridCore] at hx
  simp [RectilinearNetworkSkeleton.placedGridRoom] at hFit
  omega

end ContinuousRectangleTilings
