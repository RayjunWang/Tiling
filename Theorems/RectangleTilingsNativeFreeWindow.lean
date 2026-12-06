import Theorems.RectangleTilingsForeignGridAttachment

/-! Attach a native patch beside a delivery core through a literal free subwindow. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem native_window_outside_short_intervals {ι : Type*} [Fintype ι]
    (l u : ι → ℤ) (g : ℕ) (L U : ℤ) (h : ((Fintype.card ι * g : ℕ) : ℤ) < U - L) :
    ∃ x ∈ Finset.Ico L U, ∀ i, u i - l i < (g : ℤ) → x ∉ Finset.Ico (l i) (u i) := by
  classical
  let bad : ι → Finset ℤ := fun i => if u i - l i < (g : ℤ) then Finset.Ico (l i) (u i) else ∅
  have hc (i : ι) : (bad i).card ≤ g := by
    by_cases hi : u i - l i < (g : ℤ)
    · simpa [bad, hi, Int.card_Ico] using Int.toNat_le.mpr hi.le
    · simp [bad, hi]
  let B := Finset.univ.biUnion bad
  have hb : B.card ≤ Fintype.card ι * g := calc
    _ ≤ ∑ i : ι, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, g := Finset.sum_le_sum (fun i _ => hc i)
    _ = _ := by simp
  have hB : B.card < (Finset.Ico L U).card := by
    rw [Int.card_Ico]
    have hi : 0 ≤ U - L := by omega
    omega
  obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨x, hx, fun i hi hmem => hn ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [bad, hi] using hmem⟩

/-- The rest of the native face may contain delivery cores or raw
ports. Only this literal subwindow must remain available. -/
theorem ExteriorFatChart.face_of_wide_free_window {fat : ℕ} {region : Finset (Site 3)}
    (A : ExteriorFatChart fat region) (enclosure window neighbor : HalfOpenLatticeBox 3)
    (axis : Fin 3) (reflected : Bool) (hFat : 0 < fat)
    (hNested : region ⊆ enclosure.finsetCells) (hWindowNest : window.IsNestedIn enclosure)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = enclosure.lower axis
      else window.upper axis = enclosure.upper axis)
    (hMeet : if reflected then enclosure.lower axis = neighbor.upper axis
      else enclosure.upper axis = neighbor.lower axis)
    (hWindow : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) <
      min (window.upper j) (neighbor.upper j) - max (window.lower j) (neighbor.lower j))
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis) → x ∈ region) :
    ∃ v, FatRectangularFaceAdjacent fat neighbor (A.cell v) := by
  classical
  let anchor := if reflected then enclosure.lower axis else enclosure.upper axis - 1
  let l (i : Fin A.count) (j : Fin 3) := max ((A.cell i).lower j) (neighbor.lower j)
  let u (i : Fin A.count) (j : Fin 3) := min ((A.cell i).upper j) (neighbor.upper j)
  have hChoice (j : Fin 3) (hj : j ≠ axis) : ∃ x : ℤ,
      x ∈ Finset.Ico (max (window.lower j) (neighbor.lower j))
        (min (window.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x ∉ Finset.Ico (l i j) (u i j) :=
    native_window_outside_short_intervals (fun i => l i j) (fun i => u i j) fat _ _
      (by simpa using hWindow j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ axis then (hChoice j hj).choose else anchor
  have hx (j : Fin 3) (hj : j ≠ axis) :
      x j ∈ Finset.Ico (max (window.lower j) (neighbor.lower j))
        (min (window.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x j ∉ Finset.Ico (l i j) (u i j) := by
    simpa only [x, dif_pos hj] using (hChoice j hj).choose_spec
  have hxa : x axis = anchor := dif_neg (not_not_intro rfl)
  have hWin : x ∈ window.finsetCells := by
    apply (window.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      rw [hxa]
      have hp := hWindowPos axis
      cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hWindowFace ⊢
      · change window.lower axis ≤ enclosure.upper axis - 1 ∧ enclosure.upper axis - 1 < window.upper axis
        omega
      · change window.lower axis ≤ enclosure.lower axis ∧ enclosure.lower axis < window.upper axis
        omega
    · obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hx j hj).1
      exact ⟨(le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩
  have hPlane : if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis := by
    rw [hxa]
    cases reflected <;> simp [anchor]
  have hMem := hFree x hWin hPlane
  rw [← A.cover] at hMem
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hMem
  have hvx := ((A.cell v).mem_finsetCells_iff _).mp hv
  have hSub : (A.cell v).finsetCells ⊆ enclosure.finsetCells := (A.cell_subset v).trans hNested
  have hWide (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have hh := A.width v j
    omega
  refine ⟨v, axis, ?_, ?_⟩
  · cases reflected
    · right
      let last : Site 3 := fun j => (A.cell v).upper j - 1
      have hLast : last ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        have hh := hWide j
        change (A.cell v).lower j ≤ (A.cell v).upper j - 1 ∧
          (A.cell v).upper j - 1 < (A.cell v).upper j
        omega
      have hU := (enclosure.mem_finsetCells_iff _ |>.mp (hSub hLast) axis).2
      change (A.cell v).upper axis - 1 < enclosure.upper axis at hU
      have hu := (hvx axis).2
      simp only [Bool.false_eq_true, if_false] at hMeet hPlane
      omega
    · left
      have hLow : (A.cell v).lower ∈ (A.cell v).finsetCells :=
        ((A.cell v).mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, hWide j⟩)
      have hL := (enclosure.mem_finsetCells_iff _ |>.mp (hSub hLow) axis).1
      have hl := (hvx axis).1
      simp only [if_true] at hMeet hPlane
      omega
  · intro j hj
    rw [min_comm, max_comm]
    change (fat : ℤ) ≤ u v j - l v j
    apply le_of_not_gt
    intro hf
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hx j hj).1
    apply (hx j hj).2 v hf
    exact Finset.mem_Ico.mpr ⟨max_le (hvx j).1 ((le_max_right _ _).trans hl),
      lt_min (hvx j).2 (hu.trans_le (min_le_right _ _))⟩

/-- A retained endpoint-grid chart discovers the coarse neighbor of the
chosen free window. No endpoint of another native aperture is moved. -/
theorem ExteriorFatChart.attachable_native_patch_at_free_window {coarse : ℤ} {U region : Finset (Site 3)}
    (A : ExteriorFatChart coarse U) (levels : Fin 3 → Finset ℤ)
    (hGrid : ∀ v, (A.cell v).IsGridCell levels)
    (fat : ℕ) (patch : ExteriorFatChart fat region)
    (E window : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ E.finsetCells) (hWindowNest : window.IsNestedIn E)
    (hWindowPos : ∀ j, window.lower j < window.upper j)
    (hWindowFace : if reflected then window.lower axis = E.lower axis else window.upper axis = E.upper axis)
    (hEndpoints : ∀ j, window.lower j ∈ levels j ∧ window.upper j ∈ levels j)
    (hSite : enclosureFaceNeighborSite window axis reflected ∈ U)
    (hWide : ((patch.count * fat : ℕ) : ℤ) < coarse)
    (hFree : ∀ x ∈ window.finsetCells, (if reflected then x axis = E.lower axis
      else x axis + 1 = E.upper axis) → x ∈ region) :
    ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) (patch.cell w) := by
  obtain ⟨v, hMeet, hOverlap⟩ := A.enclosure_face_grid_neighbor levels hGrid window axis reflected
    hEndpoints hWindowPos hSite
  have hMeetE : if reflected then E.lower axis = (A.cell v).upper axis
      else E.upper axis = (A.cell v).lower axis := by
    cases reflected <;> simp only [Bool.false_eq_true, if_false, if_true] at hMeet hWindowFace ⊢ <;> omega
  obtain ⟨w, hw⟩ := patch.face_of_wide_free_window E window (A.cell v) axis reflected hFat hNested
    hWindowNest hWindowPos hWindowFace hMeetE (fun j hj => hWide.trans_le (hOverlap j hj)) hFree
  exact ⟨v, w, hw⟩

end ContinuousRectangleTilings
