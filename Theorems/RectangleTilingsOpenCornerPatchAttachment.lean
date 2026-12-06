import Theorems.RectangleTilingsOpenCornerExitExterior

/-! Attach reflected open-corner patches along a sufficiently wide part of the far face. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

/-- A finite family of short intervals cannot use every integer in a
longer candidate interval. This also applies to empty clipped intervals. -/
private theorem exists_outside_thin_intervals {ι : Type*} [Fintype ι]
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

/-- A local patch can attach through a rectangle that occupies only a
portion of its free face. Its tangential overlap with one local cell
has the required width once the common window is long enough in both
tangential directions. -/
theorem ExteriorFatChart.face_of_wide_partial_interface
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (enclosure neighbor : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hFat : 0 < fat) (hNested : region ⊆ enclosure.finsetCells)
    (hMeet : if reflected then enclosure.lower axis = neighbor.upper axis
      else enclosure.upper axis = neighbor.lower axis)
    (hWindow : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) <
      min (enclosure.upper j) (neighbor.upper j) - max (enclosure.lower j) (neighbor.lower j))
    (hFree : ∀ x ∈ enclosure.finsetCells, (if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis) → x ∈ region)
    (hInside : enclosure.lower axis < enclosure.upper axis) :
    ∃ v, FatRectangularFaceAdjacent fat neighbor (A.cell v) := by
  classical
  let anchor := if reflected then enclosure.lower axis else enclosure.upper axis - 1
  let l (i : Fin A.count) (j : Fin 3) := max ((A.cell i).lower j) (neighbor.lower j)
  let u (i : Fin A.count) (j : Fin 3) := min ((A.cell i).upper j) (neighbor.upper j)
  have hChoice (j : Fin 3) (hj : j ≠ axis) : ∃ x : ℤ,
      x ∈ Finset.Ico (max (enclosure.lower j) (neighbor.lower j))
        (min (enclosure.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x ∉ Finset.Ico (l i j) (u i j) := by
    exact exists_outside_thin_intervals (fun i => l i j) (fun i => u i j) fat _ _
      (by simpa using hWindow j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ axis then (hChoice j hj).choose else anchor
  have hx (j : Fin 3) (hj : j ≠ axis) :
      x j ∈ Finset.Ico (max (enclosure.lower j) (neighbor.lower j))
        (min (enclosure.upper j) (neighbor.upper j)) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x j ∉ Finset.Ico (l i j) (u i j) := by
    simpa only [x, dif_pos hj] using (hChoice j hj).choose_spec
  have hxa : x axis = anchor := dif_neg (not_not_intro rfl)
  have hEncl : x ∈ enclosure.finsetCells := by
    apply (enclosure.mem_finsetCells_iff _).mpr
    intro j
    by_cases hj : j = axis
    · subst j
      rw [hxa]
      cases reflected <;> simp [anchor] <;> omega
    · obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hx j hj).1
      exact ⟨(le_max_left _ _).trans hl, hu.trans_le (min_le_left _ _)⟩
  have hPlane : if reflected then x axis = enclosure.lower axis
      else x axis + 1 = enclosure.upper axis := by
    rw [hxa]
    cases reflected <;> simp [anchor]
  have hMem := hFree x hEncl hPlane
  rw [← A.cover] at hMem
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hMem
  have hvx := ((A.cell v).mem_finsetCells_iff _).mp hv
  have hSub : (A.cell v).finsetCells ⊆ enclosure.finsetCells :=
    (A.cell_subset v).trans hNested
  have hWide (j : Fin 3) : (A.cell v).lower j < (A.cell v).upper j := by
    have h := A.width v j
    omega
  refine ⟨v, axis, ?_, ?_⟩
  · cases reflected
    · right
      let last : Site 3 := fun j => (A.cell v).upper j - 1
      have hLast : last ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        have h := hWide j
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

/-- The literal clipped local exterior of an open-corner node attaches
to any coarse cell across a sufficiently wide rectangle on its free
vertical face. The bound is independent of the physical lengths. -/
theorem exists_attachedLocalOpenCornerExitExterior_fatChart
    (mode : OpenCornerExteriorMode) (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ)
    (T fat : ℕ) (lo hi : Site 3) (S : Finset (Fin 3)) (q : Fin 3 → Fin 3 → ℕ) (phase : Site 3)
    (hg : 0 < fat) (hFat : fat ≤ T)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hAxis : ∀ i ∈ S, mode.hasExit i)
    (hQ : ∀ i ∈ S, ∀ j ≠ i, (fat : ℤ) ≤ (q i j : ℤ) ∧
      (q i j : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ (f j : ℤ))
    (hPhase : ∀ i ∈ S, ∀ j ≠ i, (T : ℤ) ∣ (q i j : ℤ) - phase j)
    (neighbor : HalfOpenLatticeBox 3) :
    let E := openCornerBox a s lo hi
    let patch := E.finsetCells \ (mode.nativeObstacle a s f L ∪
      S.biUnion (fun i => (localExitBox a s f L hi i (q i) T 0).finsetCells))
    (if s 2 then E.lower 2 = neighbor.upper 2 else E.upper 2 = neighbor.lower 2) →
    (∀ j ≠ (2 : Fin 3), (((10 * 10) ^ 3 * fat : ℕ) : ℤ) <
      min (E.upper j) (neighbor.upper j) - max (E.lower j) (neighbor.lower j)) →
    ∃ A : ExteriorFatChart fat patch, A.count ≤ (10 * 10) ^ 3 ∧
      ∃ v, FatRectangularFaceAdjacent fat neighbor (A.cell v) := by
  intro E patch hMeet hWindow
  obtain ⟨A, hCount⟩ := exists_localOpenCornerExitExterior_fatChart mode a s f L T fat lo hi
    S q phase hg hFat hLo hf hL hHi hAxis hQ hPhase
  have he (j : Fin 3) : lo j < hi j := by
    have h₁ := hLo j
    have h₂ := hHi j
    have h₃ : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
    omega
  use A, hCount
  apply ExteriorFatChart.face_of_wide_partial_interface A E neighbor 2 (s 2) hg
    Finset.sdiff_subset hMeet
  · intro j hj
    have hm : A.count * fat ≤ (10 * 10) ^ 3 * fat := Nat.mul_le_mul_right fat hCount
    exact lt_of_le_of_lt (Int.ofNat_le.mpr hm) (hWindow j hj)
  · exact localOpenCornerExitExterior_farLayer mode a s f L T fat lo hi S q hg
      (fun j => (Nat.le_add_right _ _).trans (hL j)) hHi hAxis
      (fun i hiS => (hQ i hiS 2 (OpenCornerExteriorMode.hasExit_ne_vertical (hAxis i hiS)).symm).2)
  · rw [← sub_pos]
    simpa [E, openCornerBox_width] using sub_pos.mpr (he 2)

end ContinuousRectangleTilings
