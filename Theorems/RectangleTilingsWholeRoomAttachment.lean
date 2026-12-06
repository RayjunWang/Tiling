import Theorems.RectangleTilingsCentralForeignChart
import Theorems.RectangleTilingsNativePhysicalHoleClearance

/-! Whole native rooms can be retained as actual cells of an exterior chart.
The attachment uses finite interval avoidance, not an assumed global cut grid. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

private theorem wholeRoom_outside_thin_intervals {ι : Type*} [Fintype ι]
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

/-- If a whole face of a disjoint room is exposed to a finite chart,
and both tangential sides dominate the number of chart cells, some
actual chart cell has a fat rectangular contact with that room. -/
theorem ExteriorFatChart.face_of_wide_disjoint_room
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (W : HalfOpenLatticeBox 3) (axis : Fin 3) (reflected : Bool)
    (hPos : ∀ j, W.lower j < W.upper j)
    (hWide : ∀ j ≠ axis, ((A.count * fat : ℕ) : ℤ) < W.upper j - W.lower j)
    (hDis : Disjoint region W.finsetCells)
    (hFree : ∀ x : Site 3, (∀ j ≠ axis, W.lower j ≤ x j ∧ x j < W.upper j) →
      x axis = (if reflected then W.lower axis - 1 else W.upper axis) → x ∈ region) :
    ∃ v, FatRectangularFaceAdjacent fat (A.cell v) W := by
  classical
  let l (i : Fin A.count) (j : Fin 3) := max ((A.cell i).lower j) (W.lower j)
  let u (i : Fin A.count) (j : Fin 3) := min ((A.cell i).upper j) (W.upper j)
  have hChoice (j : Fin 3) (hj : j ≠ axis) : ∃ x ∈ Finset.Ico (W.lower j) (W.upper j),
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x ∉ Finset.Ico (l i j) (u i j) :=
    wholeRoom_outside_thin_intervals (fun i => l i j) (fun i => u i j) fat _ _
      (by simpa using hWide j hj)
  let x (j : Fin 3) : ℤ := if hj : j ≠ axis then (hChoice j hj).choose
    else if reflected then W.lower axis - 1 else W.upper axis
  have hx (j : Fin 3) (hj : j ≠ axis) :
      x j ∈ Finset.Ico (W.lower j) (W.upper j) ∧
      ∀ i : Fin A.count, u i j - l i j < (fat : ℤ) → x j ∉ Finset.Ico (l i j) (u i j) := by
    simpa only [x, dif_pos hj] using (hChoice j hj).choose_spec
  have hxa : x axis = (if reflected then W.lower axis - 1 else W.upper axis) :=
    dif_neg (not_not_intro rfl)
  have hxW (j : Fin 3) (hj : j ≠ axis) : W.lower j ≤ x j ∧ x j < W.upper j :=
    Finset.mem_Ico.mp (hx j hj).1
  have hMem := hFree x hxW hxa
  have hCover := hMem
  rw [← A.cover] at hCover
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hCover
  have hvx := ((A.cell v).mem_finsetCells_iff _).mp hv
  refine ⟨v, axis, ?_, ?_⟩
  · cases reflected
    · right
      simp only [Bool.false_eq_true, if_false] at hxa
      have hL := (hvx axis).1
      have hU := (hvx axis).2
      by_contra he
      have hLess : (A.cell v).lower axis < W.upper axis := by omega
      let y := Function.update x axis (W.upper axis - 1)
      have hyW : y ∈ W.finsetCells := by
        apply (W.mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          have hp := hPos axis
          omega
        · simpa only [y, Function.update_of_ne hj] using hxW j hj
      have hyA : y ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          omega
        · simpa only [y, Function.update_of_ne hj] using hvx j
      exact Finset.disjoint_left.mp hDis (A.cell_subset v hyA) hyW
    · left
      simp only [if_true] at hxa
      have hL := (hvx axis).1
      have hU := (hvx axis).2
      by_contra he
      have hLess : W.lower axis < (A.cell v).upper axis := by omega
      let y := Function.update x axis (W.lower axis)
      have hyW : y ∈ W.finsetCells := by
        apply (W.mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          exact ⟨le_rfl, hPos axis⟩
        · simpa only [y, Function.update_of_ne hj] using hxW j hj
      have hyA : y ∈ (A.cell v).finsetCells := by
        apply ((A.cell v).mem_finsetCells_iff _).mpr
        intro j
        by_cases hj : j = axis
        · subst j
          simp only [y, Function.update_self]
          omega
        · simpa only [y, Function.update_of_ne hj] using hvx j
      exact Finset.disjoint_left.mp hDis (A.cell_subset v hyA) hyW
  · intro j hj
    change (fat : ℤ) ≤ u v j - l v j
    apply le_of_not_gt
    intro hf
    apply (hx j hj).2 v hf
    exact Finset.mem_Ico.mpr ⟨max_le (hvx j).1 (hxW j hj).1,
      lt_min (hvx j).2 (hxW j hj).2⟩

/-- The one-cell chart keeps the whole physical room literal. -/
def ExteriorFatChart.wholeRoom (fat : ℤ) (W : HalfOpenLatticeBox 3)
    (hWidth : ∀ j, fat ≤ W.upper j - W.lower j) : ExteriorFatChart fat W.finsetCells where
  count := 1
  cell := fun _ => W
  root := 0
  cover := by simp
  disjoint := by intro v w h; exact (h (Subsingleton.elim v w)).elim
  width := fun _ j => hWidth j
  connected := by
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    exact Relation.ReflTransGen.refl

/-- Attach whole exposed rooms simultaneously, retaining each room as
one actual cell and preserving all existing cells. -/
theorem ExteriorFatChart.attach_wholeRooms {ι : Type} [Fintype ι]
    {fat : ℕ} {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
    (W : ι → HalfOpenLatticeBox 3)
    (hWidth : ∀ i j, (fat : ℤ) ≤ (W i).upper j - (W i).lower j)
    (hPos : ∀ i j, (W i).lower j < (W i).upper j)
    (hWide : ∀ i j, ((A.count * fat : ℕ) : ℤ) < (W i).upper j - (W i).lower j)
    (hDis : ∀ i, Disjoint region (W i).finsetCells)
    (hPair : Pairwise fun i k => Disjoint (W i).finsetCells (W k).finsetCells)
    (hFree : ∀ i, ∃ axis : Fin 3, ∃ reflected : Bool,
      ∀ x : Site 3, (∀ j ≠ axis, (W i).lower j ≤ x j ∧ x j < (W i).upper j) →
        x axis = (if reflected then (W i).lower axis - 1 else (W i).upper axis) → x ∈ region) :
    ∃ B : ExteriorFatChart fat (region ∪ Finset.univ.biUnion fun i => (W i).finsetCells),
      B.count = A.count + Fintype.card ι ∧
      (∀ v : Fin A.count, ∃ w, B.cell w = A.cell v) ∧
      ∃ owner : ι → Fin B.count, ∀ i, B.cell (owner i) = W i := by
  classical
  let patch (i : ι) := ExteriorFatChart.wholeRoom fat (W i) (hWidth i)
  have hFace (i : ι) : ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch i).cell w) := by
    obtain ⟨axis, reflected, hFree⟩ := hFree i
    obtain ⟨v, hv⟩ := A.face_of_wide_disjoint_room (W i) axis reflected (hPos i)
      (fun j _ => hWide i j) (hDis i) hFree
    exact ⟨v, (patch i).root, hv⟩
  obtain ⟨B, hCount, hOld, hNew⟩ := A.attach_preserving (fun i => (W i).finsetCells)
    patch hDis hPair hFace
  have hOwner (i : ι) : ∃ w, B.cell w = W i := hNew i (patch i).root
  refine ⟨B, ?_, hOld, fun i => (hOwner i).choose, fun i => (hOwner i).choose_spec⟩
  simpa only [patch, ExteriorFatChart.wholeRoom, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] using hCount

end ContinuousRectangleTilings
