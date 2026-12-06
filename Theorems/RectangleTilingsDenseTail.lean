import Theorems.RectangleTilingsPuncturedBackground
import Theorems.RectangleTilingsSparseMotionStage

/-!
# Extraction tails for dense particle grids

An extreme occupied cell can move outward through the rest of its row.
The old grid cells, the rectangular extension, and the exact swept
rectangle admit a disjoint planar accounting.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def regularRowTailEnd {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (i : Fin d) : ℕ :=
  if i = axis then regularBoxWidth B i / C else (k i).val + 1

def regularRowTail {d : ℕ} (B : HalfOpenLatticeBox d) (C : ℕ)
    (k : RegularBoxCellIndex B C) (axis : Fin d) : HalfOpenLatticeBox d :=
  regularBoxEnclosure B C (fun i => (k i).val) (regularRowTailEnd B C k axis)

theorem regularRowTail_axisSlab {d C : ℕ} (B : HalfOpenLatticeBox d)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) (axis : Fin d) :
    regularRowTail B C k axis = (regularBoxCell B C k).axisSlab axis
      ((regularBoxCell B C k).lower axis) (B.upper axis) := by
  apply HalfOpenLatticeBox.ext
  · funext i
    by_cases h : i = axis
    · subst i
      simp [regularRowTail, regularBoxCell, regularBoxEnclosure, HalfOpenLatticeBox.axisSlab]
    · simp [regularRowTail, regularBoxCell, regularBoxEnclosure, HalfOpenLatticeBox.axisSlab]
  · funext i
    by_cases h : i = axis
    · subst i
      simp [regularRowTail, regularRowTailEnd, regularBoxEnclosure, HalfOpenLatticeBox.axisSlab,
        regularIntervalCut_end, regularBoxWidth_cast B C hB]
    · simp [regularRowTail, regularRowTailEnd, regularBoxCell, regularBoxEnclosure,
        HalfOpenLatticeBox.axisSlab, h]

/-- An occupied cell distinct from the selected extreme cannot meet its row tail. -/
theorem regularRowTail_disjoint_of_extreme {d C : ℕ} (B : HalfOpenLatticeBox d)
    (hC : 0 < C) (k l : RegularBoxCellIndex B C) (axis : Fin d) (hne : l ≠ k)
    (hextreme : (∀ i ≠ axis, l i = k i) → (l axis).val ≤ (k axis).val) :
    Disjoint (regularRowTail B C k axis).finsetCells (regularBoxCell B C l).finsetCells := by
  apply Finset.disjoint_left.mpr
  intro u hut hul
  have hend (i : Fin d) : regularRowTailEnd B C k axis i ≤ regularBoxWidth B i / C := by
    unfold regularRowTailEnd
    split
    · rfl
    · exact (k i).isLt
  have hb := regularBoxCell_meets_enclosure_index_bounds B C hC (fun i => (k i).val)
    (regularRowTailEnd B C k axis) (fun i => (k i).isLt.le) hend l
    ⟨u, Finset.mem_inter.mpr ⟨hul, hut⟩⟩
  have heq (i : Fin d) (hi : i ≠ axis) : l i = k i := by
    apply Fin.ext
    have hi' := hb i
    simp only [regularRowTailEnd, if_neg hi] at hi'
    omega
  apply hne
  funext i
  by_cases hi : i = axis
  · subst i
    exact Fin.ext (le_antisymm (hextreme heq) (hb axis).1)
  · exact heq i hi

theorem regularBoxCell_boundaryGaps {d C : ℕ} (B : HalfOpenLatticeBox d)
    (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (k : RegularBoxCellIndex B C) (i : Fin d) :
    let D := regularBoxCell B C k
    (D.lower i = B.lower i ∨ (C : ℤ) ≤ D.lower i - B.lower i) ∧
      (D.upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - D.upper i) := by
  let N := regularBoxWidth B i
  let cut := regularIntervalCut (B.lower i) N C
  have hstart : cut 0 = B.lower i := regularIntervalCut_start _ _ _ hC (regularBoxWidth_ge B C hB i)
  have hend : cut (N / C) = B.upper i := by
    unfold cut
    rw [regularIntervalCut_end, show N = regularBoxWidth B i from rfl, regularBoxWidth_cast B C hB]
    omega
  have hmono := (regularIntervalCut_strictMonoOn (B.lower i) N C hC).monotoneOn
  change (cut (k i).val = B.lower i ∨ (C : ℤ) ≤ cut (k i).val - B.lower i) ∧
    (cut ((k i).val + 1) = B.upper i ∨ (C : ℤ) ≤ B.upper i - cut ((k i).val + 1))
  constructor
  · by_cases hzero : (k i).val = 0
    · exact Or.inl (hzero ▸ hstart)
    · have hk : (k i).val < N / C := (k i).isLt
      have hw : (C : ℤ) ≤ cut (0 + 1) - cut 0 :=
        (regularIntervalCut_width _ _ _ 0 hC (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)).1
      have hle : cut (0 + 1) ≤ cut (k i).val :=
        hmono (show 0 + 1 ≤ N / C from by omega) (k i).isLt.le (by omega)
      rw [hstart] at hw
      exact Or.inr (by omega)
  · by_cases hlast : (k i).val + 1 = N / C
    · exact Or.inl (by rw [hlast, hend])
    · have hk : (k i).val + 1 < N / C := by
        have hk := (k i).isLt
        change (k i).val < N / C at hk
        omega
      have hw : (C : ℤ) ≤ cut ((k i).val + 1 + 1) - cut ((k i).val + 1) :=
        (regularIntervalCut_width _ _ _ _ hC hk).1
      have hle : cut ((k i).val + 1 + 1) ≤ cut (N / C) :=
        hmono (Nat.succ_le_of_lt hk) (show N / C ≤ N / C from le_rfl) (Nat.succ_le_of_lt hk)
      rw [hend] at hle
      exact Or.inr (by omega)

private theorem regularRowTail_tags_cover {d C : ℕ} (B : HalfOpenLatticeBox d)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (occupied : Finset (RegularBoxCellIndex B C)) :
    let tags := Finset.cons none (occupied.map ⟨some, Option.some_injective _⟩) (by simp)
    let lo : Option (RegularBoxCellIndex B C) → Fin d → ℕ := fun t i =>
      ((t.elim k id) i).val
    let hi : Option (RegularBoxCellIndex B C) → Fin d → ℕ := fun t =>
      t.elim (regularRowTailEnd B C k axis) (fun l i => (l i).val + 1)
    tags.biUnion (fun t => (regularBoxEnclosure B C (lo t) (hi t)).finsetCells) =
      (regularRowTail B C k axis).finsetCells ∪
        occupied.biUnion (fun l => (regularBoxCell B C l).finsetCells) := by
  classical
  rw [show _ = insert none (occupied.map ⟨some, Option.some_injective _⟩) from
    Finset.cons_eq_insert _ _ _]
  dsimp only
  rw [Finset.biUnion_insert]
  congr 1
  ext u
  constructor
  · intro hu
    obtain ⟨o, ho, huo⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp ho
    exact Finset.mem_biUnion.mpr ⟨l, hl, huo⟩
  · intro hu
    obtain ⟨l, hl, hul⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨some l, Finset.mem_map.mpr ⟨l, hl, rfl⟩, hul⟩

/-- The portion of the old carrier outside the swept row and stationary
cells is an exact union of whole fat grid cells. -/
theorem finiteRegionTiling_regularRowTail_background {d C : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (hC : 0 < C) (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (hfill : ∀ D : HalfOpenLatticeBox d, (∀ i, (C : ℤ) ≤ D.upper i - D.lower i) →
      FiniteRegionTiling P D.finsetCells)
    (k : RegularBoxCellIndex B C) (axis : Fin d) (occupied : Finset (RegularBoxCellIndex B C)) :
    FiniteRegionTiling P (B.finsetCells \ ((regularRowTail B C k axis).finsetCells ∪
      occupied.biUnion (fun l => (regularBoxCell B C l).finsetCells))) := by
  classical
  let tags := Finset.cons none (occupied.map ⟨some, Option.some_injective _⟩) (by simp)
  let lo : Option (RegularBoxCellIndex B C) → Fin d → ℕ := fun t i =>
    ((t.elim k id) i).val
  let hi : Option (RegularBoxCellIndex B C) → Fin d → ℕ := fun t =>
    t.elim (regularRowTailEnd B C k axis) (fun l i => (l i).val + 1)
  rw [← regularRowTail_tags_cover B k axis occupied]
  apply finiteRegionTiling_regularBackground B C hC hB tags lo hi
  · exact fun t _ i => ((t.elim k id) i).isLt.le
  · intro t _ i
    cases t with
    | none =>
      change regularRowTailEnd B C k axis i ≤ _
      unfold regularRowTailEnd
      split
      · rfl
      · exact (k i).isLt
    | some l => exact (l i).isLt
  · intro l _
    exact hfill _ (fun i => (regularBoxCell_width B C hC l i).1)

end ContinuousRectangleTilings
