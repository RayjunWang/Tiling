import Theorems.RectangleTilingsInsetPhaseCapGrid
import Theorems.RectangleTilingsPhaseCapExactGridReserve
import Theorems.RectangleTilingsPrivateCapProducerGeometry

/-! Split one literal phase cap into positive ordinary pieces and its actual
uncovered corners. The cap may have depth zero when its phase meets the wall. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure InsetLiteralCapPartition {ι : Type} (P : Finset (Box 3))
    (A B : HalfOpenLatticeBox 2) (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (phase : Site 2) (mesh : ℕ) (cut : ℤ) (height : ℕ) (upper : Bool) where
  ordinary : Finset (Site 3)
  corners : Finset (HalfOpenLatticeBox 2)
  count_le : corners.card ≤ 4
  ordinary_positive : FiniteRegionTiling P ordinary
  corner_data : ∀ C ∈ corners, C.IsGridCell (insetPhaseCapCuts A B phase mesh) ∧
    (∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ)) ∧
    C.IsNestedIn A
  corner_pair : (corners : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint
    HalfOpenLatticeBox.finsetCells
  active_clear : ∀ C ∈ corners, ∀ i ∈ I,
    (R i).lower 0 ≤ (inwardCapPrism cut height (!upper) A).lower 0 →
    (inwardCapPrism cut height (!upper) A).upper 0 ≤ (R i).upper 0 →
    Disjoint C.finsetCells (tailLatticeBox (R i)).finsetCells
  ordinary_clear : ∀ C ∈ corners, Disjoint ordinary (inwardCapPrism cut height (!upper) C).finsetCells
  exact_cover : ordinary ∪ corners.biUnion (fun C => (inwardCapPrism cut height (!upper) C).finsetCells) =
    (inwardCapPrism cut height (!upper) A).finsetCells \ I.biUnion (fun i => (R i).finsetCells)

def InsetLiteralCapPartition.empty {ι : Type} (P : Finset (Box 3))
    (A B : HalfOpenLatticeBox 2) (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (phase : Site 2) (mesh : ℕ) (cut : ℤ) (upper : Bool) :
    InsetLiteralCapPartition P A B I R phase mesh cut 0 upper := by
  have hEmpty : (inwardCapPrism cut 0 (!upper) A).finsetCells = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := ((inwardCapPrism cut 0 (!upper) A).mem_finsetCells_iff u).mp hu 0
    simp [inwardCapPrism, tailPrismBox] at h
    exact (not_lt_of_ge h.1) h.2
  refine ⟨∅, ∅, by simp, FiniteRegionTiling.empty P, by simp, ?_, by simp, by simp, ?_⟩
  · simp
  · simp [hEmpty]

theorem TwoAxisCondition.exists_insetLiteralCapPartition_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ M) :
    ∃ minimum : ℕ, ∀ {ι : Type} (A B : HalfOpenLatticeBox 2) (I : Finset ι)
      (R : ι → HalfOpenLatticeBox 3) (phase : Site 2) (mesh : ℕ),
    0 < mesh → minimum ≤ mesh → M ∣ mesh →
    (∀ j, (mesh : ℤ) ≤ B.lower j - A.lower j ∧ (mesh : ℤ) ≤ A.upper j - B.upper j) →
    (∀ j, B.lower j - A.lower j < ((2 * mesh : ℕ) : ℤ) ∧ A.upper j - B.upper j < ((2 * mesh : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * mesh : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    ∀ (cut : ℤ) (height : ℕ) (upper : Bool), (height = 0 ∨ minimum ≤ height) →
    let cap := inwardCapPrism cut height (!upper) A
    (∀ i ∈ I, ((R i).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R i).upper 0) →
    (∀ i ∈ I, (R i).lower 0 ≤ cap.lower 0 → cap.upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts A B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts A B phase mesh j) →
    Nonempty (InsetLiteralCapPartition P A B I R phase mesh cut height upper) := by
  obtain ⟨minimum, grid⟩ := hP.exists_insetPhaseCapGridPieces_three M hM
  refine ⟨minimum, ?_⟩
  intro ι A B I R phase mesh hp hm hd hInset hNear hPhase hWidth cut height upper hh cap hShape hReserve
  by_cases hz : height = 0
  · subst height
    exact ⟨InsetLiteralCapPartition.empty P A B I R phase mesh cut upper⟩
  let start := if !upper then cut - (height : ℤ) else cut
  let prism := fun C : HalfOpenLatticeBox 2 => (tailPrismBox start height C).finsetCells
  let active := I.filter (fun i => (R i).lower 0 ≤ start ∧ start + (height : ℤ) ≤ (R i).upper 0)
  have hLevels (i : ι) (hi : i ∈ active) (j : Fin 2) := by
    obtain ⟨hI, hL, hU⟩ := Finset.mem_filter.mp hi
    exact hReserve i hI hL hU j
  obtain ⟨ordinary, corners, hCount, hCorner, hPair, hApart, hCover, hPositive⟩ :=
    grid A B active (fun i => tailLatticeBox (R i)) phase mesh hp hm hd hInset hNear hPhase hWidth
      hLevels start height (hh.resolve_left hz)
  have hExact : (ordinary ∪ corners).biUnion prism = cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells) := by
    rw [hCover]
    exact (tailPrismBox_sdiff_covering_boxes I R A start height hShape).symm
  have hBase : ∀ C ∈ corners, prism C ⊆ cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells) := by
    intro C hC u hu
    rw [← hExact]
    exact Finset.mem_biUnion.mpr ⟨C, Finset.mem_union_right _ hC, hu⟩
  have hVertical : start < start + (height : ℤ) := by
    have h : (0 : ℤ) < (height : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hz)
    omega
  have hLift (C : HalfOpenLatticeBox 2) (v : Site 2) (hv : v ∈ C.finsetCells) :
      Fin.cons (α := fun _ : Fin 3 => ℤ) start v ∈ prism C := by
    change _ ∈ (tailPrismBox start height C).finsetCells
    rw [← tailPrismCells_box, mem_tailPrismCells]
    exact ⟨le_rfl, hVertical, hv⟩
  have hLower : ∀ C ∈ corners, C.IsNestedIn A := by
    intro C hC
    apply HalfOpenLatticeBox.isNestedIn_of_nonempty_box_subset
      (fun j => sub_pos.mp ((Int.natCast_pos.mpr hp).trans_le ((hCorner C hC).2.1 j).2.1))
    intro v hv
    have hu := (Finset.mem_sdiff.mp (hBase C hC (hLift C v hv))).1
    change _ ∈ (tailPrismBox start height A).finsetCells at hu
    rw [← tailPrismCells_box, mem_tailPrismCells] at hu
    exact hu.2.2
  refine ⟨⟨ordinary.biUnion prism, corners, hCount, hPositive,
    (fun C hC => ⟨(hCorner C hC).1, (hCorner C hC).2.1, hLower C hC⟩),
    ?_, ?_, ?_, ?_⟩⟩
  · intro C hC D hD hne
    exact Finset.disjoint_left.mpr fun v hCv hDv =>
      Finset.disjoint_left.mp (hPair (Finset.mem_union_right _ hC) (Finset.mem_union_right _ hD) hne)
        (hLift C v hCv) (hLift D v hDv)
  · intro C hC i hi hL hU
    apply Finset.disjoint_left.mpr
    intro v hCv hv
    let u : Site 3 := Fin.cons (α := fun _ : Fin 3 => ℤ) start v
    have hd := (Finset.mem_sdiff.mp (hBase C hC (hLift C v hCv))).2
    apply hd
    refine Finset.mem_biUnion.mpr ⟨i, hi, ((R i).mem_finsetCells_iff u).mpr ?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨hL, hVertical.trans_le hU⟩
    · exact ((tailLatticeBox (R i)).mem_finsetCells_iff v).mp hv k
  · intro C hC
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨D, hD, hd⟩ := Finset.mem_biUnion.mp hu
    exact Finset.disjoint_left.mp (hPair (Finset.mem_union_left _ hD) (Finset.mem_union_right _ hC)
      (fun he => Finset.disjoint_left.mp hApart (he ▸ hD) hC)) hd hv
  · change ordinary.biUnion prism ∪ corners.biUnion prism =
      cap.finsetCells \ I.biUnion (fun i => (R i).finsetCells)
    rw [← Finset.union_biUnion]
    exact hExact

end ContinuousRectangleTilings

