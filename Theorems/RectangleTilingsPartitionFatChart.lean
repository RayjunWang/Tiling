import Theorems.RectangleTilingsNativeArmSleeveChart

/-! A literal rectangular partition with verified joint endpoint gaps
gives a fat chart while retaining every original cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_partitionFatChart {ι : Type} [Fintype ι] (root : ι)
    (fat : ℕ) (hFat : 0 < fat) (U : Finset (Site 3)) (box : ι → HalfOpenLatticeBox 3)
    (hCover : Finset.univ.biUnion (fun i => (box i).finsetCells) = U)
    (hPair : Pairwise fun i j => Disjoint (box i).finsetCells (box j).finsetCells)
    (hWidth : ∀ i j, (fat : ℤ) ≤ (box i).upper j - (box i).lower j)
    (levels : Fin 3 → Finset ℤ)
    (hCuts : ∀ i j, (box i).lower j ∈ levels j ∧ (box i).upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → (fat : ℤ) ≤ u - l)
    (hConn : RegionPathConnected WireGridAdjacent (U : Set (Site 3))) :
    ∃ A : ExteriorFatChart fat U, A.count = Fintype.card ι ∧
      ∃ e : ι ≃ Fin A.count, ∀ i, A.cell (e i) = box i := by
  classical
  have hPositive (i : ι) (j : Fin 3) : (box i).lower j < (box i).upper j := by
    have hw := hWidth i j
    have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
    omega
  have hLower (i : ι) : (box i).lower ∈ (box i).cells := fun j => ⟨le_rfl, hPositive i j⟩
  have hSub (i : ι) : (box i).finsetCells ⊆ U := by
    rw [← hCover]
    exact Finset.subset_biUnion_of_mem (fun i => (box i).finsetCells) (Finset.mem_univ i)
  have hChoice (u : Site 3) (hu : u ∈ U) : ∃ i, u ∈ (box i).cells := by
    rw [← hCover] at hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact ⟨i, ((box i).mem_finsetCells_iff _).mp hi⟩
  let owner (u : Site 3) : ι := if hu : u ∈ U then Classical.choose (hChoice u hu) else root
  have hOwn (u : Site 3) (hu : u ∈ U) : u ∈ (box (owner u)).cells := by
    simpa only [owner, dif_pos hu] using Classical.choose_spec (hChoice u hu)
  have hOwner (i : ι) : owner (box i).lower = i := by
    have hu := hOwn (box i).lower (hSub i (((box i).mem_finsetCells_iff _).mpr (hLower i)))
    by_contra hne
    exact Finset.disjoint_left.mp (hPair hne)
      (((box (owner (box i).lower)).mem_finsetCells_iff _).mpr hu)
      (((box i).mem_finsetCells_iff _).mpr (hLower i))
  let adj := fun i j => FatRectangularFaceAdjacent fat (box i) (box j)
  have lift {u v : Site 3} (path : RegionPath WireGridAdjacent (U : Set (Site 3)) u v) :
      Relation.ReflTransGen adj (owner u) (owner v) := by
    induction path with
    | refl => exact .refl
    | @tail x y _ hStep ih =>
      by_cases hSame : owner x = owner y
      · exact hSame ▸ ih
      · have hD : Disjoint (box (owner x)).cells (box (owner y)).cells := by
          apply Set.disjoint_left.mpr
          intro p hp hq
          exact Finset.disjoint_left.mp (hPair hSame)
            (((box (owner x)).mem_finsetCells_iff _).mpr hp)
            (((box (owner y)).mem_finsetCells_iff _).mpr hq)
        exact ih.tail (FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
          (hOwn x hStep.1) (hOwn y hStep.2.1) hD hStep.2.2 levels
          (hCuts (owner x)) (hCuts (owner y)) hGap)
  have hPaths (i : ι) : Relation.ReflTransGen adj root i := by
    have hp := lift (hConn
      (hSub root (((box root).mem_finsetCells_iff _).mpr (hLower root)))
      (hSub i (((box i).mem_finsetCells_iff _).mpr (hLower i))))
    simpa only [hOwner] using hp
  let e := Fintype.equivFin ι
  let cell := fun v : Fin (Fintype.card ι) => box (e.symm v)
  have hCover' : Finset.univ.biUnion (fun v => (cell v).finsetCells) = U := by
    rw [← hCover]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨e.symm v, hv⟩,
      fun ⟨i, hi⟩ => ⟨e i, by simpa only [cell, Equiv.symm_apply_apply] using hi⟩⟩
  have hPair' : Pairwise fun i j => Disjoint (cell i).cells (cell j).cells := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (hPair (fun he => hij (e.symm.injective he)))
      (((cell i).mem_finsetCells_iff _).mpr hp) (((cell j).mem_finsetCells_iff _).mpr hq)
  have hPaths' (v : Fin (Fintype.card ι)) :
      Relation.ReflTransGen (fun i j => FatRectangularFaceAdjacent fat (cell i) (cell j)) (e root) v := by
    have hp : Relation.ReflTransGen
        (fun i j => FatRectangularFaceAdjacent fat (cell i) (cell j))
        (e root) (e (e.symm v)) := Relation.ReflTransGen.lift e (fun i j hij => by
      simpa only [cell, Equiv.symm_apply_apply] using hij) (hPaths (e.symm v))
    simpa only [Equiv.apply_symm_apply] using hp
  let A : ExteriorFatChart fat U :=
    ⟨Fintype.card ι, cell, e root, hCover', hPair', fun v => hWidth (e.symm v), hPaths'⟩
  refine ⟨A, rfl, e, ?_⟩
  intro i
  exact congrArg box (e.symm_apply_apply i)

end ContinuousRectangleTilings
