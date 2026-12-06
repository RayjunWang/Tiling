import Theorems.RectangleTilingsNativeArmPartition
import Theorems.RectangleTilingsForeignAnnularChart

/-! Attach the actual lateral arm sleeves without moving the marked outlet cell. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

theorem FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap
    {g : ℤ} {A B : HalfOpenLatticeBox 3} {x y : Site 3} (hx : x ∈ A.cells) (hy : y ∈ B.cells)
    (hDisjoint : Disjoint A.cells B.cells) (hStep : WireGridAdjacent x y)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ j, A.lower j ∈ levels j ∧ A.upper j ∈ levels j)
    (hB : ∀ j, B.lower j ∈ levels j ∧ B.upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → g ≤ u - l) :
    FatRectangularFaceAdjacent g A B := by
  obtain ⟨axis, hNormal, hOther⟩ := hStep
  have hxN := hx axis
  have hyN := hy axis
  have hNoY : ¬ (A.lower axis ≤ y axis ∧ y axis < A.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint _ hy
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [← hOther j hj]
      exact hx j
  have hNoX : ¬ (B.lower axis ≤ x axis ∧ x axis < B.upper axis) := by
    intro h
    apply Set.disjoint_left.mp hDisjoint hx
    intro j
    by_cases hj : j = axis
    · simpa only [hj] using h
    · rw [hOther j hj]
      exact hy j
  refine ⟨axis, ?_, ?_⟩
  · rcases hNormal with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · intro j hj
    have hl : max (A.lower j) (B.lower j) ∈ levels j := by
      rw [max_def]
      split
      · exact (hB j).1
      · exact (hA j).1
    have hu : min (A.upper j) (B.upper j) ∈ levels j := by
      rw [min_def]
      split
      · exact (hA j).2
      · exact (hB j).2
    have hxa := hx j
    have hxb := hy j
    rw [← hOther j hj] at hxb
    exact hGap j _ _ hl hu ((max_le hxa.1 hxb.1).trans_lt (lt_min hxa.2 hxb.2))

private theorem annularCell_endpoint_subset {outer inner : HalfOpenLatticeBox 3}
    (levels : Fin 3 → Finset ℤ)
    (ho : ∀ j, outer.lower j ∈ levels j ∧ outer.upper j ∈ levels j)
    (hi : ∀ j, inner.lower j ∈ levels j ∧ inner.upper j ∈ levels j)
    (c : Fin 3 → Option Bool) (j : Fin 3) :
    (annularGridCell outer inner c).lower j ∈ levels j ∧ (annularGridCell outer inner c).upper j ∈ levels j := by
  cases he : c j with
  | none => simpa only [annularGridCell, annularGridInterval, he] using hi j
  | some b =>
    cases b
    · simpa only [annularGridCell, annularGridInterval, he] using And.intro (ho j).1 (hi j).1
    · simpa only [annularGridCell, annularGridInterval, he] using And.intro (hi j).2 (ho j).2

/-- Reinsert all actual sleeves. Each uses one available lattice step
across the roof of its original arm. Later attachment preserves the
original marked far cell and consumes no new native aperture. -/
theorem ExteriorFatChart.attach_corridorSleeves {I : Type} [Fintype I] {fat : ℕ}
    {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (hFat : 0 < fat)
    (arm core : I → HalfOpenLatticeBox 3) (axis : I → Fin 3)
    (shell : ∀ t, StraightCorridorShell (arm t) (core t) (axis t) (fat : ℤ))
    (hOutside : ∀ t, Disjoint U (arm t).finsetCells)
    (hPair : Pairwise fun t u => Disjoint (arm t).finsetCells (arm u).finsetCells)
    (levels : Fin 3 → Finset ℤ)
    (hA : ∀ v j, (A.cell v).lower j ∈ levels j ∧ (A.cell v).upper j ∈ levels j)
    (hArm : ∀ t j, (arm t).lower j ∈ levels j ∧ (arm t).upper j ∈ levels j)
    (hCore : ∀ t j, (core t).lower j ∈ levels j ∧ (core t).upper j ∈ levels j)
    (hGap : ∀ j l u, l ∈ levels j → u ∈ levels j → l < u → (fat : ℤ) ≤ u - l)
    (hContact : ∀ t, ∃ x ∈ (arm t).cells \ (core t).cells, ∃ y ∈ U, WireGridAdjacent y x) :
    let sleeve (t : I) := (arm t).finsetCells \ (core t).finsetCells
    ∃ B : ExteriorFatChart fat (U ∪ Finset.univ.biUnion sleeve),
      B.count ≤ A.count + 27 * Fintype.card I ∧
      ∀ v : Fin A.count, ∃ w, B.cell w = A.cell v := by
  classical
  intro sleeve
  have hf : (0 : ℤ) < fat := Int.natCast_pos.mpr hFat
  have make (t : I) : ∃ B : ExteriorFatChart fat (sleeve t), B.count ≤ 27 ∧
      ∀ q, AnnularGridValid (arm t) (core t) q →
        ∃ v, B.cell v = annularGridCell (arm t) (core t) q := by
    have hN := (shell t).nested hf.le
    have hBox (j : Fin 3) : (fat : ℤ) ≤ (core t).upper j - (core t).lower j := by
      by_cases hj : j = axis t
      · subst j
        rw [(shell t).upper_end, (shell t).lower_end]
        exact (shell t).length
      · exact (shell t).transverse j hj none
    have low (j : Fin 3) : (core t).lower j - (arm t).lower j = 0 ∨
        (fat : ℤ) ≤ (core t).lower j - (arm t).lower j := by
      by_cases hj : j = axis t
      · subst j
        exact Or.inl (sub_eq_zero.mpr (shell t).lower_end)
      · exact Or.inr ((shell t).transverse j hj (some false))
    have upper (j : Fin 3) : (arm t).upper j - (core t).upper j = 0 ∨
        (fat : ℤ) ≤ (arm t).upper j - (core t).upper j := by
      by_cases hj : j = axis t
      · subst j
        exact Or.inl (sub_eq_zero.mpr (shell t).upper_end.symm)
      · exact Or.inr ((shell t).transverse j hj (some true))
    have hSides (a : Fin 3) : ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ j ≠ k := by
      fin_cases a
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j, k, hj, hk, hjk⟩ := hSides (axis t)
    have hA₁ : (fat : ℤ) ≤ (core t).lower j - (arm t).lower j := (shell t).transverse j hj (some false)
    have hA₂ : (fat : ℤ) ≤ (core t).lower k - (arm t).lower k := (shell t).transverse k hk (some false)
    exact exists_foreignAnnularChart_with_cells (arm t) (core t) fat hf hN hBox low upper
      ⟨j, k, hjk, Or.inl (by omega), Or.inl (by omega)⟩
  choose patch hCount hLook using make
  have hAttaches (t : I) : ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch t).cell w) := by
    obtain ⟨x, hx, y, hy, hStep⟩ := hContact t
    have hx' : x ∈ (arm t).finsetCells \ (core t).finsetCells :=
      Finset.mem_sdiff.mpr ⟨((arm t).mem_finsetCells_iff x).mpr hx.1,
        fun h => hx.2 (((core t).mem_finsetCells_iff x).mp h)⟩
    have hUnion := annularGridCells_cover ((shell t).nested hf.le)
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp (hUnion.symm ▸ hx')
    obtain ⟨w, hw⟩ := hLook t q ((mem_annularGridChoices _ _ _).mp hq)
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (A.cover.symm ▸ hy)
    have hD : Disjoint (A.cell v).cells (annularGridCell (arm t) (core t) q).cells := by
      apply Set.disjoint_left.mpr
      intro z h1 h2
      have hmem := ((annularGridCell (arm t) (core t) q).mem_finsetCells_iff z).mpr h2
      exact Finset.disjoint_left.mp (hOutside t) (A.cell_subset v (((A.cell v).mem_finsetCells_iff z).mpr h1))
        (Finset.mem_sdiff.mp (hUnion ▸ Finset.mem_biUnion.mpr ⟨q, hq, hmem⟩)).1
    refine ⟨v, w, ?_⟩
    rw [hw]
    exact FatRectangularFaceAdjacent.of_unit_contact_with_cut_gap (((A.cell v).mem_finsetCells_iff y).mp hv)
      (((annularGridCell (arm t) (core t) q).mem_finsetCells_iff x).mp hu)
      hD hStep levels (hA v) (annularCell_endpoint_subset levels (hArm t) (hCore t) q) hGap
  obtain ⟨B, hN, hCells, _⟩ := A.attach_preserving sleeve patch
    (fun t => (hOutside t).mono_right Finset.sdiff_subset)
    (fun t u h => (hPair h).mono Finset.sdiff_subset Finset.sdiff_subset) hAttaches
  refine ⟨B, ?_, hCells⟩
  rw [hN]
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (fun t (_ : t ∈ (Finset.univ : Finset I)) => hCount t)
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using h

end ContinuousRectangleTilings
