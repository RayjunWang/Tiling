import Theorems.RectangleTilingsCentralForeignChart
import Theorems.RectangleTilingsLocalCohortOutlet

/-! Construct the cap core chart around its literal regular, run, and
lookahead collars. Each cell has enough room for the later packing. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_capCoreChart_with_room {ι : Type}
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (E : ι → HalfOpenLatticeBox 3)
    (fat room : ℕ) (hFat : 0 < fat) :
    let C := 27 * max fat room + 1
    (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
    (∀ p ∈ I, (E p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (C : ℤ) ≤ (E p).upper j - (E p).lower j) →
    (∀ p ∈ I, ProjectedRodExterior.NonspanningTwo B (E p)) →
    (∀ p ∈ I, ∀ j, (E p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - B.lower j) →
    (∀ p ∈ I, ∀ j, (E p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (E p).upper j) →
    ((I : Set ι).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    ∃ A : ExteriorFatChart fat (B.finsetCells \ I.biUnion fun p => (E p).finsetCells),
      A.count ≤ ((2 * I.card + 2) * (2 * I.card + 2)) ^ 3 + 27 * I.card ∧
      ∀ v j, (room : ℤ) ≤ (A.cell v).upper j - (A.cell v).lower j := by
  classical
  intro C hB hNest hSize hNonspan hLow hHigh hSep
  let tall := max fat room
  have hTall : 0 < tall := hFat.trans_le (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; omega
  have hBound : 27 * tall < C := by dsimp [C, tall]; omega
  let W : Empty → HalfOpenLatticeBox 3 := Empty.elim
  have hW : (Finset.univ : Finset Empty).biUnion (fun v => (W v).finsetCells) = ∅ := by simp
  have hConn : RegionPathConnected LatticeUnitAdjacent
      (B.cells \ (((Finset.univ : Finset Empty).biUnion fun v => (W v).finsetCells) : Set (Site 3))) := by
    have h : RegionPathConnected LatticeUnitAdjacent B.cells := by
      intro u v hu hv
      exact B.unit_connected hu hv
    simpa [hW] using h
  have hNonempty : (B.finsetCells \ (Finset.univ : Finset Empty).biUnion (fun v => (W v).finsetCells)).Nonempty := by
    rw [hW, Finset.sdiff_empty]
    refine ⟨B.lower, (B.mem_finsetCells_iff _).mpr (fun j => ⟨le_rfl, ?_⟩)⟩
    exact sub_pos.mp ((Int.ofNat_lt.mpr hC).trans_le (hB j))
  have hChart : ∃ A : ExteriorFatChart tall (B.finsetCells \ I.biUnion fun p => (E p).finsetCells),
      A.count ≤ ((2 * I.card + 2) * (2 * I.card + 2)) ^ 3 + 27 * I.card := by
    have h := exists_centralForeignChart tall C hTall hC hBound B W I E hB
      (fun v => Empty.elim v) hConn hNonempty hNest hSize hNonspan hLow hHigh hSep
      (fun _ _ v => Empty.elim v)
    let old := B.finsetCells \
      (((Finset.univ : Finset Empty).biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun p => (E p).finsetCells)
    have hRead : old = B.finsetCells \ I.biUnion (fun p => (E p).finsetCells) := by
      dsimp only [old]
      rw [hW, Finset.empty_union]
    have hEq := congrArg (fun U : Finset (Site 3) => ∃ A : ExteriorFatChart tall U,
      A.count ≤ ((2 * I.card + 2) * (2 * I.card + 2)) ^ 3 + 27 * I.card) hRead
    apply hEq.mp
    simpa only [old, Fintype.card_empty, Nat.zero_add] using h
  obtain ⟨A, hCount⟩ := hChart
  let D := A.weakenFat (Int.ofNat_le.mpr (le_max_left fat room))
  exact ⟨D, hCount, fun v j => (Int.ofNat_le.mpr (le_max_right fat room)).trans (A.width v j)⟩

end ContinuousRectangleTilings

