import Theorems.RectangleTilingsCountedGuardedNeutralRowTail
import Theorems.RectangleTilingsLiteralPrescribedBirth
import Theorems.RectangleTilingsLiteralMoviePortFootprints

/-! A positive birth row whose literal outward ports clear every live track. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

theorem exists_guardedPrescribedBirthRow_countFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound : ℕ, ∃ bound : ℕ, ∀ space : ℕ, ∃ gap room : ℕ,
    ∀ {n : ℕ} (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      n ≤ countBound → (∀ j, (a j).height = k) → inventoryCharge M movie (indexedArrayInventory a) = 0 →
      pad ≤ k → k + pad ≤ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      Pairwise (fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U,
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
        (∀ p ∈ A.carriers, A.height p = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) ∧
        (∀ p, (S.footprint p).finsetCells ⊆ B.finsetCells) := by
  classical
  obtain ⟨lower, hLower, fillLower⟩ := CohortCoreCover.exists_originalPrefix_threshold hP
  obtain ⟨C, hC, hFloor, compiler⟩ := hP.exists_guardedNeutralRowTail_countFirst_four M hM floor
  refine ⟨C, hC, hFloor, ?_⟩
  intro guard hGuard
  obtain ⟨side, rear, hSide, _, compiler⟩ := compiler guard hGuard
  let pad := max lower rear
  refine ⟨pad, side, hLower.trans_le (le_max_left _ _), hSide, ?_⟩
  intro scale hScale hMod maxCount
  obtain ⟨bound, build⟩ := compiler maxCount (scale * (M : ℕ))
  refine ⟨bound, ?_⟩
  intro space
  obtain ⟨gap, room, build⟩ := build space
  refine ⟨gap, max lower room, ?_⟩
  intro n a B start k H hn hHeight hNeutral hk hH hRoom hDiv hMargin hApart
  let F (p : Fin n) := arrayFootprint movie (a p) scale
  have hFat (p : Fin n) (j : Fin 3) : (side : ℤ) ≤ (F p).upper j - (F p).lower j ∧
      (F p).upper j - (F p).lower j ≤ ((scale * (M : ℕ) : ℕ) : ℤ) := by
    change (side : ℤ) ≤ (arrayFootprint movie (a p) scale).upper j - _ ∧ _
    rw [arrayFootprint_width]
    have ht : 1 ≤ (deleteAxisBox movie (a p).tile.val j : ℕ) := (deleteAxisBox movie (a p).tile.val j).pos
    have hM' : (deleteAxisBox movie (a p).tile.val j : ℕ) ≤ (M : ℕ) :=
      Nat.le_of_dvd M.pos (hM (a p).tile.val (a p).tile.property (movie.succAbove j))
    exact ⟨Int.ofNat_le.mpr (hScale.trans (by simpa only [mul_one] using Nat.mul_le_mul_left scale ht)),
      Int.ofNat_le.mpr (Nat.mul_le_mul_left scale hM')⟩
  have hNested (p : Fin n) : (F p).IsNestedIn B := by
    intro j
    have hh := hMargin p j
    have hw := (hFat p j).1
    change B.lower j ≤ (F p).lower j ∧ (F p).lower j ≤ (F p).upper j ∧ (F p).upper j ≤ B.upper j
    have hg : (0 : ℤ) ≤ (gap : ℤ) := Int.natCast_nonneg _
    have hs : (0 : ℤ) ≤ (side : ℤ) := Int.natCast_nonneg _
    change B.lower j + (gap : ℤ) ≤ (F p).lower j ∧ (F p).upper j + (gap : ℤ) ≤ B.upper j at hh
    exact ⟨by omega, by omega, by omega⟩
  have hPair : Pairwise fun p q => Disjoint (F p).finsetCells (F q).finsetCells :=
    fun _ _ h => (hApart h).disjoint_finsetCells (Int.natCast_nonneg _)
  have hArrays : arrayRowBase movie scale a ⊆ B.finsetCells :=
    Finset.biUnion_subset.mpr fun p _ => (hNested p).finsetCells_subset
  have hPeriod := arrayRowBase_periodCharge_eq_zero M movie scale a
    (hLower.trans_le ((le_max_left lower rear).trans hk)) hMod hHeight hNeutral hPair
  have hLow (j : Fin 3) : (lower : ℤ) ≤ B.upper j - B.lower j :=
    (Int.ofNat_le.mpr (le_max_left lower room)).trans (hRoom j)
  have hOrdered (j : Fin 3) : B.lower j ≤ B.upper j := by
    have hh := hLow j
    have hp : (0 : ℤ) ≤ (lower : ℤ) := Int.natCast_nonneg _
    omega
  have hFree : finiteRegionCharge (periodPalette M) (B.finsetCells \ arrayRowBase movie scale a) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hArrays, (B.exists_periodBarTiling M 0 hOrdered (hDiv 0)).charge_eq_zero,
      hPeriod, sub_zero]
  obtain ⟨U, S, hWidth, hGuarded, hClear, hSub, hTile⟩ := build Finset.univ B F movie (start + (k : ℤ)) (H - k)
    (by simpa using hn) (by have h := (le_max_right lower rear); omega)
    (fun j => (Int.ofNat_le.mpr (le_max_right lower room)).trans (hRoom j))
    (fun p _ => hNested p) (fun p _ => hFat p) (fun p _ => hMargin p)
    (fun _ _ _ _ h => hApart h) hFree
  have hKH : k ≤ H := by omega
  let core : CohortCoreCover (M : ℕ) lower B.finsetCells :=
    CohortCoreCover.ofIndexed (fun _ : Unit => B) (fun _ => hLow)
      (fun _ => ⟨0, fun j _ => hDiv j⟩) (fun t s h => (h (Subsingleton.elim t s)).elim) (by simp)
  obtain ⟨A, hCount, hRead, hHeightA, hStage⟩ := positiveArrayBirthStage_of_extrudedTail a B start U hSub
    (hSide.trans_le hScale) hHeight hKH (fun p => (hNested p).finsetCells_subset) hPair
    (fillLower M hM B.finsetCells core movie start k ((le_max_left lower rear).trans hk)) hTile
  have hFace : start + (k : ℤ) + ((H - k : ℕ) : ℤ) = start + (H : ℤ) := by
    rw [Nat.cast_sub hKH]
    omega
  have hFoot (p : Fin S.count) : (S.footprint p).finsetCells ⊆ B.finsetCells := by
    intro u hu
    have hIn : (movie.insertNth (LiteralMoviePorts.nearMovieLevel (start + (k : ℤ) + ((H - k : ℕ) : ℤ)) true) u : Site 4) ∈ U := by
      rw [← S.cover]
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, (S.footprint_mem_iff p u).mp hu⟩
    have hp := (mem_extrudedRegion _ _ _ _ _).mp (hSub hIn)
    exact (Finset.mem_sdiff.mp (by simpa only [Fin.removeNth_insertNth] using hp.2.2)).1
  have out : ∃ T : LiteralMoviePorts M movie (start + (k : ℤ) + ((H - k : ℕ) : ℤ))
      (C + (M : ℕ)) bound true U,
      (∀ p j, j ≠ T.normal p → (C : ℤ) ≤ (T.box p).upper j - (T.box p).lower j ∧
        (T.box p).upper j - (T.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
      Pairwise (fun p q => (T.footprint p).SeparatedBy (T.footprint q) guard) ∧
      (∀ p q, (T.footprint p).SeparatedBy (F q) (space : ℤ)) ∧
      (∀ p, (T.footprint p).finsetCells ⊆ B.finsetCells) :=
    ⟨S, hWidth, hGuarded, fun p q => hClear p q (Finset.mem_univ _), hFoot⟩
  rw [hFace] at out
  obtain ⟨T, hw, hg, hc, hf⟩ := out
  exact ⟨A, U, T, hCount, hRead, hHeightA, hStage, hw, hg, hc, hf⟩

theorem exists_guardedPrescribedBirthRow_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ pad minScale : ℕ, 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound space : ℕ, ∃ gap room bound : ℕ,
    ∀ {n : ℕ} (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      n ≤ countBound → (∀ j, (a j).height = k) → inventoryCharge M movie (indexedArrayInventory a) = 0 →
      pad ≤ k → k + pad ≤ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      Pairwise (fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U,
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
        (∀ p ∈ A.carriers, A.height p = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) ∧
        (∀ p, (S.footprint p).finsetCells ⊆ B.finsetCells) := by
  obtain ⟨C, hC, hFloor, compile⟩ := exists_guardedPrescribedBirthRow_countFirst_four hP M hM movie floor
  refine ⟨C, hC, hFloor, fun guard hGuard => ?_⟩
  obtain ⟨pad, minimum, hPad, hMin, build⟩ := compile guard hGuard
  refine ⟨pad, minimum, hPad, hMin, fun scale hs ha countBound space => ?_⟩
  obtain ⟨bound, build⟩ := build scale hs ha countBound
  obtain ⟨gap, room, build⟩ := build space
  exact ⟨gap, room, bound, build⟩

theorem exists_guardedPrescribedBirthRow_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (floor : ℕ) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ C pad minScale : ℕ, 0 < C ∧ floor ≤ C ∧ 0 < pad ∧ 0 < minScale ∧
    ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
    ∀ countBound space : ℕ, ∃ gap room bound : ℕ,
    ∀ {n : ℕ} (a : Fin n → Atom P) (B : HalfOpenLatticeBox 3) (start : ℤ) (k H : ℕ),
      n ≤ countBound → (∀ j, (a j).height = k) → inventoryCharge M movie (indexedArrayInventory a) = 0 →
      pad ≤ k → k + pad ≤ H →
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
      (∀ p j, B.lower j + (gap : ℤ) ≤ (arrayFootprint movie (a p) scale).lower j ∧
        (arrayFootprint movie (a p) scale).upper j + (gap : ℤ) ≤ B.upper j) →
      Pairwise (fun p q => (arrayFootprint movie (a p) scale).SeparatedBy
        (arrayFootprint movie (a q) scale) (gap : ℤ)) →
      ∃ A : ArrayBoundary P movie scale, ∃ U : Finset (Site 4),
      ∃ S : LiteralMoviePorts M movie (start + (H : ℤ)) (C + (M : ℕ)) bound true U,
        A.carriers.card = n ∧
        (∀ j, ((a j).tile, (a j).anchor) ∈ A.carriers ∧ A.atom ((a j).tile, (a j).anchor) = a j) ∧
        (∀ p ∈ A.carriers, A.height p = k) ∧
        PositiveArrayStage B.finsetCells (ArrayBoundary.empty P movie scale) A U start H ∧
        (∀ p j, j ≠ S.normal p → (C : ℤ) ≤ (S.box p).upper j - (S.box p).lower j ∧
          (S.box p).upper j - (S.box p).lower j < (C : ℤ) + (M : ℤ)) ∧
        Pairwise (fun p q => (S.footprint p).SeparatedBy (S.footprint q) guard) ∧
        (∀ p q, (S.footprint p).SeparatedBy (arrayFootprint movie (a q) scale) (space : ℤ)) ∧
        (∀ p, (S.footprint p).finsetCells ⊆ B.finsetCells) := by
  obtain ⟨C, hC, hFloor, build⟩ := exists_guardedPrescribedBirthRow_widthFirst_four hP M hM movie floor
  obtain ⟨pad, minScale, hPad, hScale, build⟩ := build guard hGuard
  exact ⟨C, pad, minScale, hC, hFloor, hPad, hScale, build⟩

end ContinuousRectangleTilings.ProjectedArray

