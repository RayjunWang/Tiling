import Theorems.RectangleTilingsMovieSubchronology
import Theorems.RectangleTilingsThreeStageArrayMovie
import Mathlib.Logic.Equiv.Fin.Basic

/-! Fixed finite periodic slabs for collector phase groups. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace LiteralMovieChronology

/-- A finite list of positive periodic heights has its literal prefix
sum cuts. No stream coordinate or span enters this construction. -/
def ofHeights (start : ℤ) (M : ℕ+) (n : ℕ) (height : ℕ → ℕ)
    (hPos : ∀ k < n, 0 < height k) (hPeriod : ∀ k < n, (M : ℕ) ∣ height k) :
    LiteralMovieChronology start (start + (((Finset.range n).sum height : ℕ) : ℤ)) M where
  count := n
  cut k := start + (((Finset.range k).sum height : ℕ) : ℤ)
  origin := by simp
  final := rfl
  increasing k hk := by
    change start + (((Finset.range k).sum height : ℕ) : ℤ) <
      start + (((Finset.range (k + 1)).sum height : ℕ) : ℤ)
    have hNat : (Finset.range k).sum height < (Finset.range (k + 1)).sum height := by
      rw [Finset.sum_range_succ]
      exact lt_add_of_pos_right _ (hPos k hk)
    have hCast := Int.ofNat_lt.mpr hNat
    omega
  phase k hk := by
    have hd : (M : ℕ) ∣ (Finset.range k).sum height := Finset.dvd_sum (fun j hj => hPeriod j (by have h := Finset.mem_range.mp hj; omega))
    have hz : (((Finset.range k).sum height : ℕ) : ℤ) ≡ 0 [ZMOD (M : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hd)
    simpa only [add_zero] using (Int.ModEq.refl start).add hz

theorem ofHeights_cell_width (start : ℤ) (M : ℕ+) (n : ℕ) (height : ℕ → ℕ)
    (hPos : ∀ k < n, 0 < height k) (hPeriod : ∀ k < n, (M : ℕ) ∣ height k)
    (k : ℕ) (hk : k < n) : ((ofHeights start M n height hPos hPeriod).cell k).width = height k := by
  let C := ofHeights start M n height hPos hPeriod
  have hw := (C.cell k).width_cast
  rw [C.cell_lower hk, C.cell_upper hk] at hw
  change ((C.cell k).width : ℤ) = (start + (((Finset.range (k + 1)).sum height : ℕ) : ℤ)) -
    (start + (((Finset.range k).sum height : ℕ) : ℤ)) at hw
  rw [Finset.sum_range_succ, Nat.cast_add] at hw
  have hh : ((C.cell k).width : ℤ) = (height k : ℤ) := by
    calc
      _ = (start + ((((Finset.range k).sum height : ℕ) : ℤ) + (height k : ℤ))) -
          (start + (((Finset.range k).sum height : ℕ) : ℤ)) := hw
      _ = (height k : ℤ) := by ring
  exact_mod_cast hh

end LiteralMovieChronology

/-- Exactly `n` assigned periodic slabs, with one additional cell only
when a positive periodic remainder remains. The supplied finish is kept
exactly, including when the remainder vanishes. -/
theorem exists_periodicSlabChronology (start : ℤ) (M : ℕ+) (n total : ℕ) (length : ℕ → ℕ)
    (hPos : ∀ k < n, 0 < length k) (hPeriod : ∀ k < n, (M : ℕ) ∣ length k)
    (hTotal : (M : ℕ) ∣ total) (hFits : (Finset.range n).sum length ≤ total) :
    ∃ C : LiteralMovieChronology start (start + (total : ℤ)) M,
      n ≤ C.count ∧ C.count ≤ n + 1 ∧
      (C.count = n ↔ total = (Finset.range n).sum length) ∧
      (∀ k < n, (C.cell k).lower = start + (((Finset.range k).sum length : ℕ) : ℤ) ∧
        (C.cell k).upper = start + (((Finset.range (k + 1)).sum length : ℕ) : ℤ) ∧
        (C.cell k).width = length k) ∧
      (n < C.count → (C.cell n).lower = start + (((Finset.range n).sum length : ℕ) : ℤ) ∧
        (C.cell n).upper = start + (total : ℤ) ∧
        (C.cell n).width = total - (Finset.range n).sum length) := by
  let budget := (Finset.range n).sum length
  let remainder := total - budget
  let count := n + if remainder = 0 then 0 else 1
  let height (k : ℕ) := if k < n then length k else remainder
  have hPrefix (k : ℕ) (hk : k ≤ n) : (Finset.range k).sum height = (Finset.range k).sum length := by
    apply Finset.sum_congr rfl
    intro j hj
    exact if_pos (by have h := Finset.mem_range.mp hj; omega)
  have hBudget : (M : ℕ) ∣ budget := Finset.dvd_sum (fun k hk => hPeriod k (Finset.mem_range.mp hk))
  have hRemainder : (M : ℕ) ∣ remainder := Nat.dvd_sub hTotal hBudget
  have hCount : n ≤ count ∧ count ≤ n + 1 := by dsimp only [count]; split_ifs <;> omega
  have hCountZero : count = n ↔ total = budget := by
    dsimp only [count, remainder]
    split_ifs with he
    · have hEq : total = budget := by omega
      simp only [hEq, add_zero]
    · have hNe : total ≠ budget := by omega
      simp only [hNe, iff_false]
      omega
  have hPositive : ∀ k < count, 0 < height k := by
    intro k hk
    by_cases hkn : k < n
    · simpa only [height, if_pos hkn] using hPos k hkn
    · have hR : remainder ≠ 0 := by
        intro hz
        have hc : count = n := by simp [count, hz]
        omega
      simpa only [height, if_neg hkn] using Nat.pos_of_ne_zero hR
  have hPeriods : ∀ k < count, (M : ℕ) ∣ height k := by
    intro k _
    by_cases hk : k < n
    · simpa only [height, if_pos hk] using hPeriod k hk
    · simpa only [height, if_neg hk] using hRemainder
  have hSum : (Finset.range count).sum height = total := by
    by_cases hz : remainder = 0
    · have hc : count = n := by simp [count, hz]
      rw [hc, hPrefix n le_rfl]
      change budget = total
      dsimp only [remainder] at hz
      omega
    · have hc : count = n + 1 := by simp [count, hz]
      rw [hc, Finset.sum_range_succ, hPrefix n le_rfl]
      simp only [height, lt_self_iff_false, if_false]
      change budget + (total - budget) = total
      exact Nat.add_sub_of_le hFits
  let C₀ := LiteralMovieChronology.ofHeights start M count height hPositive hPeriods
  let C : LiteralMovieChronology start (start + (total : ℤ)) M := {
    count := count
    cut := C₀.cut
    origin := C₀.origin
    final := by change start + (((Finset.range count).sum height : ℕ) : ℤ) = _; rw [hSum]
    increasing := C₀.increasing
    phase := C₀.phase }
  have hWidth (k : ℕ) (hk : k < count) : (C.cell k).width = height k := by
    have he : C.cell k = C₀.cell k := by
      apply EventInterval.ext
      · rw [C.cell_lower hk, C₀.cell_lower hk]
      · rw [C.cell_upper hk, C₀.cell_upper hk]
    rw [he]
    exact LiteralMovieChronology.ofHeights_cell_width start M count height hPositive hPeriods k hk
  refine ⟨C, hCount.1, hCount.2, hCountZero, ?_, ?_⟩
  · intro k hk
    have hkc : k < C.count := hk.trans_le hCount.1
    rw [C.cell_lower hkc, C.cell_upper hkc, hWidth k (hk.trans_le hCount.1)]
    change start + (((Finset.range k).sum height : ℕ) : ℤ) = _ ∧
      start + (((Finset.range (k + 1)).sum height : ℕ) : ℤ) = _ ∧ height k = length k
    rw [hPrefix k (by omega), hPrefix (k + 1) (by omega)]
    exact ⟨rfl, rfl, if_pos hk⟩
  · intro hn
    have hFinalIndex : n + 1 = C.count := (Nat.le_antisymm hCount.2 (Nat.succ_le_of_lt hn)).symm
    rw [C.cell_lower hn, C.cell_upper hn, hWidth n hn]
    change start + (((Finset.range n).sum height : ℕ) : ℤ) = _ ∧ C.cut (n + 1) = _ ∧ height n = _
    rw [hPrefix n le_rfl, hFinalIndex, C.final]
    exact ⟨rfl, rfl, if_neg (lt_irrefl n)⟩

abbrev CollectorPhaseGroup (M : ℕ+) := Fin 3 × Fin (M : ℕ)

def collectorPhaseIndex (M : ℕ+) : CollectorPhaseGroup M ≃ Fin (3 * (M : ℕ)) := finProdFinEquiv

theorem collectorPhaseIndex_injective (M : ℕ+) :
    Function.Injective (fun p : CollectorPhaseGroup M => (collectorPhaseIndex M p).val) := by
  intro p q he
  exact (collectorPhaseIndex M).injective (Fin.ext he)

theorem collectorPhaseIndex_exactly_once (M : ℕ+) (k : ℕ) (hk : k < 3 * (M : ℕ)) :
    ∃! p : CollectorPhaseGroup M, (collectorPhaseIndex M p).val = k := by
  refine ⟨(collectorPhaseIndex M).symm ⟨k, hk⟩, ?_, ?_⟩
  · exact congrArg Fin.val ((collectorPhaseIndex M).apply_symm_apply ⟨k, hk⟩)
  · intro p hp
    apply (collectorPhaseIndex M).injective
    rw [(collectorPhaseIndex M).apply_symm_apply]
    exact Fin.ext hp

/-- The slab length is fixed from the compiler minimum before the free
interval's position or length is given. Each normal/phase pair receives
exactly one slab. Its length and the cell count do not use stream spans. -/
theorem exists_collectorPhaseChronology (M : ℕ+) (minimum : ℕ) :
    ∃ length : ℕ, minimum ≤ length ∧ 0 < length ∧ (M : ℕ) ∣ length ∧
      ∀ (start : ℤ) (total : ℕ), (M : ℕ) ∣ total → (3 * (M : ℕ)) * length ≤ total →
      ∃ C : LiteralMovieChronology start (start + (total : ℤ)) M,
        3 * (M : ℕ) ≤ C.count ∧ C.count ≤ 3 * (M : ℕ) + 1 ∧
        (C.count = 3 * (M : ℕ) ↔ total = (3 * (M : ℕ)) * length) ∧
        (∀ p : CollectorPhaseGroup M, let k := (collectorPhaseIndex M p).val
          k < C.count ∧
          (C.cell k).lower = start + ((k * length : ℕ) : ℤ) ∧
          (C.cell k).upper = start + (((k + 1) * length : ℕ) : ℤ) ∧
          (C.cell k).width = length) ∧
        (3 * (M : ℕ) < C.count →
          (C.cell (3 * (M : ℕ))).lower = start + (((3 * (M : ℕ)) * length : ℕ) : ℤ) ∧
          (C.cell (3 * (M : ℕ))).upper = start + (total : ℤ) ∧
          (C.cell (3 * (M : ℕ))).width = total - (3 * (M : ℕ)) * length) := by
  let length := (minimum + 1) * (M : ℕ)
  have hLower : minimum + 1 ≤ length := by simpa only [length, Nat.mul_one] using Nat.mul_le_mul_left (minimum + 1) M.pos
  have hLength : 0 < length := Nat.mul_pos (by omega) M.pos
  have hDiv : (M : ℕ) ∣ length := dvd_mul_left _ _
  refine ⟨length, by omega, hLength, hDiv, ?_⟩
  intro start total hTotal hFits
  have hSum (k : ℕ) : (Finset.range k).sum (fun _ => length) = k * length := by simp
  obtain ⟨C, hLo, hHi, hCount, hCells, hRemainder⟩ := exists_periodicSlabChronology start M (3 * (M : ℕ)) total
    (fun _ => length) (fun _ _ => hLength) (fun _ _ => hDiv) hTotal (by rw [hSum]; exact hFits)
  rw [hSum] at hCount hRemainder
  refine ⟨C, hLo, hHi, hCount, ?_, hRemainder⟩
  intro p
  let k := (collectorPhaseIndex M p).val
  have hk : k < 3 * (M : ℕ) := (collectorPhaseIndex M p).isLt
  have hCell := hCells k hk
  rw [hSum k, hSum (k + 1)] at hCell
  exact ⟨hk.trans_le hLo, hCell⟩

namespace ProjectedArray.PositiveArrayStage

theorem of_closedCell {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (reserve : Finset (Site 4)) (start : ℤ) (height : ℕ)
    (hSub : reserve ⊆ extrudedRegion movie start height base)
    (hPositive : FiniteRegionTiling P (extrudedRegion movie start height base \ reserve)) :
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      reserve start height := by
  refine ⟨by simp [ArrayBoundary.Fits, ArrayBoundary.empty], by simp [ArrayBoundary.Fits, ArrayBoundary.empty], hSub, ?_, ?_, ?_⟩
  · simp [ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail]
  · simp [ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail]
  · simpa [ArrayBoundary.below, ArrayBoundary.above, ArrayBoundary.empty, arrayInputPrefix, arrayOutputTail] using hPositive

end ProjectedArray.PositiveArrayStage

namespace LiteralMovieChronology

/-- A collector's closed processing slabs compose with no array
inventory at any internal or external cut. Every literal reserve remains. -/
theorem compose_closedCollectorCells {start finish : ℤ} {M : ℕ+}
    (C : LiteralMovieChronology start finish M) {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (reserve : ℕ → Finset (Site 4)) (hCount : 0 < C.count)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hStage : ∀ k < C.count, ProjectedArray.PositiveArrayStage base
      (ProjectedArray.ArrayBoundary.empty P movie scale) (ProjectedArray.ArrayBoundary.empty P movie scale)
      (reserve k) (C.cell k).lower (C.cell k).width) :
    ProjectedArray.PositiveArrayStage base (ProjectedArray.ArrayBoundary.empty P movie scale)
      (ProjectedArray.ArrayBoundary.empty P movie scale) ((Finset.range C.count).biUnion reserve) start C.height := by
  have h := C.composePeriodic base (fun _ => ProjectedArray.ArrayBoundary.empty P movie scale)
    (fun _ => ProjectedArray.ArrayBoundary.empty P movie scale) reserve hCount hM hStage
    (fun _ _ => ⟨rfl, by simp [ProjectedArray.ArrayBoundary.empty]⟩)
  exact h.emptyOutput_of_fullHeight (by simp [ProjectedArray.ArrayBoundary.shiftHeight, ProjectedArray.ArrayBoundary.empty])

end LiteralMovieChronology

end ContinuousRectangleTilings
