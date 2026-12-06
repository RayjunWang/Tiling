import Theorems.RectangleTilingsTwoScaleCutCompression

/-! A finite family of raw cuts splits at its marked adjacent gaps.
Every short raw interval stays within a single resulting cluster. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

theorem latticeCut_span_le_card_of_adjacent (S : Finset ℤ) (f : ℤ → ℤ) (step : ℤ) (hStep : 0 ≤ step)
    (u v : ℤ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (h : ∀ a b, AdjacentLatticeCuts S a b → u ≤ a → b ≤ v → f b - f a ≤ step) :
    f v - f u ≤ (S.card : ℤ) * step := by
  classical
  induction S using Finset.induction_on_max generalizing u v with
  | empty => exact (Finset.notMem_empty _ hu).elim
  | insert b S hlt ih =>
    have hb : b ∉ S := fun h => (lt_irrefl b) (hlt b h)
    have hCard : (↑(insert b S).card : ℤ) = (S.card : ℤ) + 1 := by
      rw [Finset.card_insert_of_notMem hb, Nat.cast_add, Nat.cast_one]
    have hOld {x y : ℤ} (hxy : AdjacentLatticeCuts S x y) : AdjacentLatticeCuts (insert b S) x y := by
      refine ⟨Finset.mem_insert_of_mem hxy.1, Finset.mem_insert_of_mem hxy.2.1, hxy.2.2.1, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr (hlt _ hxy.2.1).le
      · exact hxy.2.2.2 t ht
    rcases Finset.mem_insert.mp hu with hu | hu <;> rcases Finset.mem_insert.mp hv with hv | hv
    · rw [hu, hv, sub_self]
      exact mul_nonneg (Int.natCast_nonneg _) hStep
    · exact (not_le_of_gt (hlt v hv) (hu ▸ huv)).elim
    · subst v
      let a := S.max' ⟨u, hu⟩
      have ha : a ∈ S := Finset.max'_mem S _
      have hUa : u ≤ a := Finset.le_max' _ _ hu
      have hab : a ≤ b := (hlt _ ha).le
      have hAdj : AdjacentLatticeCuts (insert b S) a b := by
        refine ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _, hlt _ ha, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Or.inr le_rfl
        · exact Or.inl (Finset.le_max' _ _ ht)
      have hA := ih u a hu ha hUa (fun x y hxy hx hy => h x y (hOld hxy) hx (hy.trans hab))
      have hB := h a b hAdj hUa le_rfl
      rw [hCard, add_mul, one_mul]
      omega
    · have h' := ih u v hu hv huv (fun x y hxy hx hy => h x y (hOld hxy) hx hy)
      rw [hCard, add_mul, one_mul]
      omega

theorem exists_marked_latticeCut_gap (S : Finset ℤ) (threshold : ℕ) (u v : ℤ)
    (hu : u ∈ S) (hv : v ∈ S) (hWide : ((S.card * threshold : ℕ) : ℤ) < v - u) :
    ∃ a b, AdjacentLatticeCuts S a b ∧ u ≤ a ∧ b ≤ v ∧ (threshold : ℤ) < b - a := by
  by_contra h
  have hWidth : (S.card : ℤ) * threshold < v - u := by exact_mod_cast hWide
  have huv : u ≤ v := by have := Int.natCast_nonneg (S.card * threshold); omega
  have hh := latticeCut_span_le_card_of_adjacent S id threshold (Int.natCast_nonneg _) u v hu hv huv
    (fun a b hAdj ha hb => le_of_not_gt (fun ht => h ⟨a, b, hAdj, ha, hb, ht⟩))
  change v - u ≤ _ at hh
  omega

structure MarkedCutCluster (S : Finset ℤ) (threshold : ℕ) (u v : ℤ) where
  leftBefore : ℤ
  lower : ℤ
  upper : ℤ
  rightAfter : ℤ
  leftAdjacent : AdjacentLatticeCuts S leftBefore lower
  rightAdjacent : AdjacentLatticeCuts S upper rightAfter
  leftLarge : (threshold : ℤ) < lower - leftBefore
  rightLarge : (threshold : ℤ) < rightAfter - upper
  lower_le : lower ≤ u
  upper_le : v ≤ upper
  lower_nearest : ∀ a b, AdjacentLatticeCuts S a b → (threshold : ℤ) < b - a → b ≤ u → b ≤ lower
  upper_nearest : ∀ a b, AdjacentLatticeCuts S a b → (threshold : ℤ) < b - a → v ≤ a → upper ≤ a

theorem exists_markedCutCluster (S : Finset ℤ) (threshold : ℕ) (u v low high : ℤ)
    (hu : u ∈ S) (hv : v ∈ S) (hl : low ∈ S) (hh : high ∈ S)
    (hLow : ((S.card * threshold : ℕ) : ℤ) < u - low)
    (hHigh : ((S.card * threshold : ℕ) : ℤ) < high - v) :
    Nonempty (MarkedCutCluster S threshold u v) := by
  classical
  let left := S.filter fun b => b ≤ u ∧ ∃ a, AdjacentLatticeCuts S a b ∧ (threshold : ℤ) < b - a
  let right := S.filter fun a => v ≤ a ∧ ∃ b, AdjacentLatticeCuts S a b ∧ (threshold : ℤ) < b - a
  have hLeft : left.Nonempty := by
    obtain ⟨a, b, hAdj, _, hb, hmark⟩ := exists_marked_latticeCut_gap S threshold low u hl hu hLow
    exact ⟨b, Finset.mem_filter.mpr ⟨hAdj.2.1, hb, a, hAdj, hmark⟩⟩
  have hRight : right.Nonempty := by
    obtain ⟨a, b, hAdj, ha, _, hmark⟩ := exists_marked_latticeCut_gap S threshold v high hv hh hHigh
    exact ⟨a, Finset.mem_filter.mpr ⟨hAdj.1, ha, b, hAdj, hmark⟩⟩
  let lower := left.max' hLeft
  let upper := right.min' hRight
  obtain ⟨_, hLower, a, ha, hALarge⟩ := Finset.mem_filter.mp (Finset.max'_mem left hLeft)
  obtain ⟨_, hUpper, b, hb, hBLarge⟩ := Finset.mem_filter.mp (Finset.min'_mem right hRight)
  exact ⟨⟨a, lower, upper, b, ha, hb, hALarge, hBLarge, hLower, hUpper,
    fun a b hAdj hb hu => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hAdj.2.1, hu, a, hAdj, hb⟩),
    fun a b hAdj ha hv => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hAdj.1, hv, b, hAdj, ha⟩)⟩⟩

theorem MarkedCutCluster.compressed_width {S : Finset ℤ} {M : ℕ+} {small large threshold shoulder : ℕ}
    {u v : ℤ} (C : TwoScaleCutCompression S M small large threshold shoulder)
    (E : MarkedCutCluster S threshold u v) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) (hSize : v - u ≤ threshold) :
    C.compressed E.upper - C.compressed E.lower ≤ S.card * ((small : ℤ) + M) := by
  apply latticeCut_span_le_card_of_adjacent S C.compressed ((small : ℤ) + M) (by positivity)
    E.lower E.upper E.leftAdjacent.2.1 E.rightAdjacent.1 (E.lower_le.trans (huv.trans E.upper_le))
  intro a b hAdj ha hb
  apply C.small_gap a b hAdj
  by_contra hmark
  have hmark' := lt_of_not_ge hmark
  by_cases hy : b ≤ u
  · have h := E.lower_nearest a b hAdj hmark' hy
    have hlt := hAdj.2.2.1
    omega
  · have hua : u ≤ a := (hAdj.2.2.2 u hu).resolve_right (by omega)
    by_cases hx : v ≤ a
    · have h := E.upper_nearest a b hAdj hmark' hx
      have hlt := hAdj.2.2.1
      omega
    · have hbv : b ≤ v := (hAdj.2.2.2 v hv).resolve_left hx
      omega

end ContinuousRectangleTilings
