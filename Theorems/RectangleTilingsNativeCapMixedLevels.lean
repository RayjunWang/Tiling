import Theorems.RectangleTilingsNativeCapAnnulusCorners

/-! A local native chart may have a different endpoint phase from its
late outer enclosure. Only the literal intervening gaps need be fat. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes

theorem nativeHull_regularEndpoints {B T : HalfOpenLatticeBox 2} {mesh : ℕ} {q : Site 2} {y : ℤ}
    (hT : HasRegularEndpoints B mesh T)
    (hQ : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hY : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ))) :
    HasRegularEndpoints B mesh (hull mesh T q y) := by
  have hTL (j) : RegularCutAt B mesh j (T.lower j) := by obtain ⟨l, hl, _, _, hL, _⟩ := hT j; exact ⟨l, hl, hL⟩
  have hTU (j) : RegularCutAt B mesh j (T.upper j) := by obtain ⟨_, _, r, hr, _, hU⟩ := hT j; exact ⟨r, hr, hU⟩
  apply HasRegularEndpoints.of_cutAt
  · intro j
    fin_cases j
    · exact regularCutAt_min (hTL 0) (hQ 0).1
    · exact regularCutAt_min (regularCutAt_min (hTL 1) (hQ 1).1) hY.1
  · intro j
    fin_cases j
    · exact regularCutAt_max (hTU 0) (hQ 0).2
    · exact regularCutAt_max (regularCutAt_max (hTU 1) (hQ 1).2) hY.2

theorem regularLocalCuts_outer_gap {d mesh fat : ℕ} {B : HalfOpenLatticeBox d} {j : Fin d}
    (hMesh : 0 < mesh) (hFM : fat ≤ mesh) (el eu hl hu x z : ℤ)
    (hHL : RegularCutAt B mesh j hl) (hHU : RegularCutAt B mesh j hu)
    (hNest : el ≤ hl ∧ hl ≤ hu ∧ hu ≤ eu)
    (hLower : el = hl ∨ (fat : ℤ) ≤ hl - el) (hUpper : eu = hu ∨ (fat : ℤ) ≤ eu - hu)
    (hWidth : (fat : ℤ) ≤ eu - el)
    (hx : x = el ∨ x = eu ∨ (RegularCutAt B mesh j x ∧ hl ≤ x ∧ x ≤ hu))
    (hz : z = el ∨ z = eu ∨ (RegularCutAt B mesh j z ∧ hl ≤ z ∧ z ≤ hu))
    (hxz : x < z) : (fat : ℤ) ≤ z - x := by
  have hF : (fat : ℤ) ≤ mesh := Int.ofNat_le.mpr hFM
  rcases hx with rfl | rfl | ⟨hx, hxL, hxU⟩ <;>
    rcases hz with rfl | rfl | ⟨hz, hzL, hzU⟩
  · omega
  · exact hWidth
  · rcases hLower with he | hg
    · exact hF.trans (RegularCutAt.gap hMesh (he ▸ hHL) hz hxz)
    · omega
  · omega
  · omega
  · omega
  · omega
  · rcases hUpper with he | hg
    · exact hF.trans (RegularCutAt.gap hMesh hx (he ▸ hHU) hxz)
    · omega
  · exact hF.trans (RegularCutAt.gap hMesh hx hz hxz)

theorem nativeCapLevels_lateral_gap {start : ℤ} {height mesh fat : ℕ}
    {T E B : HalfOpenLatticeBox 2} {q : Site 2} {y : ℤ}
    (hMesh : 0 < mesh) (hFM : fat ≤ mesh)
    (hT : HasRegularEndpoints B mesh T)
    (hQ : ∀ j, RegularCutAt B mesh j (q j) ∧ RegularCutAt B mesh j (q j + (mesh : ℤ)))
    (hY : RegularCutAt B mesh 1 y ∧ RegularCutAt B mesh 1 (y + (mesh : ℤ)))
    (hOrdered : ∀ j, T.lower j ≤ T.upper j)
    (hNest : (hull mesh T q y).IsNestedIn E)
    (hLower : ∀ j, E.lower j = (hull mesh T q y).lower j ∨ (fat : ℤ) ≤ (hull mesh T q y).lower j - E.lower j)
    (hUpper : ∀ j, E.upper j = (hull mesh T q y).upper j ∨ (fat : ℤ) ≤ E.upper j - (hull mesh T q y).upper j)
    (hWidth : ∀ j, (fat : ℤ) ≤ E.upper j - E.lower j)
    (j : Fin 2) (x z : ℤ)
    (hx : x ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j.succ)
    (hz : z ∈ bentTrackChartLevels (tailPrismBox start height E) (nativeCapObstacle start height mesh T q y) j.succ)
    (hxz : x < z) : (fat : ℤ) ≤ z - x := by
  classical
  obtain ⟨l, hl, r, hr, hL, hU⟩ := nativeHull_regularEndpoints hT hQ hY j
  have hTag (u : ℤ) (hu : u ∈ bentTrackChartLevels (tailPrismBox start height E)
      (nativeCapObstacle start height mesh T q y) j.succ) :
      u = E.lower j ∨ u = E.upper j ∨
        (RegularCutAt B mesh j u ∧ (hull mesh T q y).lower j ≤ u ∧ u ≤ (hull mesh T q y).upper j) := by
    simp only [bentTrackChartLevels, nativeCapObstacle, tailPrismBox, Fin.cons_succ,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | ⟨k, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · obtain ⟨lo, hlo, _, _, hLo, _⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
      exact Or.inr (Or.inr ⟨⟨lo, hlo, hLo⟩,
        (TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j).1,
        (TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j).1⟩)
    · obtain ⟨_, _, hi, hhi, _, hHi⟩ := TerminalEscapePartition.primitive_regularEndpoints hT hQ hY k j
      exact Or.inr (Or.inr ⟨⟨hi, hhi, hHi⟩,
        (TerminalEscapePartition.primitive_endpoints_above_hull mesh T q y hOrdered k j).2,
        (TerminalEscapePartition.primitive_endpoints_below_hull mesh T q y hOrdered k j).2⟩)
  exact regularLocalCuts_outer_gap hMesh hFM (E.lower j) (E.upper j)
    ((hull mesh T q y).lower j) ((hull mesh T q y).upper j) x z ⟨l, hl, hL⟩ ⟨r, hr, hU⟩
    (hNest j) (hLower j) (hUpper j) (hWidth j) (hTag x hx) (hTag z hz) hxz

end ContinuousRectangleTilings
