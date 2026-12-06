import Theorems.RectangleTilingsNativeTrackGridChart

/-! Native levels and mesh levels remain separated inside one exceptional chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

private def nativeCuts (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3) : Finset ℤ :=
  {lo j, 0, (f j : ℤ), (L j : ℤ), hi j} ∪
    if j = 1 then {(L j : ℤ) + f j} else ∅

/-- The original F/G cuts remain available when an arm sleeve is
returned to the exterior chart. -/
def nativeRawPhysicalLevels (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (j : Fin 3) :
    Finset ℤ :=
  ({0, (f j : ℤ), (L j : ℤ), (openCornerReach f L j : ℤ)} : Finset ℤ).image (physicalChartCut a s j)

private theorem nativeCuts_gap (lo hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ) (j : Fin 3)
    (hl : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : fat ≤ f j) (hL : f j + fat ≤ L j)
    (hh : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hx : x ∈ nativeCuts lo hi f L j) (hy : y ∈ nativeCuts lo hi f L j)
    (hxy : x < y) : (fat : ℤ) ≤ y - x := by
  have reach : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  have hF : (fat : ℤ) ≤ f j := Int.ofNat_le.mpr hf
  have hL' : (f j : ℤ) + (fat : ℤ) ≤ L j := by exact_mod_cast hL
  rw [reach] at hh
  by_cases hj : j = 1
  · subst j
    simp only [nativeCuts, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [if_true] at hh
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl <;>
      rcases hy with (rfl | rfl | rfl | rfl | rfl) | rfl <;> omega
  · simp only [nativeCuts, hj, if_false, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [hj, if_false, add_zero] at hh
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem nativeCuts_order (lo hi : Site 3) (f L : Fin 3 → ℕ) (j : Fin 3)
    (hL : f j ≤ L j)
    (x : ℤ) (hx : x ∈ nativeCuts lo hi f L j) :
    x = lo j ∨ x = 0 ∨ x = hi j ∨ (f j : ℤ) ≤ x ∧ x ≤ openCornerReach f L j := by
  have hw : (f j : ℤ) ≤ L j := Int.ofNat_le.mpr hL
  have hv : (openCornerReach f L j : ℤ) = (L j : ℤ) + if j = 1 then (f j : ℤ) else 0 := by
    fin_cases j <;> simp [openCornerReach, Nat.cast_add]
  by_cases hj : j = 1
  · subst j
    simp only [nativeCuts, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [if_true] at hv
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; right
      rw [hv]
      omega
    · right; right; right
      rw [hv]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      rw [hv]
      omega
  · simp only [nativeCuts, hj, if_false, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [hj, if_false, add_zero] at hv
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; right
      rw [hv]
      omega
    · right; right; right
      rw [hv]
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))

def nativeMeshWindow (hi : Site 3) (f L : Fin 3 → ℕ) (fat : ℕ) (j : Fin 3) (x : ℤ) : Prop :=
  ((fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ f j) ∨
    ((openCornerReach f L j : ℤ) + (fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ hi j)

private def pullPlane (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (x : ℤ) : ℤ :=
  if s j then a j - x else x - a j

private theorem pullPlane_cut (a : Site 3) (s : Fin 3 → Bool) (j : Fin 3) (x : ℤ) :
    pullPlane a s j (physicalChartCut a s j x) = x := by
  cases hs : s j <;> simp [pullPlane, physicalChartCut, hs]

/-- Competing mesh cuts are separated by their common physical
divisibility. Native cuts are also separated from any mesh level
inside an aperture or beyond the native hull, with the stated buffers. -/
theorem nativeMeshCuts_gap (a : Site 3) (s : Fin 3 → Bool) (lo hi : Site 3) (f L : Fin 3 → ℕ)
    (T fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (j : Fin 3)
    (hl : lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : fat ≤ f j) (hL : f j + fat ≤ L j)
    (hh : (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (x y : ℤ) (hxy : x < y)
    (hx : pullPlane a s j x ∈ nativeCuts lo hi f L j ∨
      ((T : ℤ) ∣ x) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j x))
    (hy : pullPlane a s j y ∈ nativeCuts lo hi f L j ∨
      ((T : ℤ) ∣ y) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j y)) :
    (fat : ℤ) ≤ y - x := by
  have hR : (f j : ℤ) ≤ openCornerReach f L j := by
    have hF : f j ≤ L j := (Nat.le_add_right _ _).trans hL
    fin_cases j <;> simp [openCornerReach] at hF ⊢
    all_goals omega
  have hN : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
  have hOrd (n z : ℤ) (hn : n ∈ nativeCuts lo hi f L j) (hz : nativeMeshWindow hi f L fat j z) :
      n + (fat : ℤ) ≤ z ∨ z + (fat : ℤ) ≤ n := by
    rcases nativeCuts_order lo hi f L j ((Nat.le_add_right _ _).trans hL) n hn with rfl | rfl | rfl | h
    all_goals rcases hz with hz | hz <;> omega
  rcases hx with hx | ⟨hDx, hx⟩ <;> rcases hy with hy | ⟨hDy, hy⟩
  · have h := nativeCuts_gap lo hi f L fat j hl hf hL hh
    cases hs : s j
    · have hp := h (pullPlane a s j x) (pullPlane a s j y) hx hy
      simp only [pullPlane, hs, Bool.false_eq_true, if_false] at hp
      omega
    · have hp := h (pullPlane a s j y) (pullPlane a s j x) hy hx
      simp only [pullPlane, hs, if_true] at hp
      omega
  · have hp := hOrd _ _ hx hy
    cases hs : s j <;> simp [pullPlane, hs] at hp <;> omega
  · have hp := hOrd _ _ hy hx
    cases hs : s j <;> simp [pullPlane, hs] at hp <;> omega
  · obtain ⟨k, hk⟩ := dvd_sub hDy hDx
    have ht : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
    have hp : 0 < (T : ℤ) * k := by omega
    have hK : 1 ≤ k := by have := (mul_pos_iff_of_pos_left ht).mp hp; omega
    have hD : (T : ℤ) ≤ (T : ℤ) * k := by simpa using mul_le_mul_of_nonneg_left hK ht.le
    exact (Int.ofNat_le.mpr hg).trans (hk ▸ hD)

private theorem room_dvd_plane (T : ℕ) (p : Site 3) (k : Fin 3) :
    (T : ℤ) ∣ (placedGridRoom T p).lower k ∧ (T : ℤ) ∣ (placedGridRoom T p).upper k := by
  have h : (T : ℤ) ∣ p k * gridPitch T := by
    refine ⟨4 * p k, ?_⟩
    simp [gridPitch]
    ring
  exact ⟨h, dvd_add h (dvd_mul_left _ _)⟩

private theorem room_levels_of_near (a : Site 3) (s : Fin 3 → Bool) (T : ℕ) (p : Site 3)
    (k : Fin 3) (z : ℤ)
    (hNear : if s k then (placedGridRoom T p).upper k = a k - z
      else (placedGridRoom T p).lower k = a k + z) :
    (pullPlane a s k ((placedGridRoom T p).lower k) = z ∨
      pullPlane a s k ((placedGridRoom T p).lower k) = z + 3 * (T : ℤ)) ∧
    (pullPlane a s k ((placedGridRoom T p).upper k) = z ∨
      pullPlane a s k ((placedGridRoom T p).upper k) = z + 3 * (T : ℤ)) := by
  have hW : (placedGridRoom T p).upper k = (placedGridRoom T p).lower k + 3 * (T : ℤ) := rfl
  cases hs : s k
  · simp [pullPlane, hs] at hNear ⊢
    exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
  · simp [pullPlane, hs] at hNear ⊢
    exact ⟨Or.inr (by omega), Or.inl (by omega)⟩

namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)

/-- All physical endpoints of the four actual track bricks are either
the original entrance level or mesh levels in reserved intervals.
The bounds are on the initial span and the final turn, so the counts
and the absolute coordinates remain absent from the aperture test. -/
theorem trackPlane_classification (lo hi : Site 3) (fat : ℕ) (hg : fat ≤ pad)
    (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : let j := openCornerTurnAxis axis
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) + fat ≤ hi j) :
    (∀ (v : Fin 4) (k : Fin 3),
      let B := X.native.trackBox X.far (openCornerTurnAxis axis) v
      let a := openCornerAnchor F s
      let valid (p : ℤ) := pullPlane a s k p ∈ nativeCuts lo hi f L k ∨
        ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat k (pullPlane a s k p)
      valid (B.lower k) ∧ valid (B.upper k)) ∧
      ∀ (site : Site 3), site = X.native.site ∨ site = X.far → ∀ k,
        let a := openCornerAnchor F s
        let room := placedGridRoom T site
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.lower k)) ∧
        nativeMeshWindow hi f L fat k (pullPlane a s k (room.upper k)) := by
  let a := openCornerAnchor F s
  let j := openCornerTurnAxis axis
  let E := X.native
  let R := placedGridRoom T E.site
  let W := placedGridRoom T X.far
  let main (k : Fin 3) : ℤ :=
    if k = axis then (openCornerReach f L k : ℤ) + E.span else (E.offset k : ℤ)
  let valid (k : Fin 3) (p : ℤ) := pullPlane a s k p ∈ nativeCuts lo hi f L k ∨
    ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat k (pullPlane a s k p)
  have hNat : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hNear (k : Fin 3) : if s k then R.upper k = a k - main k else R.lower k = a k + main k := by
    by_cases hk : k = axis
    · subst k
      have hp := E.profile.end_face
      cases hs : s axis
      · simp only [hs, Bool.false_eq_true, if_false] at hp
        simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs] using hp.symm
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs] using hp
    · obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
      cases hs : s k
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs, hk] using hl
      · simpa [R, a, main, openCornerGridExitLink, openCornerBox, hs, hk] using hu
  have hWindow (k : Fin 3) (z : ℤ) (hz : z = main k ∨ z = main k + 3 * (T : ℤ)) :
      nativeMeshWindow hi f L fat k z := by
    by_cases hk : k = axis
    · subst k
      have hx : (fat : ℤ) ≤ E.span := Int.ofNat_le.mpr hSpan
      change (openCornerReach f L axis : ℤ) + (E.span : ℤ) + 3 * (T : ℤ) + (fat : ℤ) ≤ hi axis at hSpanFit
      simp only [main, if_pos rfl] at hz
      exact Or.inr (by rcases hz with rfl | rfl <;> omega)
    · obtain ⟨hmin, _, hmax⟩ := X.transverse k hk
      have ha : fat ≤ E.offset k := hg.trans ((Nat.le_add_right _ _).trans hmin)
      have hmin' : (fat : ℤ) ≤ E.offset k := Int.ofNat_le.mpr ha
      have hmax' : (E.offset k : ℤ) + 3 * (T : ℤ) + fat ≤ f k := by
        exact_mod_cast (Nat.le_trans (Nat.add_le_add_left hg (E.offset k + 3 * T)) hmax)
      simp only [main, if_neg hk] at hz
      exact Or.inl (by rcases hz with rfl | rfl <;> omega)
  have hRWindow (k : Fin 3) :
      nativeMeshWindow hi f L fat k (pullPlane a s k (R.lower k)) ∧
      nativeMeshWindow hi f L fat k (pullPlane a s k (R.upper k)) := by
    obtain ⟨hl, hu⟩ := room_levels_of_near a s T E.site k (main k) (hNear k)
    exact ⟨hWindow k _ hl, hWindow k _ hu⟩
  have hWWindow (k : Fin 3) :
      nativeMeshWindow hi f L fat k (pullPlane a s k (W.lower k)) ∧
      nativeMeshWindow hi f L fat k (pullPlane a s k (W.upper k)) := by
    by_cases hk : k = j
    · subst k
      have hl := hTurnLo
      have hu := hTurnHi
      change (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn at hl
      change cut + X.turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j at hu
      have he : if s j then W.upper j = a j - (cut + X.turn) else W.lower j = a j + (cut + X.turn) := by
        have h := X.turn_plane
        cases hs : s j <;> simp [W, a, hs, j] at h ⊢ <;> omega
      have hWindow' (z : ℤ) (hz : z = cut + X.turn ∨ z = cut + X.turn + 3 * (T : ℤ)) :
          nativeMeshWindow hi f L fat j z := Or.inr (by rcases hz with rfl | rfl <;> omega)
      obtain ⟨hl', hu'⟩ := room_levels_of_near a s T X.far j (cut + X.turn) he
      exact ⟨hWindow' _ hl', hWindow' _ hu'⟩
    · simpa [R, W, E, placedGridRoom, X.same k hk] using hRWindow k
  have hR (k : Fin 3) : valid k (R.lower k) ∧ valid k (R.upper k) :=
    ⟨Or.inr ⟨(room_dvd_plane T _ k).1, (hRWindow k).1⟩, Or.inr ⟨(room_dvd_plane T _ k).2, (hRWindow k).2⟩⟩
  have hW (k : Fin 3) : valid k (W.lower k) ∧ valid k (W.upper k) :=
    ⟨Or.inr ⟨(room_dvd_plane T _ k).1, (hWWindow k).1⟩, Or.inr ⟨(room_dvd_plane T _ k).2, (hWWindow k).2⟩⟩
  have hCut (k : Fin 3) : valid k (physicalChartCut a s k (openCornerReach f L k)) := by
    refine Or.inl ?_
    rw [pullPlane_cut]
    fin_cases k <;> simp [nativeCuts, openCornerReach, Nat.cast_add]
  refine ⟨?_, fun site h k => ?_⟩
  · intro v k
    fin_cases v
    · change valid k (E.outerLink.lower k) ∧ valid k (E.outerLink.upper k)
      by_cases hk : k = axis
      · subst k
        have hp := E.profile.end_face
        cases hs : s axis
        · have hl : E.outerLink.lower axis = physicalChartCut a s axis (openCornerReach f L axis) := by
            simp [StackedPhysicalExit.outerLink, a, physicalChartCut, openCornerGridExitLink, openCornerBox, hs]
          have hu : E.outerLink.upper axis = R.lower axis := by simpa [R, hs] using hp
          rw [hl, hu]
          exact ⟨hCut axis, (hR axis).1⟩
        · have hl : E.outerLink.lower axis = R.upper axis := by
            simp only [hs, if_true] at hp
            exact hp.symm
          have hu : E.outerLink.upper axis = physicalChartCut a s axis (openCornerReach f L axis) := by
            simp [StackedPhysicalExit.outerLink, a, physicalChartCut, openCornerGridExitLink, openCornerBox, hs]
          rw [hl, hu]
          exact ⟨(hR axis).2, hCut axis⟩
      · obtain ⟨hl, hu, _, _⟩ := E.profile.transverse k hk
        change R.lower k = E.outerLink.lower k at hl
        change R.upper k = E.outerLink.upper k at hu
        rw [← hl, ← hu]
        exact hR k
    · exact hR k
    · change valid k ((placedGridBend T E.site X.far j (s j) false).lower k) ∧
        valid k ((placedGridBend T E.site X.far j (s j) false).upper k)
      by_cases hk : k = j
      · subst k
        cases hs : s j
        · simpa [R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using And.intro (hR j).2 (hW j).1
        · simpa [R, W, placedGridBend, HalfOpenLatticeBox.axisSlab, hs] using And.intro (hW j).2 (hR j).1
      · simpa [R, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk] using hR k
    · exact hW k
  · rcases h with rfl | rfl
    · exact hRWindow k
    · exact hWWindow k

end FixedApertureBentExit

/-- The inset core's two horizontal endpoint cuts lie in the same
outward mesh intervals as the full final room. -/
private theorem FixedApertureBentExit.deliveryCorePlane_classification
    {J : Type*} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (hi : Site 3) (fat : ℕ) (hAxis : axis ≠ 2) (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : (openCornerReach f L (openCornerTurnAxis axis) : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : cut + X.turn + 3 * (T : ℤ) + (fat : ℤ) ≤ hi (openCornerTurnAxis axis))
    (j : Fin 3) (hj : j ≠ 2) :
    let a := openCornerAnchor F s
    let B := placedGridCore T X.far
    ((T : ℤ) ∣ B.lower j) ∧ ((T : ℤ) ∣ B.upper j) ∧
      nativeMeshWindow hi f L fat j (pullPlane a s j (B.lower j)) ∧
      nativeMeshWindow hi f L fat j (pullPlane a s j (B.upper j)) := by
  intro a B
  let R := placedGridRoom T X.far
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  have hUpper : R.upper j = R.lower j + 3 * (T : ℤ) := rfl
  have hLow : B.lower j = R.lower j + (T : ℤ) := rfl
  have hHigh : B.upper j = R.lower j + 2 * (T : ℤ) := rfl
  have hR := (room_dvd_plane T X.far j).1
  have hD : ((T : ℤ) ∣ B.lower j) ∧ ((T : ℤ) ∣ B.upper j) := by
    rw [hLow, hHigh]
    exact ⟨dvd_add hR (dvd_refl _), dvd_add hR (dvd_mul_left _ _)⟩
  have hRanges : ∃ z : ℤ,
      ((openCornerReach f L j : ℤ) + (fat : ℤ) ≤ z ∧ z + 3 * (T : ℤ) + (fat : ℤ) ≤ hi j) ∧
      (if s j then R.upper j = a j - z else R.lower j = a j + z) := by
    rcases horizontal_eq_normal_or_turn hAxis hj with h | h
    · subst j
      refine ⟨(openCornerReach f L axis : ℤ) + X.native.span, ⟨by exact_mod_cast Nat.add_le_add_left hSpan _, hSpanFit⟩, ?_⟩
      have hSame := X.same axis (openCornerTurnAxis_ne axis).symm
      have hp := X.native.profile.end_face
      cases hs : s axis <;>
        simp [R, a, placedGridRoom, hSame, openCornerGridExitLink, openCornerBox, hs] at hp ⊢ <;> omega
    · subst j
      refine ⟨cut + X.turn, ⟨hTurnLo, hTurnHi⟩, ?_⟩
      have hp := X.turn_plane
      cases hs : s (openCornerTurnAxis axis) <;>
        simp [R, a, hs] at hp ⊢ <;> omega
  obtain ⟨z, ⟨h1, h2⟩, hPlane⟩ := hRanges
  refine ⟨hD.1, hD.2, Or.inr ?_, Or.inr ?_⟩
  all_goals cases hs : s j <;> simp [pullPlane, hs] at hPlane ⊢ <;> omega

/-- The same clearance budgets place both actual mesh rooms a unit
inside the parent chart and preserve the literal entrance plane. -/
theorem FixedApertureBentExit.detourEnvelope_budget {I : Type*} [Fintype I]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s axis cut)
    (lo hi : Site 3) (fat : ℕ) (hg : 0 < fat) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j ≤ 0) (hL : ∀ j, f j ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : fat ≤ X.native.span)
    (hSpanFit : (openCornerReach f L axis : ℤ) + X.native.span + 3 * (T : ℤ) + fat ≤ hi axis)
    (hTurnLo : let j := openCornerTurnAxis axis
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut + X.turn)
    (hTurnHi : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let A := openCornerBox (openCornerAnchor F s) s lo hi
    let p := physicalChartCut (openCornerAnchor F s) s axis (openCornerReach f L axis)
    (A.lower axis ≤ p ∧ p ≤ A.upper axis) ∧
      ∀ site : Site 3, site = X.native.site ∨ site = X.far → ∀ k,
        A.lower k + 1 ≤ (placedGridRoom T site).lower k ∧
        (placedGridRoom T site).upper k + 1 ≤ A.upper k := by
  intro A p
  have hPos : (0 : ℤ) < fat := Int.ofNat_lt.mpr hg
  have hF (k : Fin 3) : (f k : ℤ) ≤ openCornerReach f L k := by
    have h := hL k
    fin_cases k <;> simp [openCornerReach] at h ⊢
    all_goals omega
  have hRange (k : Fin 3) (z : ℤ) (h : nativeMeshWindow hi f L fat k z) :
      lo k + 1 ≤ z ∧ z + 1 ≤ hi k := by
    have hl := hLo k
    have hu := hHi k
    have hf := hF k
    have hn : (0 : ℤ) ≤ openCornerReach f L k := Int.natCast_nonneg _
    rcases h with h | h <;> omega
  constructor
  · have hl := hLo axis
    have hu := hHi axis
    have hn : (0 : ℤ) ≤ openCornerReach f L axis := Int.natCast_nonneg _
    cases hs : s axis <;> simp [A, p, openCornerBox, physicalChartCut, hs] <;> omega
  · intro site hSite k
    obtain ⟨hl, hu⟩ := (X.trackPlane_classification lo hi fat hPad hSpan hSpanFit hTurnLo hTurnHi).2 site hSite k
    have hp := hRange k _ hl
    have hq := hRange k _ hu
    cases hs : s k <;> simp [A, openCornerBox, pullPlane, hs] at hp hq ⊢ <;> omega

/-- Staggered apertures give room for the unit collars in physical z. -/
theorem fixedApertureBentExit_vertical_separated {I : Type*} [Fintype I]
    {banned : Fin 3 → Finset ℤ} {T pad minSpan turnMargin extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {d₀ d₁ : Fin 3} {c₀ c₁ : ℤ}
    (X : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s d₀ c₀)
    (Y : FixedApertureBentExit I banned T pad minSpan turnMargin extra F f L s d₁ c₁)
    (h₀ : d₀ = 0) (h₁ : d₁ = 1) (hp : 2 ≤ pad) :
    (placedGridRoom T X.native.site).upper 2 + 2 ≤ (placedGridRoom T Y.native.site).lower 2 ∨
      (placedGridRoom T Y.native.site).upper 2 + 2 ≤ (placedGridRoom T X.native.site).lower 2 := by
  have hA : (2 : Fin 3) ≠ d₀ := by rw [h₀]; decide
  have hB : (2 : Fin 3) ≠ d₁ := by rw [h₁]; decide
  have hF : X.native.offset 2 < openCornerNativeOffset T pad 0 2 + 4 * T := by
    simpa only [h₀] using (X.transverse 2 hA).2.1
  have hG : openCornerNativeOffset T pad 1 2 ≤ Y.native.offset 2 := by
    simpa only [h₁] using (Y.transverse 2 hB).1
  have hSep : (X.native.offset 2 : ℤ) + 3 * (T : ℤ) + (pad : ℤ) ≤ Y.native.offset 2 := by
    exact_mod_cast fixedAperture_nativeVerticalBands_separated T pad _ _ hF hG
  have hPad : (2 : ℤ) ≤ pad := Int.ofNat_le.mpr hp
  have hW : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  obtain ⟨l₀, u₀, _, _⟩ := X.native.profile.transverse 2 hA
  obtain ⟨l₁, u₁, _, _⟩ := Y.native.profile.transverse 2 hB
  cases hs : s 2
  · left
    simp [openCornerGridExitLink, openCornerBox, hs, hA, hB, hW] at u₀ l₁
    omega
  · right
    simp [openCornerGridExitLink, openCornerBox, hs, hA, hB, hW] at l₀ u₁
    omega

/-- A fixed family of actual bent exits yields separated cut levels
from explicit inward and outward span budgets. -/
theorem bentTrackChartLevels_extended_withRaw_gap {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (extraBoxes : κ → HalfOpenLatticeBox 3)
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A (Sum.elim boxes extraBoxes)
    (∀ b j p, p = (extraBoxes b).lower j ∨ p = (extraBoxes b).upper j →
      p = A.lower j ∨ p = A.upper j ∨
        (∃ t, axis t ≠ 2 ∧ let R := if j = 2 then placedGridRoom T (X t).far else placedGridCore T (X t).far
          p = R.lower j ∨ p = R.upper j) ∨
        ((T : ℤ) ∣ p) ∧ ∃ z : ℤ, p = physicalChartCut a s j z ∧ nativeMeshWindow hi f L fat j z) →
    ∀ j x y, x ∈ levels j ∪ nativeRawPhysicalLevels a s f L j →
      y ∈ levels j ∪ nativeRawPhysicalLevels a s f L j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A boxes levels hNew
  let valid (j : Fin 3) (p : ℤ) := pullPlane a s j p ∈ nativeCuts lo hi f L j ∨
    ((T : ℤ) ∣ p) ∧ nativeMeshWindow hi f L fat j (pullPlane a s j p)
  have hEnds (j : Fin 3) (l r : Site 3) (hl : l j ∈ nativeCuts lo hi f L j)
      (hr : r j ∈ nativeCuts lo hi f L j) :
      valid j ((openCornerBox a s l r).lower j) ∧ valid j ((openCornerBox a s l r).upper j) := by
    have h (u : ℤ) (hu : u ∈ nativeCuts lo hi f L j) :
        valid j (physicalChartCut a s j u) := Or.inl (by simpa only [pullPlane_cut] using hu)
    have h₁ := h _ hl
    have h₂ := h _ hr
    cases hs : s j
    · simpa [openCornerBox, physicalChartCut, hs] using And.intro h₁ h₂
    · simpa [openCornerBox, physicalChartCut, hs] using And.intro h₂ h₁
  have hA (j : Fin 3) : valid j (A.lower j) ∧ valid j (A.upper j) := by
    apply hEnds
    · simp [nativeCuts]
    · simp [nativeCuts]
  have hBoxes (v : Fin 3 ⊕ (I × Fin 4)) (j : Fin 3) :
      valid j ((boxes v).lower j) ∧ valid j ((boxes v).upper j) := by
    cases v with
    | inl v =>
      change valid j ((mode.obstacleBoxes a s f L v).lower j) ∧
        valid j ((mode.obstacleBoxes a s f L v).upper j)
      cases mode <;> fin_cases v <;>
        simp only [OpenCornerExteriorMode.obstacleBoxes, openCornerArenas, openCornerRect, openCornerHull,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        (apply hEnds <;> fin_cases j <;> simp [nativeCuts])
    | inr v =>
      exact ((X v.1).trackPlane_classification lo hi fat hPad (hSpan v.1) (hSpanFit v.1)
        (hTurnLo v.1) (hTurnHi v.1)).1 v.2 j
  have hExtra (b : κ) (j : Fin 3) (p : ℤ)
      (hp : p = (extraBoxes b).lower j ∨ p = (extraBoxes b).upper j) : valid j p := by
    rcases hNew b j p hp with rfl | rfl | ⟨t, hAxis, hV⟩ | ⟨hDiv, z, rfl, hWindow⟩
    · exact (hA j).1
    · exact (hA j).2
    · by_cases hj : j = 2
      · simp only [if_pos hj] at hV
        have h := ((X t).trackPlane_classification lo hi fat hPad (hSpan t) (hSpanFit t)
          (hTurnLo t) (hTurnHi t)).1 (3 : Fin 4) j
        rcases hV with rfl | rfl
        · exact h.1
        · exact h.2
      · simp only [if_neg hj] at hV
        obtain ⟨hl, hu, hL, hU⟩ := (X t).deliveryCorePlane_classification hi fat hAxis
          (hSpan t) (hSpanFit t) (hTurnLo t) (hTurnHi t) j hj
        rcases hV with rfl | rfl
        · exact Or.inr ⟨hl, hL⟩
        · exact Or.inr ⟨hu, hU⟩
    · exact Or.inr ⟨hDiv, by simpa only [pullPlane_cut] using hWindow⟩
  have hLevel (j : Fin 3) (p : ℤ) (hp : p ∈ levels j) : valid j p := by
    simp only [levels, bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | ⟨v, rfl | rfl⟩
    · exact (hA j).1
    · exact (hA j).2
    · cases v with
      | inl v => exact (hBoxes v j).1
      | inr b => exact hExtra b j _ (Or.inl rfl)
    · cases v with
      | inl v => exact (hBoxes v j).2
      | inr b => exact hExtra b j _ (Or.inr rfl)
  have hRaw (j : Fin 3) (p : ℤ) (hp : p ∈ nativeRawPhysicalLevels a s f L j) :
      valid j p := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    apply Or.inl
    rw [pullPlane_cut]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · simp [nativeCuts]
    · simp [nativeCuts]
    · simp [nativeCuts]
    · fin_cases j <;> simp [nativeCuts, openCornerReach, Nat.cast_add]
  have hFull (j : Fin 3) (p : ℤ) (hp : p ∈ levels j ∪ nativeRawPhysicalLevels a s f L j) :
      valid j p := (Finset.mem_union.mp hp).elim (hLevel j p) (hRaw j p)
  intro j x y hx hy hxy
  exact nativeMeshCuts_gap a s lo hi f L T fat hT hg j (hLo j) (hf j) (hL j) (hHi j)
    x y hxy (hFull j x hx) (hFull j y hy)

theorem bentTrackChartLevels_extended_gap {I J κ : Type} [Fintype I] [Fintype J] [Fintype κ]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (extraBoxes : κ → HalfOpenLatticeBox 3)
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A (Sum.elim boxes extraBoxes)
    (∀ b j p, p = (extraBoxes b).lower j ∨ p = (extraBoxes b).upper j →
      p = A.lower j ∨ p = A.upper j ∨
        (∃ t, axis t ≠ 2 ∧ let R := if j = 2 then placedGridRoom T (X t).far else placedGridCore T (X t).far
          p = R.lower j ∨ p = R.upper j) ∨
        ((T : ℤ) ∣ p) ∧ ∃ z : ℤ, p = physicalChartCut a s j z ∧ nativeMeshWindow hi f L fat j z) →
    ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A boxes levels extraSpec j x y hx hy hxy
  exact bentTrackChartLevels_extended_withRaw_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    extraBoxes lo hi fat hT hg hPad hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    extraSpec j x y (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy

theorem bentTrackChartLevels_gap {I J : Type} [Fintype I] [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra : ℕ)
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3) (cut : I → ℤ)
    (X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s (axis t) (cut t))
    (lo hi : Site 3) (fat : ℕ) (hT : 0 < T) (hg : fat ≤ T) (hPad : fat ≤ pad)
    (hLo : ∀ j, lo j = 0 ∨ lo j + (fat : ℤ) ≤ 0)
    (hf : ∀ j, fat ≤ f j) (hL : ∀ j, f j + fat ≤ L j)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ hi j)
    (hSpan : ∀ t, fat ≤ (X t).native.span)
    (hSpanFit : ∀ t, (openCornerReach f L (axis t) : ℤ) + (X t).native.span + 3 * (T : ℤ) + fat ≤ hi (axis t))
    (hTurnLo : ∀ t, let j := openCornerTurnAxis (axis t)
      (openCornerReach f L j : ℤ) + (fat : ℤ) ≤ cut t + (X t).turn)
    (hTurnHi : ∀ t, let j := openCornerTurnAxis (axis t)
      cut t + (X t).turn + 3 * (T : ℤ) + fat ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let boxes := nativeBentChartBoxes mode F f L s axis (fun t => (X t).native) (fun t => (X t).far)
    let levels := bentTrackChartLevels A boxes
    ∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x := by
  intro a A boxes levels j x y hx hy hxy
  have hExt := bentTrackChartLevels_extended_gap banned T pad minSpan turnMargin extra mode F f L s axis cut X
    (fun e : Empty => Empty.elim e) lo hi fat hT hg hPad hLo hf hL hHi hSpan hSpanFit hTurnLo hTurnHi
    (fun e => Empty.elim e)
  have hMem (z : ℤ) (hz : z ∈ levels j) : z ∈ bentTrackChartLevels A (Sum.elim boxes (fun e : Empty => Empty.elim e)) j := by
    simp only [levels, bentTrackChartLevels, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_singleton] at hz ⊢
    rcases hz with hr | hr | ⟨b, hr⟩
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨Sum.inl b, hr⟩)
  exact hExt j x y (hMem x hx) (hMem y hy) hxy

end ContinuousRectangleTilings
