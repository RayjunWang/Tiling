import Theorems.RectangleTilingsStackedCohortPlacement

/-! Fixed transverse F/G apertures with independent longitudinal escape budgets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

def openCornerNativeOffset (T fat : ℕ) (axis j : Fin 3) : ℕ :=
  fat + if j = 2 ∧ axis = 1 then 7 * T + fat else 0

/-- Each native exit retains a fat buffer at both edges of its aperture.
Only the longitudinal span depends on the number of forbidden labels.
The two local exits of a node use distinct literal vertical bands. -/
theorem exists_fixedApertureStackedExit (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : Fin 3) (T fat minSpan extra : ℕ) (hT : 0 < T)
    (banned : Finset ℤ)
    (hBudget : minSpan + (banned.card + 1) * (4 * T) + 3 * T ≤ extra)
    (hFit : ∀ j ≠ axis, openCornerNativeOffset T fat axis j + 7 * T + fat ≤ f j) :
    ∃ E : StackedPhysicalExit T minSpan extra F f L s axis,
      E.site axis ∉ banned ∧
      E.span < minSpan + (banned.card + 1) * (4 * T) ∧
      ∀ j ≠ axis, openCornerNativeOffset T fat axis j ≤ E.offset j ∧
        E.offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ E.offset j + 3 * T + fat ≤ f j := by
  classical
  let a := openCornerAnchor F s
  let cut : ℤ := openCornerReach f L axis
  let b : Site 3 := fun j => if j = axis then (if s axis then a axis - cut else a axis + cut) else a j
  let m (j : Fin 3) := if j = axis then minSpan else openCornerNativeOffset T fat axis j
  let used (j : Fin 3) := if j = axis then banned else ∅
  choose offset site hMin hMax hSafe hLevel using
    fun j => exists_gridAlignedOrientedInterval_avoiding (b j) (s j) T (m j) hT (used j)
  have hSpanLower : minSpan ≤ offset axis := by simpa [m] using hMin axis
  have hSpanUpper : offset axis < minSpan + (banned.card + 1) * (4 * T) := by
    simpa [m, used] using hMax axis
  have hAperture (j : Fin 3) (hj : j ≠ axis) :
      openCornerNativeOffset T fat axis j ≤ offset j ∧
        offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ offset j + 3 * T + fat ≤ f j := by
    have hlo : openCornerNativeOffset T fat axis j ≤ offset j := by simpa [m, hj] using hMin j
    have hhi : offset j < openCornerNativeOffset T fat axis j + 4 * T := by simpa [m, used, hj] using hMax j
    have hBounds := hFit j hj
    exact ⟨hlo, hhi, by omega⟩
  let E : StackedPhysicalExit T minSpan extra F f L s axis :=
    ⟨offset, site, offset axis, hSpanLower, by omega, fun j hj => by have := (hAperture j hj).2.2; omega, by
      constructor
      · have hx := hLevel axis
        dsimp only [b] at hx
        cases hs : s axis <;>
          simp [a, cut, hs, openCornerGridExitLink, openCornerBox, placedGridRoom] at hx ⊢ <;> omega
      · intro j hj
        have hx := hLevel j
        dsimp only [b] at hx
        simp only [if_neg hj] at hx
        have hWidth : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
        cases hs : s j <;>
          simp [a, openCornerGridExitLink, openCornerBox, placedGridRoom, placedGridCore,
            openCornerExitOffset, hs, hj, hWidth] at hx ⊢ <;> omega⟩
  exact ⟨E, by simpa [E, used] using hSafe axis, hSpanUpper, hAperture⟩

/-- The two fixed native slots have room between their whole vertical
intervals. Extending the tracks through any number of horizontal bends
within these intervals preserves this separation. -/
theorem fixedAperture_nativeVerticalBands_separated (T fat qF qG : ℕ)
    (hF : qF < openCornerNativeOffset T fat 0 2 + 4 * T)
    (hG : openCornerNativeOffset T fat 1 2 ≤ qG) :
    qF + 3 * T + fat ≤ qG := by
  have h₁ : openCornerNativeOffset T fat 0 2 = fat := by rfl
  have h₂ : openCornerNativeOffset T fat 1 2 = fat + (7 * T + fat) := by rfl
  omega

/-- Mesh corridor between two labels that agree off the turning axis.
The same physical endpoint planes are used for its inner core. -/
def placedGridBend (T : ℕ) (p q : Site 3) (j : Fin 3) (reverse core : Bool) : HalfOpenLatticeBox 3 :=
  let B := if core then placedGridCore T p else placedGridRoom T p
  let l := if reverse then (placedGridRoom T q).upper j else (placedGridRoom T p).upper j
  let u := if reverse then (placedGridRoom T p).lower j else (placedGridRoom T q).lower j
  B.axisSlab j l u

theorem placedGridBend_roomProfiles (T : ℕ) (p q : Site 3) (j : Fin 3) (s : Bool)
    (hAligned : ∀ k ≠ j, p k = q k) :
    CorridorRoomProfile (placedGridBend T p q j s false) (placedGridBend T p q j s true)
        (placedGridRoom T p) (placedGridCore T p) j (!s) ∧
    CorridorRoomProfile (placedGridBend T p q j s false) (placedGridBend T p q j s true)
        (placedGridRoom T q) (placedGridCore T q) j s := by
  constructor <;> constructor
  · cases s <;> simp [placedGridBend, HalfOpenLatticeBox.axisSlab]
  · intro k hk
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
  · cases s <;> simp [placedGridBend, HalfOpenLatticeBox.axisSlab]
  · intro k hk
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk,
      placedGridRoom, placedGridCore, hAligned k hk]

/-- After leaving the fixed native aperture, the turn extends away from
the far tangent plane to a free grid label. Its vertical room and link
coordinates are unchanged, including when the turn is reflected. -/
theorem StackedPhysicalExit.exists_outwardGridBend {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (j : Fin 3) (hj : j ≠ axis) (hT : 0 < T) (cut : ℤ) (hCut : (f j : ℤ) ≤ cut)
    (margin : ℕ) (banned : Finset ℤ) :
    ∃ (q : Site 3) (turn : ℕ),
      (∀ k ≠ j, q k = E.site k) ∧ q j ∉ banned ∧
      margin ≤ turn ∧ turn < margin + (banned.card + 1) * (4 * T) ∧
      (if s j then (placedGridRoom T q).upper j = openCornerAnchor F s j - cut - turn
        else (placedGridRoom T q).lower j = openCornerAnchor F s j + cut + turn) ∧
      let B := placedGridBend T E.site q j (s j) false
      let C := placedGridBend T E.site q j (s j) true
      (margin : ℤ) ≤ B.upper j - B.lower j ∧
      CorridorRoomProfile B C (placedGridRoom T E.site) (placedGridCore T E.site) j (!(s j)) ∧
      CorridorRoomProfile B C (placedGridRoom T q) (placedGridCore T q) j (s j) := by
  let a := openCornerAnchor F s j
  let b := if s j then a - cut else a + cut
  obtain ⟨p, k, hp, hpUpper, hFree, hPhase⟩ := exists_gridAlignedOrientedInterval_avoiding b (s j) T margin hT banned
  let q := Function.update E.site j k
  have hSame (k' : Fin 3) (hk' : k' ≠ j) : q k' = E.site k' :=
    Function.update_of_ne hk' _ _
  have hq : q j = k := Function.update_self _ _ _
  have hNew : if s j then (placedGridRoom T q).upper j = a - cut - p
      else (placedGridRoom T q).lower j = a + cut + p := by
    cases hs : s j
    · simp [b, hs] at hPhase
      simpa [placedGridRoom, hq] using hPhase.symm
    · simp [b, hs] at hPhase
      have hm := hPhase.symm
      simp only [if_true, placedGridRoom, hq]
      omega
  refine ⟨q, p, hSame, hq.symm ▸ hFree, hp, hpUpper, hNew, ?_,
    placedGridBend_roomProfiles T _ _ _ _ (fun k hk => (hSame k hk).symm)⟩
  obtain ⟨hl, hu, _, _⟩ := E.profile.transverse j hj
  have hWindow : ((E.offset j : ℤ) + 3 * (T : ℤ)) ≤ (f j : ℤ) := by
    exact_mod_cast E.transverse j hj
  have hp' : (margin : ℤ) ≤ p := Int.ofNat_le.mpr hp
  have he : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  cases hs : s j
  · have ha : (placedGridRoom T E.site).upper j = a + ((E.offset j : ℤ) + 3 * (T : ℤ)) := by
      simpa [a, openCornerGridExitLink, openCornerBox, hs, hj, he] using hu
    simp only [hs, Bool.false_eq_true, if_false] at hNew
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, ha, hNew]
    omega
  · have ha : (placedGridRoom T E.site).lower j = a - ((E.offset j : ℤ) + 3 * (T : ℤ)) := by
      simpa [a, openCornerGridExitLink, openCornerBox, hs, hj, he] using hl
    simp only [hs, if_true] at hNew
    simp [placedGridBend, HalfOpenLatticeBox.axisSlab, ha, hNew]
    omega

def StackedPhysicalExit.bentTrackCells {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (q : Site 3) (j : Fin 3) :
    Finset (Site 3) :=
  E.outerLink.finsetCells ∪ (placedGridRoom T E.site).finsetCells ∪
    (placedGridBend T E.site q j (s j) false).finsetCells ∪ (placedGridRoom T q).finsetCells

/-- Native link, turn room, bend, and receiving room all stay in the
same original vertical aperture. -/
theorem StackedPhysicalExit.bentTrackCells_verticalBand {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis)
    (q : Site 3) (j : Fin 3) (hAxis : (2 : Fin 3) ≠ axis) (hJ : (2 : Fin 3) ≠ j)
    (hQ : q 2 = E.site 2) {u : Site 3} (hu : u ∈ E.bentTrackCells q j) :
    (E.offset 2 : ℤ) ≤ openCornerCoordinate (openCornerAnchor F s) s u 2 ∧
      openCornerCoordinate (openCornerAnchor F s) s u 2 < (E.offset 2 : ℤ) + 3 * (T : ℤ) := by
  have hOuter : E.outerLink.lower 2 ≤ u 2 ∧ u 2 < E.outerLink.upper 2 := by
    have hEnds := E.profile.transverse 2 hAxis
    change (placedGridRoom T E.site).lower 2 = E.outerLink.lower 2 ∧
      (placedGridRoom T E.site).upper 2 = E.outerLink.upper 2 ∧ _ at hEnds
    have hRoom : (placedGridRoom T E.site).lower 2 ≤ u 2 ∧
        u 2 < (placedGridRoom T E.site).upper 2 →
        E.outerLink.lower 2 ≤ u 2 ∧ u 2 < E.outerLink.upper 2 := by rw [hEnds.1, hEnds.2.1]; exact id
    simp only [bentTrackCells, Finset.mem_union] at hu
    rcases hu with ((hx | hx) | hx) | hx
    · exact (E.outerLink.mem_finsetCells_iff u).mp hx 2
    · exact hRoom ((HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2)
    · apply hRoom
      have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2
      simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ] using hh
    · apply hRoom
      have hh := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hx 2
      simpa [placedGridRoom, hQ] using hh
  have hW : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  cases hs : s 2 <;>
    simp [StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, openCornerCoordinate,
      hAxis, hs, hW] at hOuter ⊢ <;> omega

/-- Two simultaneous native exits from the same node give physically
disjoint horizontal tracks under the fixed staggered aperture convention. -/
theorem nativeBentTracks_disjoint {T fat m₀ m₁ extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool}
    (E₀ : StackedPhysicalExit T m₀ extra F f L s 0) (E₁ : StackedPhysicalExit T m₁ extra F f L s 1)
    (q₀ q₁ : Site 3) (h₀ : q₀ 2 = E₀.site 2) (h₁ : q₁ 2 = E₁.site 2)
    (hF : E₀.offset 2 < openCornerNativeOffset T fat 0 2 + 4 * T)
    (hG : openCornerNativeOffset T fat 1 2 ≤ E₁.offset 2) :
    Disjoint (E₀.bentTrackCells q₀ 1) (E₁.bentTrackCells q₁ 0) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hf := E₀.bentTrackCells_verticalBand q₀ 1 (by decide) (by decide) h₀ hu
  have hg := E₁.bentTrackCells_verticalBand q₁ 0 (by decide) (by decide) h₁ hv
  have hGap := fixedAperture_nativeVerticalBands_separated T fat _ _ hF hG
  omega

end ContinuousRectangleTilings
