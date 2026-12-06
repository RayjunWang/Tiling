import Theorems.RectangleTilingsFixedApertureExits

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

def openCornerTurnAxis (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

theorem openCornerTurnAxis_ne (i : Fin 3) : openCornerTurnAxis i ≠ i := by
  fin_cases i <;> decide

theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide

theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]

theorem StackedPhysicalExit.native_tangent_interval {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3}
    {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (j : Fin 3) (hj : j ≠ axis)
    (hWidth : F.upper j - F.lower j = (f j : ℤ)) {u : Site 3} (hu : u ∈ E.outerLink.finsetCells) :
    F.lower j ≤ u j ∧ u j < F.upper j := by
  have hv := (mem_openCornerBox _ _ _ _ _).mp hu j
  have hq : (0 : ℤ) ≤ E.offset j := Int.natCast_nonneg _
  have hT : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
  have hf : (E.offset j : ℤ) + 3 * (T : ℤ) ≤ (f j : ℤ) := by
    exact_mod_cast E.transverse j hj
  cases hs : s j <;>
    simp [openCornerCoordinate, openCornerAnchor, hs, hj, hT] at hv <;> omega

structure FixedApertureBentExit (I : Type*) [Fintype I] (banned : Fin 3 → Finset ℤ)
    (T fat minSpan turnMargin extra : ℕ) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : Fin 3) (cut : ℤ) where
  native : StackedPhysicalExit T minSpan extra F f L s axis
  far : Site 3
  turn : ℕ
  transverse : ∀ j ≠ axis, openCornerNativeOffset T fat axis j ≤ native.offset j ∧
    native.offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ native.offset j + 3 * T + fat ≤ f j
  same : ∀ j ≠ openCornerTurnAxis axis, far j = native.site j
  span_lt : native.span < minSpan + ((banned axis).card + Fintype.card I + 1) * (4 * T)
  turn_min : turnMargin ≤ turn
  turn_lt : turn < turnMargin + ((banned (openCornerTurnAxis axis)).card + Fintype.card I + 1) * (4 * T)
  turn_plane : let j := openCornerTurnAxis axis
    if s j then (placedGridRoom T far).upper j = openCornerAnchor F s j - cut - turn
      else (placedGridRoom T far).lower j = openCornerAnchor F s j + cut + turn
  turn_width : let j := openCornerTurnAxis axis
    let B := placedGridBend T native.site far j (s j) false
    (turnMargin : ℤ) ≤ B.upper j - B.lower j

/-- Every terminal gets two private horizontal labels away from the
whole finite forbidden family. The count enters only the two outgoing
length budgets. The F/G transverse apertures stay fixed. -/
theorem exists_fixedApertureBentExitFamily {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T fat minSpan turnMargin extra : ℕ) (hT : 0 < T)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ) (hAxis : ∀ t, axis t ≠ 2)
    (hCut : ∀ t, (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hBudget : ∀ t, minSpan + ((banned (axis t)).card + Fintype.card I + 1) * (4 * T) + 3 * T ≤ extra)
    (hFit : ∀ t j, j ≠ axis t → openCornerNativeOffset T fat (axis t) j + 7 * T + fat ≤ f t j) :
    ∃ X : ∀ t, FixedApertureBentExit I banned T fat minSpan turnMargin extra
        (F t) (f t) (L t) (s t) (axis t) (cut t),
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (X t).far j) ∧
      ∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j := by
  classical
  let Data (t : I) := FixedApertureBentExit I banned T fat minSpan turnMargin extra
    (F t) (f t) (L t) (s t) (axis t) (cut t)
  have step (t : I) (used : Fin 3 → Finset ℤ) (hSize : ∀ j, (used j).card ≤ Fintype.card I) :
      ∃ Y : Data t, ∀ j ≠ (2 : Fin 3), Y.far j ∉ banned j ∪ used j := by
    let Ban (j : Fin 3) := banned j ∪ used j
    have hb (j : Fin 3) : (Ban j).card + 1 ≤ (banned j).card + Fintype.card I + 1 :=
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (hSize j) _)) _
    have hMul (j : Fin 3) : ((Ban j).card + 1) * (4 * T) ≤
        ((banned j).card + Fintype.card I + 1) * (4 * T) := Nat.mul_le_mul_right _ (hb j)
    have hExtra := hBudget t
    obtain ⟨E, hE, hSpan, hOffsets⟩ :=
      exists_fixedApertureStackedExit (F t) (f t) (L t) (s t) (axis t) T fat minSpan extra hT
        (Ban (axis t)) (by have := hMul (axis t); omega) (hFit t)
    let j := openCornerTurnAxis (axis t)
    have hj : j ≠ axis t := openCornerTurnAxis_ne _
    obtain ⟨far, turn, hSame, hFree, hMin, hMax, hPlane, hWidth, _, _⟩ :=
      E.exists_outwardGridBend j hj hT (cut t) (hCut t) turnMargin (Ban j)
    refine ⟨⟨E, far, turn, hOffsets, hSame, by have := hMul (axis t); omega, hMin,
      hMax.trans_le (Nat.add_le_add_left (hMul j) _), hPlane, hWidth⟩, ?_⟩
    intro k hk
    rcases horizontal_eq_normal_or_turn (hAxis t) hk with rfl | h
    · change far (axis t) ∉ Ban (axis t)
      rwa [hSame (axis t) hj.symm]
    · subst k
      exact hFree
  have built (J : Finset I) : ∃ X : ∀ t, Data t,
      (∀ j ≠ (2 : Fin 3), (J : Set I).InjOn (fun t => (X t).far j)) ∧
      ∀ t ∈ J, ∀ j ≠ (2 : Fin 3), (X t).far j ∉ banned j := by
    induction J using Finset.induction_on with
    | empty =>
      have nonEmpty (t : I) : Nonempty (Data t) := by
        obtain ⟨Y, _⟩ := step t (fun _ => ∅) (by simp)
        exact ⟨Y⟩
      exact ⟨fun t => Classical.choice (nonEmpty t), by simp, by simp⟩
    | @insert t J ht ih =>
      obtain ⟨X, hInj, hBan⟩ := ih
      let used (j : Fin 3) := J.image (fun u => (X u).far j)
      obtain ⟨Y, hNew⟩ := step t used (fun _ => Finset.card_image_le.trans (Finset.card_le_univ J))
      let Z := Function.update X t Y
      have hUnused (j : Fin 3) (hj : j ≠ 2) : Y.far j ∉ used j :=
        fun h => hNew j hj (Finset.mem_union_right _ h)
      refine ⟨Z, ?_, ?_⟩
      · intro j hj u hu v hv he
        rw [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact hu.trans hv.symm
        · subst u
          have h : v ≠ t := fun h => ht (h ▸ hv)
          simp only [Z, Function.update_self, Function.update_of_ne h] at he
          exact False.elim (hUnused j hj (Finset.mem_image.mpr ⟨v, hv, he.symm⟩))
        · subst v
          have h : u ≠ t := fun h => ht (h ▸ hu)
          simp only [Z, Function.update_self, Function.update_of_ne h] at he
          exact False.elim (hUnused j hj (Finset.mem_image.mpr ⟨u, hu, he⟩))
        · have hu' : u ≠ t := fun h => ht (h ▸ hu)
          have hv' : v ≠ t := fun h => ht (h ▸ hv)
          exact hInj j hj hu hv (by simpa only [Z, Function.update_of_ne hu', Function.update_of_ne hv'] using he)
      · intro u hu j hj
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa only [Z, Function.update_self] using
            (fun h => hNew j hj (Finset.mem_union_left _ h) : Y.far j ∉ banned j)
        · have hn : u ≠ t := fun h => ht (h ▸ hu)
          simpa only [Z, Function.update_of_ne hn] using hBan u hu j hj
  obtain ⟨X, hInj, hBan⟩ := built (Finset.univ : Finset I)
  exact ⟨X, fun j hj _ _ h => hInj j hj (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun t => hBan t (Finset.mem_univ t)⟩

namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)

/-- The entire bent track stays in the same padded guard as its initial
link when its outward turn fits the remaining tangent span. -/
theorem track_subset_guard (hT : 0 < T) (hAxis : axis ≠ 2)
    (hL : ∀ j, f j ≤ openCornerReach f L j) (hCut : 0 ≤ cut)
    (hTurn : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra) :
    X.native.bentTrackCells X.far (openCornerTurnAxis axis) ⊆
      (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)).finsetCells := by
  let j := openCornerTurnAxis axis
  let a := openCornerAnchor F s
  let E := X.native
  let G := openCornerHull a s (openCornerPaddedReach f L extra)
  let R₀ := placedGridRoom T E.site
  let R₁ := placedGridRoom T X.far
  let B := placedGridBend T E.site X.far j (s j) false
  have hT' : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
  have hJ : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  have hWire : E.outerLink.finsetCells ∪ R₀.finsetCells ⊆ G.finsetCells := by
    have hb := openCorner_exitLinkWithRoom_subset_guard a s axis (openCornerReach f L axis)
      E.offset f E.site T E.span E.span le_rfl E.transverse E.profile
    have hc := openCornerExitGuard_subset_paddedHull a s f L axis hAxis T E.span hL
    apply (hb.trans hc).trans
    intro u hu
    simp only [G, openCornerHull, mem_openCornerBox] at hu ⊢
    intro k
    refine ⟨(hu k).1, (hu k).2.trans_le ?_⟩
    by_cases hk : k = 2
    · simp [openCornerPaddedReach, hk]
    · have hs : (E.span : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast E.span_max
      simp only [openCornerPaddedReach, if_neg hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega
  have hR₀pos (k : Fin 3) : R₀.lower k < R₀.upper k := by
    dsimp [R₀, placedGridRoom]
    omega
  have hR₀ : R₀.IsNestedIn G := by
    intro k
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hR₀pos
      (Finset.subset_union_right.trans hWire) k
    exact ⟨hl, (hR₀pos k).le, hu⟩
  have hR₁pos (k : Fin 3) : R₁.lower k < R₁.upper k := by
    dsimp [R₁, placedGridRoom]
    omega
  have hR₁ : R₁.IsNestedIn G := by
    intro k
    by_cases hk : k = j
    · subst k
      have ht := X.turn_plane
      change cut + (X.turn : ℤ) + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra at hTurn
      have hw : R₁.upper j = R₁.lower j + 3 * (T : ℤ) := rfl
      have ht0 : (0 : ℤ) ≤ X.turn := Int.natCast_nonneg _
      change (if s j then R₁.upper j = a j - cut - X.turn else R₁.lower j = a j + cut + X.turn) at ht
      cases hs : s j <;>
        simp [G, openCornerHull, openCornerBox, openCornerPaddedReach, Nat.cast_add, hs, hJ] at ht ⊢ <;> omega
    · have hl : R₁.lower k = R₀.lower k := by simp [R₁, R₀, E, placedGridRoom, X.same k hk]
      have hu : R₁.upper k = R₀.upper k := by simp [R₁, R₀, E, placedGridRoom, X.same k hk]
      rw [hl, hu]
      exact hR₀ k
  have hB : B.IsNestedIn G := by
    intro k
    by_cases hk : k = j
    · subst k
      have h₁ := hR₀ j
      have h₂ := hR₁ j
      have hw : B.lower j ≤ B.upper j := by
        have h : (turnMargin : ℤ) ≤ B.upper j - B.lower j := X.turn_width
        omega
      refine ⟨?_, hw, ?_⟩
      · cases hs : s j
        · have hB₀ : B.lower j = R₀.upper j := by simp [B, R₀, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₀]
          exact h₁.1.trans h₁.2.1
        · have hB₁ : B.lower j = R₁.upper j := by simp [B, R₁, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₁]
          exact h₂.1.trans h₂.2.1
      · cases hs : s j
        · have hB₁ : B.upper j = R₁.lower j := by simp [B, R₁, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₁]
          exact h₂.2.1.trans h₂.2.2
        · have hB₀ : B.upper j = R₀.lower j := by simp [B, R₀, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₀]
          exact h₁.2.1.trans h₁.2.2
    · simpa [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk, R₀] using hR₀ k
  exact Finset.union_subset (Finset.union_subset hWire hB.finsetCells_subset) hR₁.finsetCells_subset

/-- If a foreign column has both labels safe and its normal label
differs from this track's final one, it cannot meet the physical track. -/
theorem foreignColumn_avoids_track (hT : 0 < T) (hAxis : axis ≠ 2)
    (label : Site 3)
    (hNative : ∀ u ∈ X.native.outerLink.finsetCells,
      u (openCornerTurnAxis axis) / gridPitch T ∈ banned (openCornerTurnAxis axis))
    (hSafe : label (openCornerTurnAxis axis) ∉ banned (openCornerTurnAxis axis))
    (hNormal : label axis ≠ X.far axis) :
    ∀ u ∈ X.native.bentTrackCells X.far (openCornerTurnAxis axis),
      ¬ (∀ j ≠ (2 : Fin 3), u j / gridPitch T = label j) := by
  intro u hu hColumn
  let j := openCornerTurnAxis axis
  have hJ : j ≠ axis := openCornerTurnAxis_ne _
  have hV : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  simp only [StackedPhysicalExit.bentTrackCells, Finset.mem_union] at hu
  rcases hu with ((hLink | hRoom) | hBend) | hFar
  · exact hSafe (hColumn j hV ▸ hNative u hLink)
  · have h := gridRoom_interval_ediv T hT X.native.site axis (u axis)
      (((placedGridRoom T X.native.site).mem_finsetCells_iff u).mp hRoom axis)
    exact hNormal ((hColumn axis hAxis).symm.trans (h.trans (X.same axis hJ.symm).symm))
  · have hBox := ((placedGridBend T X.native.site X.far j (s j) false).mem_finsetCells_iff u).mp hBend axis
    have ha : (placedGridRoom T X.native.site).lower axis ≤ u axis ∧
        u axis < (placedGridRoom T X.native.site).upper axis := by
      simpa [placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hJ.symm] using hBox
    have h := gridRoom_interval_ediv T hT X.native.site axis (u axis) ha
    exact hNormal ((hColumn axis hAxis).symm.trans (h.trans (X.same axis hJ.symm).symm))
  · have h := gridRoom_interval_ediv T hT X.far axis (u axis)
      (((placedGridRoom T X.far).mem_finsetCells_iff u).mp hFar axis)
    exact hNormal ((hColumn axis hAxis).symm.trans h)

end FixedApertureBentExit

/-- With the original physical footprints as forbidden projections,
every other final column misses the whole literal bent track. The
same argument permits more forbidden projections or wider masks. -/
theorem fixedApertureBentExitFamily_foreignColumn_disjoint {I V : Type} [Fintype I]
    (S : Finset V) (F : V → HalfOpenLatticeBox 3) (owner : I → V)
    {T fat minSpan turnMargin extra : ℕ}
    (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (banned : Fin 3 → Finset ℤ)
    (X : ∀ t, FixedApertureBentExit I banned T fat minSpan turnMargin extra
      (F (owner t)) (f t) (L t) (s t) (axis t) (cut t))
    (hT : 0 < T) (hAxis : ∀ t, axis t ≠ 2)
    (hOwned : ∀ t, owner t ∈ S) (hSize : ∀ t j, (F (owner t)).upper j - (F (owner t)).lower j = (f t j : ℤ))
    (hBanned : ∀ j, blockedCohortMeshLabels S F T j ⊆ banned j)
    (hSafe : ∀ t j, j ≠ (2 : Fin 3) → (X t).far j ∉ banned j)
    (hInj : ∀ j ≠ (2 : Fin 3), Function.Injective (fun t => (X t).far j))
    {t u : I} (htu : t ≠ u) :
    ∀ x ∈ (X t).native.bentTrackCells (X t).far (openCornerTurnAxis (axis t)),
      ¬ (∀ j ≠ (2 : Fin 3), x j / gridPitch T = (X u).far j) := by
  apply (X t).foreignColumn_avoids_track hT (hAxis t) (X u).far
  · intro x hx
    apply hBanned
    apply mem_blockedCohortMeshLabels_of_interval (hOwned t)
    exact (X t).native.native_tangent_interval _ (openCornerTurnAxis_ne _) (hSize t _) hx
  · exact hSafe u _ (openCornerTurnAxis_ne_vertical _)
  · exact fun h => htu ((hInj _ (hAxis t) h).symm)

end ContinuousRectangleTilings
