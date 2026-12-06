import Theorems.RectangleTilingsNativeCoreDelivery
import Theorems.RectangleTilingsProjectedRodExterior

/-! Widen the actual native core after its fixed-aperture departure. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton ProjectedRodExterior

/-- A wide receiver is centered on the chosen native core and touches
the same literal far face of the whole native enclosure. -/
def nativeLandingRoom (A : HalfOpenLatticeBox 3) (T wing : ℕ) (p : Site 3)
    (reflected : Bool) (cut : ℤ) : HalfOpenLatticeBox 3 :=
  (⟨fun j => (placedGridCore T p).lower j - (wing : ℤ),
    fun j => (placedGridCore T p).upper j + (wing : ℤ)⟩ : HalfOpenLatticeBox 3).axisSlab 2
    (if reflected then A.lower 2 else cut) (if reflected then cut else A.upper 2)

def nativeBeforeLanding (A : HalfOpenLatticeBox 3) (reflected : Bool) (cut : ℤ) : HalfOpenLatticeBox 3 :=
  A.axisSlab 2 (if reflected then cut else A.lower 2) (if reflected then A.upper 2 else cut)

theorem nativeLandingRoom_tangent_width (A : HalfOpenLatticeBox 3) (T wing : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) (j : Fin 3) (hj : j ≠ 2) :
    (nativeLandingRoom A T wing p reflected cut).upper j -
      (nativeLandingRoom A T wing p reflected cut).lower j = (T : ℤ) + 2 * (wing : ℤ) := by
  simp [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
  omega

theorem nativeLandingRoom_tangent_period (A : HalfOpenLatticeBox 3) (T wing M : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) (j : Fin 3) (hj : j ≠ 2)
    (hT : M ∣ T) (hWing : M ∣ wing) :
    (M : ℤ) ∣ (nativeLandingRoom A T wing p reflected cut).upper j -
      (nativeLandingRoom A T wing p reflected cut).lower j := by
  rw [nativeLandingRoom_tangent_width A T wing p reflected cut j hj]
  exact dvd_add (Int.natCast_dvd_natCast.mpr hT) ((Int.natCast_dvd_natCast.mpr hWing).mul_left 2)

theorem nativeLandingRoom_separated_of_label_gap (A B : HalfOpenLatticeBox 3) (T wing gap : ℕ)
    (p q : Site 3) (s t : Bool) (cut cut' : ℤ) (hT : 0 < T)
    (j : Fin 3) (hj : j ≠ 2)
    (hLabel : ((T + 2 * wing + gap : ℕ) : ℤ) ≤ |p j - q j|) :
    (nativeLandingRoom A T wing p s cut).SeparatedBy
      (nativeLandingRoom B T wing q t cut') gap := by
  have hPitch : (1 : ℤ) ≤ gridPitch T := by
    have h := Int.natCast_pos.mpr hT
    dsimp only [gridPitch]
    omega
  have hmul (z : ℤ) (hz : ((T + 2 * wing + gap : ℕ) : ℤ) ≤ z) : z ≤ z * gridPitch T := by
    have hN := (Int.natCast_nonneg (T + 2 * wing + gap)).trans hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hPitch hN
  refine ⟨j, ?_⟩
  simp only [nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridCore]
  by_cases h : q j ≤ p j
  · have hz := hLabel
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hz
    have hm := (hz.trans (hmul _ hz))
    rw [sub_mul] at hm
    push_cast at hm
    exact Or.inr (by omega)
  · have h' : p j ≤ q j := le_of_lt (not_le.mp h)
    have hz := hLabel
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h')] at hz
    have hm := (hz.trans (hmul _ hz))
    rw [sub_mul] at hm
    push_cast at hm
    exact Or.inl (by omega)

theorem nativeLandingRoom_delivery_contact (A : HalfOpenLatticeBox 3) (T wing : ℕ)
    (p : Site 3) (reflected : Bool) (cut : ℤ) :
    let pre := nativeBeforeLanding A reflected cut
    FatRectangularFaceAdjacent (T : ℤ) (nativeDeliveryColumn pre T p reflected)
      (nativeLandingRoom A T wing p reflected cut) := by
  intro pre
  refine ⟨2, ?_, ?_⟩
  · cases reflected <;>
      simp [pre, nativeDeliveryColumn, nativeDeliveryEnd, nativeBeforeLanding,
        nativeLandingRoom, HalfOpenLatticeBox.axisSlab]
  · intro j hj
    have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
    simp only [nativeDeliveryColumn, nativeLandingRoom, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj]
    rw [min_eq_left (by omega), max_eq_left (by omega)]
    simp [placedGridCore]
    omega

/-- The wider continuation is still one positive prefix prism at the
literal event height because both transverse widths are periodic. -/
theorem TwoAxisCondition.exists_positiveNativeLandingPrefix_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
      (i : Fin 4) (A : HalfOpenLatticeBox 3) (T wing : ℕ) (p : Site 3) (reflected : Bool)
      (cut start : ℤ) (front : ℕ),
      M ∣ T → M ∣ wing → D ≤ front →
      (if reflected then (D : ℤ) ≤ cut - A.lower 2 else (D : ℤ) ≤ A.upper 2 - cut) →
      FiniteRegionTiling P (extrudedRegion i start front (nativeLandingRoom A T wing p reflected cut).finsetCells) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_networkPrefixPrism_threshold_four
  refine ⟨D, hD, fun M hM i A T wing p reflected cut start front hMT hMW hFront hDepth => ?_⟩
  let B := nativeLandingRoom A T wing p reflected cut
  have hZ : (D : ℤ) ≤ B.upper 2 - B.lower 2 := by
    cases reflected <;>
      simpa [B, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] using hDepth
  exact fill M hM i 2 B start front hFront hZ
    (fun j => by
      by_cases h : j = 2
      · subst j
        exact sub_nonneg.mp ((Int.natCast_nonneg D).trans hZ)
      · apply sub_nonneg.mp
        dsimp only [B]
        rw [nativeLandingRoom_tangent_width A T wing p reflected cut j h]
        positivity)
    (fun j hj => nativeLandingRoom_tangent_period A T wing M p reflected cut j hj hMT hMW)

/-- Box collars can also be removed inside an already punctured
ambient. Every new collar is computed from the actual box endpoints. -/
theorem ProjectedRodExterior.connected_exterior_relative {ι : Type*}
    (I : Finset ι) (B : HalfOpenLatticeBox 3) (R : ι → HalfOpenLatticeBox 3)
    (U : Set (Site 3)) (hConn : RegionPathConnected WireGridAdjacent U)
    (hSub : U ⊆ B.cells)
    (hNest : ∀ i ∈ I, (R i).IsNestedIn B)
    (hPos : ∀ i ∈ I, ∀ j, (R i).lower j < (R i).upper j)
    (hNS : ∀ i ∈ I, NonspanningTwo B (R i))
    (hSafe : ∀ i ∈ I, (collarOuter B (R i)).cells \ (R i).cells ⊆ U)
    (hSep : (I : Set ι).Pairwise fun a b => (R a).SeparatedBy (R b) 1) :
    RegionPathConnected WireGridAdjacent (U \ {x | ∃ i ∈ I, x ∈ (R i).cells}) := by
  let collar (i : ι) := (collarOuter B (R i)).cells \ (R i).cells
  apply regionPathConnected_remove_nodes_with_collars (fun _ _ h => h.symm) I
    (fun i => (R i).cells) collar hConn
    (fun i hi => collar_connected B (R i) (hNest i hi) (hPos i hi) (hNS i hi))
    (fun i hi => collar_nonempty B (R i) (hNest i hi) (hPos i hi) (hNS i hi))
  · intro i hi x hx
    refine ⟨hSafe i hi hx, ?_⟩
    rintro ⟨j, hj, hJ⟩
    by_cases he : i = j
    · exact hx.2 (he ▸ hJ)
    · obtain ⟨k, hk | hk⟩ := hSep hi hj he
      · have hB := hx.1 k
        have hR := hJ k
        change _ ∧ x k < min (B.upper k) ((R i).upper k + 1) at hB
        have h := min_le_right (B.upper k) ((R i).upper k + 1)
        omega
      · have hB := hx.1 k
        have hR := hJ k
        change max (B.lower k) ((R i).lower k - 1) ≤ x k ∧ _ at hB
        have h := le_max_right (B.lower k) ((R i).lower k - 1)
        omega
  · intro i hi x y hx hy hY hAdj
    refine ⟨?_, hx.2⟩
    obtain ⟨axis, hops, hEq⟩ := hAdj
    intro j
    have hxB := hSub hx.1 j
    have hyR := hY j
    have hb : (R i).lower j - 1 ≤ x j ∧ x j < (R i).upper j + 1 := by
      by_cases hj : j = axis
      · subst j
        rcases hops with h | h <;> omega
      · rw [hEq j hj]
        omega
    exact ⟨max_le hxB.1 hb.1, lt_min hxB.2 hb.2⟩

/-- Insert broad rooms after the original thin native track, then
connect the original room to its own broad room with a private narrow
delivery. This preserves connectivity of the exact remaining exterior. -/
theorem nativeLandingRooms_exterior_connected {I : Type*}
    (S : Finset I) (A : HalfOpenLatticeBox 3) (T wing : ℕ) (reflected : Bool) (cut : ℤ) (p : I → Site 3)
    (old : Set (Site 3)) (hT : 0 < T)
    (hInitial : RegionPathConnected WireGridAdjacent (A.cells \ old))
    (hOldBand : ∀ x ∈ old, if reflected then cut + 1 ≤ x 2 else x 2 + 1 < cut)
    (hCut : A.lower 2 < cut ∧ cut < A.upper 2)
    (hA : ∀ j, A.lower j ≤ A.upper j)
    (hSide : ∀ t ∈ S, ∀ j ≠ (2 : Fin 3),
      A.lower j < (nativeLandingRoom A T wing (p t) reflected cut).lower j ∧
      (nativeLandingRoom A T wing (p t) reflected cut).upper j < A.upper j)
    (hPair : (S : Set I).Pairwise fun t u =>
      (nativeLandingRoom A T wing (p t) reflected cut).SeparatedBy
        (nativeLandingRoom A T wing (p u) reflected cut) 1)
    (hRoom : ∀ t ∈ S, (placedGridRoom T (p t)).IsNestedIn (nativeBeforeLanding A reflected cut))
    (hDepth : ∀ t ∈ S, (T : ℤ) ≤ (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).2 -
      (nativeDeliveryEnd (nativeBeforeLanding A reflected cut) T (p t) reflected).1)
    (hOwn : ∀ t ∈ S, (placedGridRoom T (p t)).cells ⊆ old)
    (hOldSafe : ∀ t ∈ S, Disjoint (nativeDeliveryCollar (nativeBeforeLanding A reflected cut) T (p t) reflected).cells old)
    (hPrivate : (S : Set I).Pairwise fun t u => ∃ j ≠ (2 : Fin 3), p t j ≠ p u j) :
    let before := nativeBeforeLanding A reflected cut
    RegionPathConnected WireGridAdjacent
      ((A.cells \ old) \ {x | ∃ t ∈ S, x ∈ (nativeLandingRoom A T wing (p t) reflected cut).cells ∨
        x ∈ (nativeDeliveryColumn before T (p t) reflected).cells}) := by
  intro before
  let W (t : I) := nativeLandingRoom A T wing (p t) reflected cut
  let R (t : I) := placedGridRoom T (p t)
  let B (t : I) := nativeDeliveryCollar before T (p t) reflected
  let C (t : I) := nativeDeliveryColumn before T (p t) reflected
  have hT' : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have hWing : (0 : ℤ) ≤ wing := Int.natCast_nonneg _
  have hw (t : I) (j : Fin 3) : (W t).lower j < (W t).upper j := by
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] <;> omega
    · have ht := nativeLandingRoom_tangent_width A T wing (p t) reflected cut j hj
      change (W t).upper j - (W t).lower j = _ at ht
      omega
  have hWNest (t : I) (ht : t ∈ S) : (W t).IsNestedIn A := by
    intro j
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] <;> omega
    · have hs := hSide t ht j hj
      exact ⟨hs.1.le, (hw t j).le, hs.2.le⟩
  have hNS (t : I) (ht : t ∈ S) : NonspanningTwo A (W t) :=
    ⟨0, 1, by decide, Or.inl (hSide t ht 0 (by decide)).1, Or.inl (hSide t ht 1 (by decide)).1⟩
  have hSafe (t : I) (ht : t ∈ S) :
      (collarOuter A (W t)).cells \ (W t).cells ⊆ A.cells \ old := by
    intro x hx
    have hn := (nested_collar A (W t) (hWNest t ht)).2
    refine ⟨fun j => ⟨(hn j).1.trans (hx.1 j).1, (hx.1 j).2.trans_le (hn j).2.2⟩, ?_⟩
    intro ho
    have h := hOldBand x ho
    have hxL := (le_max_right (A.lower 2) ((W t).lower 2 - 1)).trans (hx.1 2).1
    have hxU := (hx.1 2).2.trans_le (min_le_right (A.upper 2) ((W t).upper 2 + 1))
    cases reflected <;> simp [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] at h hxL hxU <;> omega
  let U := (A.cells \ old) \ {x | ∃ t ∈ S, x ∈ (W t).cells}
  have hConn : RegionPathConnected WireGridAdjacent U :=
    ProjectedRodExterior.connected_exterior_relative S A W (A.cells \ old) hInitial
      Set.diff_subset hWNest (fun t _ => hw t) hNS hSafe hPair
  have hBefore : before.IsNestedIn A := by
    intro j
    by_cases hj : j = 2
    · subst j
      cases reflected <;> simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab] <;> omega
    · have hA := hA j
      simp [before, nativeBeforeLanding, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, hA]
  have hShell (t : I) (ht : t ∈ S) : StraightCorridorShell (B t) (C t) 2 (T : ℤ) := by
    refine ⟨rfl, rfl, hDepth t ht, ?_⟩
    intro j hj c
    have h := room_margins T (p t) j c
    cases c with
    | none => simpa [B, C, nativeDeliveryCollar, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab,
        Function.update_of_ne hj, annularGridInterval] using h
    | some b => cases b <;> simpa [B, C, nativeDeliveryCollar, nativeDeliveryColumn,
        HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, annularGridInterval] using h
  have hLateral (t : I) (ht : t ∈ S) : (B t).cells \ (C t).cells ⊆ U := by
    intro x hx
    have hn := nativeDeliveryCollar_nested before T (p t) reflected (hRoom t ht)
    have hBt : x ∈ before.cells := fun j => ⟨(hn j).1.trans (hx.1 j).1, (hx.1 j).2.trans_le (hn j).2.2⟩
    have hA : x ∈ A.cells := fun j =>
      ⟨(hBefore j).1.trans (hBt j).1, (hBt j).2.trans_le (hBefore j).2.2⟩
    refine ⟨⟨hA, fun ho => Set.disjoint_left.mp (hOldSafe t ht) hx.1 ho⟩, ?_⟩
    rintro ⟨u, _, hu⟩
    have h₁ := hBt 2
    have h₂ := hu 2
    cases reflected <;> simp [W, before, nativeBeforeLanding, nativeLandingRoom,
      HalfOpenLatticeBox.axisSlab] at h₁ h₂ <;> omega
  have hEnd (t : I) (ht : t ∈ S) : Disjoint U (StraightCorridorShell.endSites (B t) (C t) 2) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hyZ : x 2 = (B t).lower 2 - 1 ∨ x 2 = (B t).upper 2 := hy.1
    have hCross (j : Fin 3) (hj : j ≠ 2) :
        (placedGridCore T (p t)).lower j ≤ x j ∧ x j < (placedGridCore T (p t)).upper j := by
      simpa [C, nativeDeliveryColumn, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hy.2 j hj
    have hZ : ((R t).lower 2 ≤ x 2 ∧ x 2 < (R t).upper 2) ∨
        ((W t).lower 2 ≤ x 2 ∧ x 2 < (W t).upper 2) := by
      have hr : (placedGridRoom T (p t)).upper 2 - (placedGridRoom T (p t)).lower 2 = 3 * (T : ℤ) := by
        simp [placedGridRoom]
      cases reflected <;> simp [B, R, W, before, nativeBeforeLanding,
        nativeDeliveryCollar, nativeDeliveryEnd, nativeLandingRoom, HalfOpenLatticeBox.axisSlab] at hyZ ⊢ <;> omega
    rcases hZ with hz | hz
    · apply hx.1.2
      apply hOwn t ht
      intro j
      by_cases hj : j = 2
      · simpa only [hj] using hz
      · have h := hCross j hj
        simp only [placedGridRoom]
        simp only [placedGridCore] at h
        omega
    · apply hx.2
      refine ⟨t, ht, fun j => ?_⟩
      by_cases hj : j = 2
      · simpa only [hj] using hz
      · have h := hCross j hj
        simp only [W, nativeLandingRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
        omega
  have hSep (t : I) (ht : t ∈ S) (u : I) (hu : u ∈ S) (hne : t ≠ u) :
      Disjoint ((B t).cells \ (C t).cells) (C u).cells := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, hDiff⟩ := hPrivate ht hu hne
    have hSub := (hShell u hu).nested hT'.le
    have hyB : x ∈ (B u).cells := fun k => ⟨(hSub k).1.trans (hy k).1, (hy k).2.trans_le (hSub k).2.2⟩
    exact hDiff ((nativeDeliveryCollar_index hT hx.1 j hj).symm.trans
      (nativeDeliveryCollar_index hT hyB j hj))
  have hResult := StraightCorridorShell.ambient_sdiff_finite_cores_connected S B C (fun _ => 2)
    (fun _ => (T : ℤ)) hShell (fun _ _ => hT') hConn hLateral hEnd hSep
  convert hResult using 1
  ext x
  simp only [U, W, C, Set.mem_diff, Set.mem_setOf_eq]
  aesop

end ContinuousRectangleTilings
