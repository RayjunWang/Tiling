import Theorems.RectangleTilingsNativeTrackEnclosure
import Theorems.RectangleTilingsLocalCohortOutlet

/-! The exact finite grid of an exceptional native node and its staggered tracks. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton

def StackedPhysicalExit.trackBox {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (q : Site 3) (j : Fin 3) :
    Fin 4 → HalfOpenLatticeBox 3 :=
  ![E.outerLink, placedGridRoom T E.site, placedGridBend T E.site q j (s j) false, placedGridRoom T q]

theorem StackedPhysicalExit.trackBox_cover {T minSpan extra : ℕ}
    {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ} {s : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L s axis) (q : Site 3) (j : Fin 3) :
    Finset.univ.biUnion (fun k => (E.trackBox q j k).finsetCells) = E.bentTrackCells q j := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, StackedPhysicalExit.bentTrackCells, Finset.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl (Or.inl (Or.inl hk))
    · exact Or.inl (Or.inl (Or.inr hk))
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk
  · rintro (((hx | hx) | hx) | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩

/-- Critical levels of the actual local chart. Only these endpoints are
needed for the finite decomposition, independent of the track lengths. -/
def bentTrackChartLevels {I : Type} [Fintype I] (A : HalfOpenLatticeBox 3)
    (B : I → HalfOpenLatticeBox 3) (j : Fin 3) : Finset ℤ :=
  insert (A.lower j) (insert (A.upper j)
    (Finset.univ.biUnion (fun k => {(B k).lower j, (B k).upper j})))

theorem bentTrackChartLevels_card {I : Type} [Fintype I] (A : HalfOpenLatticeBox 3)
    (B : I → HalfOpenLatticeBox 3) (j : Fin 3) :
    (bentTrackChartLevels A B j).card ≤ 2 + 2 * Fintype.card I := by
  classical
  let S := Finset.univ.biUnion (fun k : I => {(B k).lower j, (B k).upper j})
  have hs : S.card ≤ 2 * Fintype.card I := calc
    _ ≤ ∑ k : I, ({(B k).lower j, (B k).upper j} : Finset ℤ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, 2 := Finset.sum_le_sum (fun _ _ => Finset.card_insert_le _ _)
    _ = _ := by simp [Nat.mul_comm]
  have hu := Finset.card_insert_le (A.upper j) S
  have hl := Finset.card_insert_le (A.lower j) (insert (A.upper j) S)
  change (insert (A.lower j) (insert (A.upper j) S)).card ≤ _
  omega

def nativeBentChartBoxes {I : Type} {T minSpan extra : ℕ} (mode : OpenCornerExteriorMode)
    (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3) :
    (Fin 3 ⊕ (I × Fin 4)) → HalfOpenLatticeBox 3 :=
  Sum.elim (mode.obstacleBoxes (openCornerAnchor F s) s f L)
    (fun (p : I × Fin 4) => (E p.1).trackBox (far p.1) (openCornerTurnAxis (axis p.1)) p.2)

theorem nativeBentChart_remove_exact {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (A : HalfOpenLatticeBox 3) :
    (cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far) : Set (Site 3)) =
      A.cells \ ((mode.nativeObstacle (openCornerAnchor F s) s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))}) := by
  classical
  ext x
  simp only [cohortCommonExterior, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
    true_and, HalfOpenLatticeBox.mem_finsetCells_iff, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | inl v =>
      exact Or.inl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
        ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mpr hp⟩)
    | inr p =>
      refine Or.inr ⟨p.1, ?_⟩
      rw [← (E p.1).trackBox_cover]
      exact Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_univ _,
        ((E p.1).trackBox (far p.1) (openCornerTurnAxis (axis p.1)) p.2 |>.mem_finsetCells_iff x).mpr hp⟩
  · rintro (hn | ⟨t, ht⟩)
    · obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hn
      exact ⟨Sum.inl v, ((mode.obstacleBoxes (openCornerAnchor F s) s f L v).mem_finsetCells_iff x).mp hv⟩
    · rw [← (E t).trackBox_cover] at ht
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
      exact ⟨Sum.inr (t, v), ((E t).trackBox (far t) (openCornerTurnAxis (axis t)) v |>.mem_finsetCells_iff x).mp hv⟩

/-- The entire oriented far z-layer is free in the actual chart with
bent tracks, since the tracks keep their original vertical apertures. -/
theorem nativeBentChart_farLayer {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (lo hi : Site 3) (hL : ∀ j, f j ≤ L j)
    (hA : ∀ t, axis t ≠ 2) (hFar : ∀ t j, j ≠ openCornerTurnAxis (axis t) → far t j = (E t).site j)
    (hHi : (L 2 : ℤ) + 1 ≤ hi 2) :
    let anchor := openCornerAnchor F s
    let A := openCornerBox anchor s lo hi
    let U := cohortCommonExterior A Finset.univ (nativeBentChartBoxes mode F f L s axis E far)
    ∀ x ∈ A.finsetCells, (if s 2 then x 2 = A.lower 2 else x 2 + 1 = A.upper 2) → x ∈ U := by
  intro a A U x hx hFace
  change x ∈ (U : Set (Site 3))
  rw [show (U : Set (Site 3)) = _ from nativeBentChart_remove_exact mode F f L s axis E far A]
  have hcut : openCornerCoordinate a s x 2 = hi 2 - 1 := by
    cases hs : s 2 <;> simp [A, openCornerBox, openCornerCoordinate, hs] at hFace ⊢ <;> omega
  have hxA : x ∈ A.cells := (A.mem_finsetCells_iff x).mp hx
  refine ⟨hxA, ?_⟩
  rintro (hxN | ⟨t, ht⟩)
  · have h := localOpenCornerExitExterior_farFace mode a s f L T 1 lo hi ∅
      (fun _ _ => 0) hL (by decide) hHi (by simp) (by simp) hxA hcut
    exact h.2 (Or.inl hxN)
  · have hj := (openCornerTurnAxis_ne_vertical (axis t)).symm
    have hv := (E t).bentTrackCells_verticalBand (far t) (openCornerTurnAxis (axis t))
      (hA t).symm hj (hFar t 2 hj) ht
    have hk : ((E t).offset 2 : ℤ) + 3 * (T : ℤ) ≤ (f 2 : ℤ) := by
      exact_mod_cast (E t).transverse 2 (hA t).symm
    have hl : (f 2 : ℤ) ≤ L 2 := Int.ofNat_le.mpr (hL 2)
    have hh : ((E t).offset 2 : ℤ) + 3 * (T : ℤ) ≤ openCornerCoordinate a s x 2 := by
      rw [hcut]
      omega
    exact (not_lt_of_ge hh) hv.2

/-- Actual exact disjoint cell chart from the local endpoint levels and
the physical prismatic detours. All indexing bounds depend only on the
at most two native exits. -/
theorem exists_nativeBentTrack_fatChart {I : Type} [Fintype I] {T minSpan extra : ℕ}
    (mode : OpenCornerExteriorMode) (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : I → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra F f L s (axis t)) (far : I → Site 3)
    (lo hi : Site 3) (fat : ℕ) (hCount : Fintype.card I ≤ 2)
    (hA : ∀ t, axis t ≠ 2) (hFar : ∀ t j, j ≠ openCornerTurnAxis (axis t) → far t j = (E t).site j)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0) (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let box := nativeBentChartBoxes mode F f L s axis E far
    let levels := bentTrackChartLevels A box
    let U := cohortCommonExterior A Finset.univ box
    (∀ j x y, x ∈ levels j → y ∈ levels j → x < y → (fat : ℤ) ≤ y - x) →
    RegionPathConnected WireGridAdjacent (A.cells \
      ((mode.nativeObstacle a s f L : Set (Site 3)) ∪
        {x | ∃ t, x ∈ (E t).bentTrackCells (far t) (openCornerTurnAxis (axis t))})) →
    ∃ A₀ : ExteriorFatChart fat U, A₀.count ≤ (24 * 24) ^ 3 := by
  intro a A box levels U hGap hConn
  have hc : Fintype.card (Fin 3 ⊕ (I × Fin 4)) ≤ 11 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have hN (j : Fin 3) : (levels j).card ≤ 24 := by
    have h := bentTrackChartLevels_card A box j
    change (levels j).card ≤ _ at h
    omega
  have hLevels (j : Fin 3) : A.lower j ∈ levels j ∧ A.upper j ∈ levels j := by
    simp [levels, bentTrackChartLevels]
  have hObs (t : Fin 3 ⊕ (I × Fin 4)) (_ : t ∈ Finset.univ) (j : Fin 3) :
      (box t).lower j ∈ levels j ∧ (box t).upper j ∈ levels j := by
    have h₁ : (box t).lower j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    have h₂ : (box t).upper j ∈ Finset.univ.biUnion (fun k => {(box k).lower j, (box k).upper j}) :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h₁),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h₂)⟩
  have hC : RegionPathConnected WireGridAdjacent (U : Set (Site 3)) := by
    rw [show (U : Set (Site 3)) = _ from nativeBentChart_remove_exact mode F f L s axis E far A]
    exact hConn
  let x : Site 3 := fun j => if s j then a j - hi j else a j + hi j - 1
  have hXi (j : Fin 3) : openCornerCoordinate a s x j = hi j - 1 := by
    cases hs : s j <;> simp [x, openCornerCoordinate, hs]
    all_goals omega
  have hX : x ∈ A.finsetCells := by
    apply (mem_openCornerBox a s lo hi x).mpr
    intro j
    rw [hXi]
    have h₁ := hLo j
    have h₂ := hHi j
    have h₃ : (0 : ℤ) ≤ openCornerReach f L j := Int.natCast_nonneg _
    omega
  have hEnd : if s 2 then x 2 = A.lower 2 else x 2 + 1 = A.upper 2 := by
    cases hs : s 2 <;> simp [x, A, openCornerBox, hs]
  have hLast : (L 2 : ℤ) + 1 ≤ hi 2 := by simpa [openCornerReach] using hHi 2
  have hNE : U.Nonempty := ⟨x, nativeBentChart_farLayer mode F f L s axis E far lo hi hL hA hFar hLast x hX hEnd⟩
  obtain ⟨n, cell, root, hBound, hCover, hDisj, hWidths, hPaths⟩ :=
    exists_fatCohortCommonExterior_grid levels A Finset.univ box 24 fat hN hLevels hObs hGap hC hNE
  exact ⟨⟨n, cell, root, hCover, hDisj, hWidths, hPaths⟩, hBound⟩

end ContinuousRectangleTilings
