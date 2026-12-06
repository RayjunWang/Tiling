import Theorems.RectangleTilingsSelectedWrapperPhaseSlices

/-! The connected central bulk removes native source pieces and keeps the common private scaffold available. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.PrivateWrapper

open TerminalEscapes SparseDetours RodTerminalEscapes PrivateColumnPlacement

variable {κ ι : Type} [Fintype κ]
  {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
  {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
  {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {N K M width a gap margin length : ℕ}
  {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
  (S : SelectedPlacement J T R normal own start height B lower upper phase N K M width a gap margin length q y level spineY)

theorem native_union_slice (z : ℤ) :
    {p | liftSite z p ∈ Finset.univ.biUnion (localArena a T q y start height)} =
      {p | ∃ i ∈ activeNative start height z, p ∈ cells a (T i) (q i) (y i)} := by
  classical
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, localArena, mem_tailPrismCells,
    activeNative, Finset.mem_filter, liftSite, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨i, hl, hu, hp⟩
    exact ⟨i, ⟨hl, hu⟩, hp⟩
  · rintro ⟨i, ⟨hl, hu⟩, hp⟩
    exact ⟨i, hl, hu, hp⟩

include S

theorem SelectedPlacement.native_slices_connected
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j) :
    ∀ z, RegionPathConnected LatticeUnitAdjacent
      (B.cells \ {p | liftSite z p ∈ Finset.univ.biUnion (localArena a T q y start height)}) := by
  let D : ℤ := (lookupWidth N (N + K) M width a gap : ℤ) + margin
  let Rnear : ℤ := reach N M a a gap
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hR : 0 ≤ Rnear := reach_nonneg _ _ _ _ _ S.periodPositive
  have hRad : radius N K M width a gap margin = D + Rnear := rfl
  have hMargin' : (0 : ℤ) < margin := Int.natCast_pos.mpr hMargin
  intro z
  rw [native_union_slice]
  apply separated_escapes_exterior_connected (activeNative start height z) a ha B T q y D Rnear
    hD hR
    (fun i _ => S.sourceInside i) (fun i _ => S.sourceFat i)
  · intro i _ j
    have hh := S.native.columns i (Finset.mem_univ _) j
    exact ⟨by omega, by omega⟩
  · intro i _
    exact S.native.escape.inside i (Finset.mem_univ _) 1 1
  · intro i _ j
    exact (S.native.columns i (Finset.mem_univ _) j).2.2.1
  · intro i _
    exact S.native.escape.near i (Finset.mem_univ _)
  · intro i _ j
    have hw := S.sourceWidth i j
    have hl := hLateral j
    rw [hRad] at hl
    omega
  · intro i hi k hk hik
    have hzi := (Finset.mem_filter.mp hi).2
    have hzk := (Finset.mem_filter.mp hk).2
    have hP : (tailPrismBox (start i) (height i) (T i)).SeparatedBy
        (tailPrismBox (start k) (height k) (T k)) (2 * (D + Rnear) + 1) := by
      obtain ⟨axis, hs | hs⟩ := S.sourceSeparation hik
      · exact ⟨axis, Or.inl (by rw [hRad] at hs; omega)⟩
      · exact ⟨axis, Or.inr (by rw [hRad] at hs; omega)⟩
    simpa only [HalfOpenLatticeBox.SeparatedBy, add_assoc] using
      tailPrismBox_projected_separation (T i) (T k) (start i) (start k) (height i) (height k)
        (2 * (D + Rnear) + 1) z (by omega) hzi hzk hP

theorem SelectedPlacement.native_movie_geometry
    (ha : 0 < a) (hMargin : 0 < margin) (hGap : 1 ≤ gap)
    (hLateral : ∀ j, (width : ℤ) + 2 * radius N K M width a gap margin < B.upper j - B.lower j)
    (hBackboneRoom : ∀ j, 2 * reach (N + 1) 1 (selectedHullBound N K M width a gap margin) 1 0 + 1 ≤ B.upper j - B.lower j)
    (movieStart : ℤ) (movieHeight : ℕ) (hHeight : 0 < movieHeight) :
    RegionPathConnected LatticeUnitAdjacent
      ((tailPrismBox movieStart movieHeight B).cells \
        (Finset.univ.biUnion (localArena a T q y start height) : Set (Site 3))) ∧
      ((tailPrismBox movieStart movieHeight B).finsetCells \
        Finset.univ.biUnion (localArena a T q y start height)).Nonempty := by
  classical
  have hOrd (i : κ) (j : Fin 2) := (S.sourceInside i j).2.1
  have haBound : a ≤ selectedHullBound N K M width a gap margin := by dsimp [selectedHullBound]; omega
  obtain ⟨backbone, hb, hFree⟩ := exists_normal_backbone a N (selectedHullBound N K M width a gap margin)
    B T q y start height level length (leftEdge B margin) (rightEdge B margin) spineY S.nativeCount haBound
    (fun i => S.hull_width_bound i 1) hOrd S.sourceX hBackboneRoom
  have hNativeFree (z : ℤ) : liftSite z backbone ∉ Finset.univ.biUnion (localArena a T q y start height) := by
    intro hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact hFree z (local_subset_arena a T q y start height level length (leftEdge B margin) (rightEdge B margin)
      spineY hOrd S.sourceX i hi)
  exact ⟨movie_exterior_connected_of_slices B movieStart movieHeight hHeight _
    (fun z _ _ => S.native_slices_connected ha hMargin hGap hLateral z) backbone hb (fun z _ _ => hNativeFree z),
    movie_exterior_nonempty_of_backbone B movieStart movieHeight hHeight _ backbone hb (hNativeFree movieStart)⟩

end ContinuousRectangleTilings.PrivateWrapper
