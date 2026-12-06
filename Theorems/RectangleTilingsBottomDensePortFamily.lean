import Theorems.RectangleTilingsGatheredPortClosure
import Theorems.RectangleTilingsTerminalDensePackets

/-! The initial positive stage exposes the literal family of dense arrays. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

/-- Emit all physical bottom holes at once. The recorded boundary is
exactly the union of the carrier macro boundaries, with the original
hole depth on each anchor. The positive height has a uniform bound. -/
theorem TwoAxisCondition.exists_bottomDensePortStage_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (a : ℕ) (ha : 0 < a) (start : ℤ)
      (upper margin : ℕ), C ≤ margin → Nat.ModEq (M : ℕ) a 1 →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      BottomPortClearance C B T F →
      (∀ p ∈ T, depth p ≤ upper) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, 0 < n ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      ∃ (H : ℕ) (sizes : ι → Box 2) (S : Boundary a),
        let holes := bottomPortHoles T F depth start
        let packet p := Boundary.macro (F p).lower a ha (sizes p) (depth p)
        (M : ℕ) ∣ H ∧ C ≤ H ∧ upper + margin ≤ H ∧ H < upper + margin + (M : ℕ) ∧
        (∀ p ∈ T, F p = macroGridBox (F p).lower a (sizes p)) ∧
        S.anchors = T.biUnion (fun p => (packet p).anchors) ∧
        (∀ p ∈ T, ∀ x ∈ (packet p).anchors, S.height x = depth p) ∧
        S.prefix start = holes ∧
        PositiveBoundaryStage P B.finsetCells (Boundary.empty a) S holes start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
          finiteRegionCharge P holes := by
  classical
  obtain ⟨C, hC, hFill⟩ := hP.exists_bottomPortEmission_threshold_three M (fun R hR => hM R hR 0)
  refine ⟨C, hC, ?_⟩
  intro ι B T F depth a ha start upper margin hMargin hPhase hStart hClear hDepth hGrid
  have hf (p : ↥T) := exists_macroGridBox_eq_of_widths (F p.val) a (hGrid p.val p.property)
  choose grid hgrid using hf
  let sizes (p : ι) : Box 2 := if hp : p ∈ T then grid ⟨p, hp⟩ else fun _ => 1
  have hs (p : ι) (hp : p ∈ T) : F p = macroGridBox (F p).lower a (sizes p) := by
    simpa only [sizes, dif_pos hp] using hgrid ⟨p, hp⟩
  let packet (p : ι) := Boundary.macro (F p).lower a ha (sizes p) (depth p)
  have hFoot (p : ι) (hp : p ∈ T) : (packet p).footprints = (F p).finsetCells := by
    dsimp only [packet]
    rw [Boundary.macro_footprints, ← congrArg HalfOpenLatticeBox.finsetCells (hs p hp)]
  have hd : (T : Set ι).PairwiseDisjoint (fun p => (packet p).footprints) := by
    intro p hp q hq hne
    change Disjoint (packet p).footprints (packet q).footprints
    rw [hFoot p hp, hFoot q hq]
    exact hClear.pairwiseDisjoint hp hq hne
  obtain ⟨H, hH, hLo, hHi, _⟩ := exists_bottomPortEmissionHeight T depth M upper margin M.pos hDepth
  have hHeights (p : ι) (hp : p ∈ T) : depth p ≤ H := (hDepth p hp).trans (by omega)
  obtain ⟨S, hAnchors, hSFoot, hType, hPre, hTail, _⟩ :=
    MultiDenseContextMovies.exists_boundary_family a ha T packet hd
  have hSHeight (p : ι) (hp : p ∈ T) (x : Site 2) (hx : x ∈ (packet p).anchors) :
      S.height x = depth p := hType p hp x hx
  have hPref : S.prefix start = bottomPortHoles T F depth start := by
    rw [hPre start]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [(packet p).prefix_constant start (depth p) (fun _ _ => rfl), hFoot p hp]
  have hTails : S.tail start H = bottomPortTails T F depth start H := by
    rw [hTail start H]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [(packet p).tail_constant start H (depth p) (fun _ _ => rfl), hFoot p hp]
  have hFits : S.Fits B.finsetCells H := by
    apply S.fits_of_footprints
    · rw [hSFoot]
      intro u hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hFoot p hp] at hu
      exact (hClear.nested p hp).finsetCells_subset hu
    · intro x hx
      rw [hAnchors] at hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      rw [hSHeight p hp x hx]
      exact hHeights p hp
  obtain ⟨hDisj, hTile, _⟩ := hFill B T F depth start H hClear hHeights hH
  have hStage := bottomEmission_positiveBoundaryStage B.finsetCells S
    (bottomPortHoles T F depth start) start hFits (hPref ▸ S.prefix_subset hFits start)
    (hTails.symm ▸ hDisj)
    (by simpa only [stageRegion, Boundary.empty_prefix, Finset.empty_union, hTails] using hTile)
  exact ⟨H, sizes, S, hH, by omega, hLo, hHi, hs, hAnchors, hSHeight, hPref, hStage,
    bottomPortBoundary_inventory_charge hP M hM T F depth start hPhase hStart S hPref⟩

end ContinuousRectangleTilings
