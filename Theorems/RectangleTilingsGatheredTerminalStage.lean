import Theorems.RectangleTilingsSparseProtectedPortClosure

/-! A positive gathering movie immediately before a literal terminal cap. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open TypedParticle ParticleRestGaps

/-- Join an actual gathering movie to the fixed terminal cap. The
cap's protected holes retain their original absolute coordinates. -/
theorem exists_gatheredTerminalStage_uniform_threshold {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) →
      ∀ {a G t : ℕ} {base : Finset (Site 2)} {source middle target : Boundary a}
        {holes : Finset (Site 3)} {start : ℤ},
      C ≤ a → M ∣ G → PhaseMatched M middle target →
      PositiveBoundaryStage P base source middle ∅ start G →
      PositiveBoundaryStage P base target (Boundary.empty a) holes (start + (G : ℤ)) t →
      PositiveBoundaryStage P base source (Boundary.empty a) holes start (G + t) := by
  obtain ⟨C, hJoin⟩ := exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a G t base source middle target holes start hSide hG hPhase hGather hCap
  have hFits (p : Site 2) (hp : p ∈ middle.anchors) := (hGather.outputFits p hp).1
  have h := hJoin M hM a middle target start G 0 hSide hFits hG (dvd_zero M) hPhase
  rw [spanningJoin_eq_joinRegion _ _ _ _ _ hFits, Nat.add_zero] at h
  have hStage : PositiveBoundaryStage P base source ((Boundary.empty a).shiftHeight G) holes start (G + t) := by
    simpa only [Finset.empty_union] using hGather.append hCap h
  apply ParticleTransportStages.PositiveBoundaryStage.of_agrees hStage
    ⟨rfl, fun _ _ => rfl⟩
  exact ⟨rfl, fun p hp => by simp [Boundary.empty, Boundary.shiftHeight] at hp⟩

/-- An empty-output terminal stage certifies the charge of its input
directly, even when a positive gather has been included in the stage. -/
theorem positiveTerminalStage_inventory_charge {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {a H : ℕ} (base : Finset (Site 2)) (S : Boundary a) (holes : Finset (Site 3)) (start : ℤ)
    (ha : Nat.ModEq (M : ℕ) a 1) (hStart : start ≡ 0 [ZMOD ((M : ℕ) : ℤ)])
    (hStage : PositiveBoundaryStage P base S (Boundary.empty a) holes start H) :
    Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
      finiteRegionCharge P (tailPrismCells start H base) - finiteRegionCharge P holes := by
  let whole := tailPrismCells start H base
  have hSub : holes ∪ S.prefix start ⊆ whole :=
    Finset.union_subset hStage.extraSubset (S.prefix_subset hStage.inputFits start)
  have hDisj : Disjoint holes (S.prefix start) := by
    simpa only [Boundary.empty_tail, Finset.union_empty] using hStage.extrasDisjoint
  have hTile : finiteRegionCharge P (whole \ (holes ∪ S.prefix start)) = 0 := by
    simpa only [stageRegion, Boundary.empty_tail, Finset.union_empty] using hStage.tile.charge_eq_zero
  have hc := finiteRegionCharge_sdiff_of_subset P whole (holes ∪ S.prefix start) hSub
  rw [hTile, finiteRegionCharge_union P _ _ hDisj] at hc
  have hEq := sub_eq_zero.mp hc.symm
  have hi := bottomPortBoundary_inventory_charge hP M hM S.anchors (SparseDetours.square a) S.height
    start ha hStart S rfl
  rw [hi]
  change finiteRegionCharge P (S.prefix start) = finiteRegionCharge P whole - finiteRegionCharge P holes
  rw [hEq]
  abel

end ContinuousRectangleTilings.ParticleBoundaryStages
