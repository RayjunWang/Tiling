import Theorems.RectangleTilingsParticleStageChain

/-!
# Closing a protected stage schedule

The lower movie and terminal cap join through phase-matched prefixes and
tails. The only remaining holes are the actual protected port regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

/-- The terminal stage may have its prescribed nonperiodic height.
Its positive join uses the preceding period-aligned height. -/
theorem exists_finalize_boundarySchedule_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ) (H capHeight : ℕ)
        (S T : Boundary a) (lowerHoles topHoles : Finset (Site 3)),
      C ≤ a → M ∣ H → PhaseMatched M S T →
      PositiveBoundaryStage P base (Boundary.empty a) S lowerHoles start H →
      PositiveBoundaryStage P base T (Boundary.empty a) topHoles (start + (H : ℤ)) capHeight →
      FiniteRegionTiling P (tailPrismCells start (H + capHeight) base \ (lowerHoles ∪ topHoles)) := by
  obtain ⟨C, hfill⟩ := ParticleRestGaps.exists_positive_spanning_join_uniform_threshold hP
  refine ⟨C, ?_⟩
  intro M hM a base start H capHeight S T lowerHoles topHoles ha hH hphase hLower hTop
  have hbefore (p : Site 2) (hp : p ∈ S.anchors) := (hLower.outputFits p hp).1
  have hj := hfill M hM a S T start H 0 ha hbefore hH (dvd_zero M) hphase
  rw [ParticleRestGaps.spanningJoin_eq_joinRegion _ _ _ _ _ hbefore, Nat.add_zero] at hj
  have h := (hLower.append hTop hj).tile
  simpa [stageRegion, Boundary.prefix, Boundary.empty, Boundary.tail, Boundary.shiftHeight] using h

/-- The prescribed residual charge condition gives the terminal input
charge from the charges already emitted by lower ports. -/
theorem emitted_charge_eq_terminal_charge {P : Finset (Box 3)}
    (whole bottom side top : Finset (Site 3))
    (hinside : (bottom ∪ side) ∪ top ⊆ whole)
    (hd₁ : Disjoint bottom side) (hd₂ : Disjoint (bottom ∪ side) top)
    (hzero : finiteRegionCharge P (whole \ ((bottom ∪ side) ∪ top)) = 0) :
    finiteRegionCharge P bottom + finiteRegionCharge P side =
      finiteRegionCharge P whole - finiteRegionCharge P top := by
  let holes := (bottom ∪ side) ∪ top
  have hdis : Disjoint (whole \ holes) holes := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 hv
  have hu : (whole \ holes) ∪ holes = whole := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : u ∈ holes
    · simp [h, hinside h]
    · simp [h]
  have hq := finiteRegionCharge_union P (whole \ holes) holes hdis
  rw [hu] at hq
  change finiteRegionCharge P _ = finiteRegionCharge P (whole \ ((bottom ∪ side) ∪ top)) +
    finiteRegionCharge P ((bottom ∪ side) ∪ top) at hq
  rw [hq, hzero, zero_add, finiteRegionCharge_union P (bottom ∪ side) top hd₂,
    finiteRegionCharge_union P bottom side hd₁, add_sub_cancel_right]

end ContinuousRectangleTilings.ParticleBoundaryStages
