import Theorems.RectangleTilingsParticleRestGaps
import Theorems.RectangleTilingsParticleStageChain
import Theorems.RectangleTilingsTileReplacementStages

/-! Literal identity stages and canonical type changes at joins. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ParticleBoundaryStages

open SparseDetours SparseDetourStages

def Boundary.canonicalize {a : ℕ} (S : Boundary a) (M : ℕ+) : Boundary a :=
  { S with height := fun p => TypedParticle.canonicalHeight M (S.height p : ℤ) }

theorem Boundary.phaseMatched_canonicalize {a : ℕ} (S : Boundary a) (M : ℕ+) :
    PhaseMatched (M : ℕ) S (S.canonicalize M) := by
  refine ⟨rfl, fun p _ => ?_⟩
  apply Int.natCast_modEq_iff.mp
  exact (TypedParticle.canonicalHeight_modEq M (S.height p : ℤ)).symm

theorem Boundary.canonicalize_height_bounds {a : ℕ} (S : Boundary a) (M : ℕ+) (p : Site 2) :
    (M : ℕ) ≤ (S.canonicalize M).height p ∧ (S.canonicalize M).height p < 2 * (M : ℕ) :=
  TypedParticle.canonicalHeight_range M (S.height p : ℤ)

/-- An identity stage retains all literal occupied columns. A periodic
join can then use any congruent positive type representatives. -/
theorem exists_sparseIdentityStage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : HalfOpenLatticeBox 2) (S : Boundary a) (start : ℤ) (H : ℕ),
      StationaryGeometry C base S.anchors (square a) →
      S.Fits base.finsetCells H → M ∣ H →
      PositiveBoundaryStage P base.finsetCells S S ∅ start H := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  refine ⟨C, hC, ?_⟩
  intro M hM a base S start H hG hS hH
  have htile := hfill M hM base S.anchors (square a) hG.baseThick hG.nested hG.thick
    hG.lowerGap hG.upperGap hG.separated start H hH
  refine ⟨hS, hS, by simp, S.prefix_tail_disjoint start H, by simp, ?_⟩
  unfold stageRegion
  rw [Finset.empty_union, S.reserves_of_stationary start H (fun p hp => (hS p hp).1),
    ← ParticleRestGaps.tailPrismCells_sdiff]
  exact htile

end ContinuousRectangleTilings.ParticleBoundaryStages
