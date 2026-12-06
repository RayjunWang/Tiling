import Theorems.RectangleTilingsBoundaryHeightNormalization

/-! Treat a retained stationary square as one literal local transfer. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours RealizedParticleReplacement MultiDenseTransferChain

theorem stationarySquare_positiveStage {P : Finset (Box 3)} (a : ℕ) (p : Site 2)
    (height H : ℕ) (start : ℤ) (hH : height ≤ H) :
    PositiveBoundaryStage P (square a p).finsetCells
      (Boundary.single a p height) (Boundary.single a p height) ∅ start H := by
  let S := Boundary.single a p height
  have hFit : S.Fits (square a p).finsetCells H := by
    intro u hu
    have he : u = p := Finset.mem_singleton.mp hu
    subst u
    exact ⟨hH, Finset.Subset.rfl⟩
  refine ⟨hFit, hFit, Finset.empty_subset _, S.prefix_tail_disjoint start H, by simp, ?_⟩
  unfold stageRegion
  rw [Finset.empty_union, S.reserves_of_stationary start H (fun u hu => (hFit u hu).1),
    Boundary.single_footprints, Finset.sdiff_self]
  exact FiniteRegionTiling.empty P

/-- A singleton waiting column is itself a local transfer. Its box is
the original square, and its input and output types agree literally. -/
def stationarySquareTransfer (P : Finset (Box 3)) (M : ℕ+) (a : ℕ) (p : Site 2)
    (height H : ℕ) (hH : height ≤ H) (hPeriod : (M : ℕ) ∣ H) :
    BoundaryTransfer P M (a := a) (square a p).finsetCells where
  dense := Boundary.single a p height
  sparse := Boundary.single a p height
  duration := H
  period := hPeriod
  gather start := ⟨_, stationarySquare_positiveStage a p height H start hH,
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩⟩
  disperse start := ⟨_, stationarySquare_positiveStage a p height H start hH,
    ⟨rfl, fun _ _ => Nat.ModEq.refl _⟩⟩
  inventory := rfl

/-- Adjoin all old parked columns to an emitted dense family. Each
parked anchor is represented by its own stationary square and type. -/
theorem append_passive_carrier_family {ι : Type*} {a : ℕ} (ha : 0 < a)
    (I : Finset ι) (packet : ι → Boundary a) (passive active : Boundary a)
    (hActive : IsFamilyBoundary I packet active) (hCross : Disjoint passive.footprints active.footprints) :
    IsFamilyBoundary (I.disjSum passive.anchors)
      (Sum.elim packet (fun p => Boundary.single a p (passive.height p))) (passive.append active hCross) := by
  classical
  refine ⟨?_, ?_⟩
  · ext u
    change u ∈ passive.anchors ∪ active.anchors ↔ _
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with hup | hua
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr u, Finset.inr_mem_disjSum.mpr hup, Finset.mem_singleton_self _⟩
      · rw [hActive.anchors] at hua
        obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hua
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · intro hu
      obtain ⟨p | p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      · apply Finset.mem_union_right
        rw [hActive.anchors]
        exact Finset.mem_biUnion.mpr ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      · have he : u = p := Finset.mem_singleton.mp hu
        subst u
        exact Finset.mem_union_left _ (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp u hu
    · have hp' := Finset.inl_mem_disjSum.mp hp
      have hu' : u ∈ active.anchors := hActive.anchors.symm ▸ Finset.mem_biUnion.mpr ⟨p, hp', hu⟩
      have hNo : u ∉ passive.anchors := fun h =>
        Finset.disjoint_left.mp (passive.anchor_disjoint active ha hCross) h hu'
      change (if u ∈ passive.anchors then passive.height u else active.height u) = (packet p).height u
      rw [if_neg hNo]
      exact hActive.height p hp' u hu
    · have he : u = p := Finset.mem_singleton.mp hu
      subst u
      have hp' := Finset.inr_mem_disjSum.mp hp
      change (if p ∈ passive.anchors then passive.height p else active.height p) = passive.height p
      rw [if_pos hp']

end ContinuousRectangleTilings
