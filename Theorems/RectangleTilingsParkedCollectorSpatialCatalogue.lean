import Theorems.RectangleTilingsFixedParkingCollectorGeometry

/-! The spatial part of the original collector catalogue comes from actual
parking choices. Its readback permits different movie widths and timestamps,
and preserves original sum tags when machine and outside sources are joined. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section
namespace ContinuousRectangleTilings
open scoped Classical

structure CollectorSpatialCatalogue {ι κ : Type} (M : ℕ+) (movie : Fin 4) (A : HalfOpenLatticeBox 3)
    (I : Finset ι) (clip : ι → PeriodicMovieClip M movie) (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (cutoff minimum pad rawBound oldBound guard : ℕ) : Prop where
  nested : ∀ p ∈ I, (clip p).footprint.IsNestedIn A
  normal_positive : ∀ p ∈ I, (clip p).footprint.lower (clip p).normal < (clip p).footprint.upper (clip p).normal
  short_widths : ∀ p ∈ I, ∀ j ≠ (clip p).normal,
    ((max cutoff minimum : ℕ) : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
      (clip p).footprint.upper j - (clip p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ)
  short_walls : ∀ p ∈ I, ∀ j ≠ (clip p).normal,
    (guard : ℤ) ≤ (clip p).footprint.lower j - A.lower j ∧
      (guard : ℤ) ≤ A.upper j - (clip p).footprint.upper j
  normal_walls : ∀ p ∈ I,
    ((clip p).footprint.lower (clip p).normal = A.lower (clip p).normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (clip p).footprint.lower (clip p).normal - A.lower (clip p).normal) ∧
    ((clip p).footprint.upper (clip p).normal = A.upper (clip p).normal ∨
      ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (clip p).normal - (clip p).footprint.upper (clip p).normal)
  far : ∀ p ∈ I,
    (guard : ℤ) ≤ (clip p).footprint.lower (clip p).normal - A.lower (clip p).normal ∨
      (guard : ℤ) ≤ A.upper (clip p).normal - (clip p).footprint.upper (clip p).normal
  pair : (I : Set ι).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (guard : ℤ)
  physical : ∀ p ∈ I, ∀ q ∈ J, (clip p).footprint.SeparatedBy (obstacle q) (guard : ℤ)

theorem FixedRunParking.collector_spatialCatalogue
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}
    (R : FixedRunParking M movie A I source J obstacle gap margin)
    (cutoff minimum pad rawBound oldBound guard : ℕ) (hGap : guard ≤ gap) (hMargin : guard ≤ margin)
    (hPositive : ∀ p ∈ I, (source p).footprint.lower (source p).normal < (source p).footprint.upper (source p).normal)
    (hWidths : ∀ p ∈ I, ∀ j ≠ (source p).normal,
      ((max cutoff minimum : ℕ) : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ ((min rawBound oldBound : ℕ) : ℤ))
    (hWalls : ∀ p ∈ I,
      ((source p).footprint.lower (source p).normal = A.lower (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ (source p).footprint.lower (source p).normal - A.lower (source p).normal) ∧
      ((source p).footprint.upper (source p).normal = A.upper (source p).normal ∨
        ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) ≤ A.upper (source p).normal - (source p).footprint.upper (source p).normal))
    (hFar : ∀ p ∈ I,
      (guard : ℤ) ≤ (R.parked p).footprint.lower (R.parked p).normal - A.lower (R.parked p).normal ∨
      (guard : ℤ) ≤ A.upper (R.parked p).normal - (R.parked p).footprint.upper (R.parked p).normal) :
    CollectorSpatialCatalogue M movie A I R.parked J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨R.nested, R.parked_normal_positive hPositive, ?_, R.parked_short_walls guard hMargin,
    R.parked_early_normal_walls _ hWalls, hFar, R.parked_pair_guard guard hGap, R.parked_obstacle_guard guard hGap⟩
  intro p hp j hj
  rw [R.parked_width]
  exact hWidths p hp j hj

theorem CollectorSpatialCatalogue.congr_clips
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {source clip : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {cutoff minimum pad rawBound oldBound guard : ℕ}
    (G : CollectorSpatialCatalogue M movie A I source J obstacle cutoff minimum pad rawBound oldBound guard)
    (hFoot : ∀ p ∈ I, (clip p).footprint = (source p).footprint)
    (hNormal : ∀ p ∈ I, (clip p).normal = (source p).normal) :
    CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hFoot p hp]
    exact G.nested p hp
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.normal_positive p hp
  · intro p hp j hj
    rw [hNormal p hp] at hj
    rw [hFoot p hp]
    exact G.short_widths p hp j hj
  · intro p hp j hj
    rw [hNormal p hp] at hj
    rw [hFoot p hp]
    exact G.short_walls p hp j hj
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.normal_walls p hp
  · intro p hp
    rw [hFoot p hp, hNormal p hp]
    exact G.far p hp
  · intro p hp q hq hne
    rw [hFoot p hp, hFoot q hq]
    exact G.pair hp hq hne
  · intro p hp q hq
    rw [hFoot p hp]
    exact G.physical p hp q hq

theorem CollectorSpatialCatalogue.disjSum
    {ι β κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {left : ι → PeriodicMovieClip M movie} {K : Finset β} {right : β → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {cutoff minimum pad rawBound oldBound guard : ℕ}
    (L : CollectorSpatialCatalogue M movie A I left J obstacle cutoff minimum pad rawBound oldBound guard)
    (R : CollectorSpatialCatalogue M movie A K right J obstacle cutoff minimum pad rawBound oldBound guard)
    (hCross : ∀ p ∈ I, ∀ q ∈ K, (left p).footprint.SeparatedBy (right q).footprint (guard : ℤ)) :
    CollectorSpatialCatalogue M movie A (I.disjSum K) (Sum.elim left right) J obstacle cutoff minimum pad rawBound oldBound guard := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | q) hp
    · exact L.nested p (Finset.inl_mem_disjSum.mp hp)
    · exact R.nested q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.normal_positive p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_positive q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp j hj
    · exact L.short_widths p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_widths q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp j hj
    · exact L.short_walls p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.short_walls q (Finset.inr_mem_disjSum.mp hp) j hj
  · rintro (p | q) hp
    · exact L.normal_walls p (Finset.inl_mem_disjSum.mp hp)
    · exact R.normal_walls q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | q) hp
    · exact L.far p (Finset.inl_mem_disjSum.mp hp)
    · exact R.far q (Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp (q | q) hq hne
    · exact L.pair (Finset.inl_mem_disjSum.mp hp) (Finset.inl_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inl h))
    · exact hCross p (Finset.inl_mem_disjSum.mp hp) q (Finset.inr_mem_disjSum.mp hq)
    · exact (hCross q (Finset.inl_mem_disjSum.mp hq) p (Finset.inr_mem_disjSum.mp hp)).symm
    · exact R.pair (Finset.inr_mem_disjSum.mp hp) (Finset.inr_mem_disjSum.mp hq) (fun h => hne (congrArg Sum.inr h))
  · rintro (p | q) hp j hj
    · exact L.physical p (Finset.inl_mem_disjSum.mp hp) j hj
    · exact R.physical q (Finset.inr_mem_disjSum.mp hp) j hj

end ContinuousRectangleTilings
