import Theorems.RectangleTilingsOrientedScheduledRuns

set_option autoImplicit false
noncomputable section
namespace ContinuousRectangleTilings
theorem scheduledRunReserve_pairwise {ι β : Type*} (I : Finset ι) (ordered : List β)
    (assign : ι → β) (band : β → EventInterval) (normal : ι → Fin 4)
    (A : HalfOpenLatticeBox 4) (B W : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (bottom top expansion clearance : ℕ)
    (geometry : ∀ p, ScheduledRunReserve A (B p) (W p) movie (normal p) bottom top expansion (band (assign p)))
    (hLabel : ∀ p ∈ I, assign p ∈ ordered)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    (hBand : ∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
      (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width + bottom + top ≤ clearance)
    (hRoom : 1 + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hSeparation : (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))) :
    (I : Set ι).PairwiseDisjoint fun p => (W p).finsetCells := by
  intro p hp q hq hne
  let R := geometry p
  let S := geometry q
  have hP := hBand (assign p) (hLabel p hp)
  have hQ := hBand (assign q) (hLabel q hq)
  by_cases he : assign p = assign q
  · have hS : ScheduledRunReserve A (B q) (W q) movie (normal q) bottom top expansion
        (band (assign p)) := he.symm ▸ S
    obtain ⟨j, hj⟩ := R.projected_separated_sameBand hS (hPos p hp) (hPos q hq) hP.2.2 hRoom
      (hSeparation hp hq hne)
    have h : (W p).SeparatedBy (W q) (1 : ℤ) := ⟨movie.succAbove j, hj⟩
    exact h.disjoint_finsetCells (by decide)
  · have h : (W p).SeparatedBy (W q) (0 : ℤ) := by
      refine ⟨movie, ?_⟩
      rcases distinct_movieBand_order ordered band hOrder (hLabel p hp) (hLabel q hq) he with h | h
      · have hj := runBands_ordered A movie bottom top _ _ hP.2.1 hQ.1 h hP.1 hQ.2.1
        exact Or.inl (by simpa only [add_zero] using R.in_band.2.trans (hj.le.trans S.in_band.1))
      · have hj := runBands_ordered A movie bottom top _ _ hQ.2.1 hP.1 h hQ.1 hP.2.1
        exact Or.inr (by simpa only [add_zero] using S.in_band.2.trans (hj.le.trans R.in_band.1))
    exact h.disjoint_finsetCells le_rfl



theorem orientedScheduledRunPacket_pairwise {ι β : Type*} (I : Finset ι) (ordered : List β)
    (assign : ι → β) (band : β → EventInterval) (normal : ι → Fin 4)
    {P : Finset (Box 4)} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M bottom top expansion a K clearance : ℕ)
    (forward : ι → Bool)
    (packet : ∀ p, OrientedScheduledRunPacket P A (B p) movie (normal p) M bottom top expansion a K (band (assign p)) (forward p))
    (hLabel : ∀ p ∈ I, assign p ∈ ordered)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    (hBand : ∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
      (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width + bottom + top ≤ clearance)
    (hRoom : 1 + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hSeparation : (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))) :
    (I : Set ι).PairwiseDisjoint fun p => (packet p).reserve.finsetCells := by

  exact scheduledRunReserve_pairwise I ordered assign band normal A B (fun p => (packet p).reserve) movie
    bottom top expansion clearance (fun p => (packet p).geometry)
    hLabel hOrder hBand hRoom hPos hSeparation

end ContinuousRectangleTilings
