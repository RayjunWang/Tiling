import Theorems.RectangleTilingsScheduledRunReserves
import Theorems.RectangleTilingsRefineStageReserves

/-! Allocate and restore every scheduled literal long-run reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings

structure ScheduledRunPacket (P : Finset (Box 4)) (A B : HalfOpenLatticeBox 4)
    (movie normal : Fin 4) (M bottom top expansion minSide maxPorts : ℕ) (band : EventInterval) where
  reserve : HalfOpenLatticeBox 4
  count : ℕ
  port : Fin count → HalfOpenLatticeBox 4
  geometry : ScheduledRunReserve A B reserve movie normal bottom top expansion band
  periodic_base : ∀ j ≠ movie, (M : ℤ) ∣ reserve.upper j - reserve.lower j
  count_le : count ≤ maxPorts
  port_geometry : ∀ p, (port p).lower normal = B.lower normal ∧ (port p).upper normal = B.upper normal ∧
    (if B.upper movie = A.upper movie then (port p).lower movie = reserve.lower movie
      else (port p).upper movie = reserve.upper movie) ∧
    ∀ j ≠ normal, (minSide : ℤ) ≤ (port p).upper j - (port p).lower j
  port_disjoint : Pairwise fun p q => Disjoint (port p).finsetCells (port q).finsetCells
  avoids_hole : Disjoint B.finsetCells ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)
  footprint : B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells) ⊆
    reserve.finsetCells
  positive : FiniteRegionTiling P (reserve.finsetCells \
    (B.finsetCells ∪ ((Finset.univ : Finset (Fin count)).biUnion fun p => (port p).finsetCells)))

def ScheduledRunPacket.ports {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
    {M bottom top expansion minSide maxPorts : ℕ} {band : EventInterval}
    (R : ScheduledRunPacket P A B movie normal M bottom top expansion minSide maxPorts band) :
    Finset (Site 4) := (Finset.univ : Finset (Fin R.count)).biUnion fun p => (R.port p).finsetCells

/-- The checked per-axis wrapper supplies both the literal cells and
the geometry used by every adjacent cap or band. -/
theorem TwoAxisCondition.exists_scheduledRunPacket {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
      Nonempty (ScheduledRunPacket P A B movie normal M bottom top (bound + 2 * basePadding + M) a K band) := by
  obtain ⟨D, hD, original⟩ := hP.exists_scheduled_directionalRunWrapper_four movie normal hne
  refine ⟨D, hD, ?_⟩
  intro M hM hThreshold
  obtain ⟨minimum, padding, a, K, hMin, ha, build⟩ := original M hM hThreshold
  refine ⟨minimum, padding, a, K, hMin, ha, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hB hWide bottom top band hStart hEnd hLo hHi
  obtain ⟨W, r, port, hA, hIn, hL, hU, hNL, hNU, hPeriod, hWidth, hR, hPort, hSep, hDisj, hSub, hTile⟩ :=
    build basePadding margin bound clearance hPad hClear A B hB hWide bottom top band hStart hEnd hLo hHi
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
  rw [← hL, ← hU] at hBand
  refine ⟨⟨W, r, port, ⟨hA, hIn, ⟨hL, hU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩, hPeriod, hR, ?_,
    hSep, hDisj, hSub, hTile⟩⟩
  intro p
  simpa only [hL, hU] using hPort p

/-- An ordered list of bands orders every two distinct assigned bands. -/
theorem distinct_movieBand_order {α : Type*} (ordered : List α) (band : α → EventInterval)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    {C D : α} (hC : C ∈ ordered) (hD : D ∈ ordered) (hne : C ≠ D) :
    (band C).upper < (band D).lower ∨ (band D).upper < (band C).lower := by
  obtain ⟨j, hj, hjC⟩ := List.getElem_of_mem hC
  obtain ⟨k, hk, hkD⟩ := List.getElem_of_mem hD
  have hJK : j ≠ k := by
    intro he
    subst k
    exact hne (hjC.symm.trans hkD)
  rcases lt_or_gt_of_ne hJK with h | h
  · exact Or.inl (by simpa only [hjC, hkD] using List.pairwise_iff_getElem.mp hOrder j k hj hk h)
  · exact Or.inr (by simpa only [hjC, hkD] using List.pairwise_iff_getElem.mp hOrder k j hk hj h)

/-- Every wrapper is disjoint from all other wrappers. With a shared
band this uses the original transverse separation. With different
bands the literal cap-extended windows are disjoint. -/
theorem scheduledRunPacket_pairwise {ι β : Type*} (I : Finset ι) (ordered : List β)
    (assign : ι → β) (band : β → EventInterval) (normal : ι → Fin 4)
    {P : Finset (Box 4)} (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M bottom top expansion a K clearance : ℕ)
    (packet : ∀ p, ScheduledRunPacket P A (B p) movie (normal p) M bottom top expansion a K (band (assign p)))
    (hLabel : ∀ p ∈ I, assign p ∈ ordered)
    (hOrder : ordered.Pairwise (fun C D => (band C).upper < (band D).lower))
    (hBand : ∀ C ∈ ordered, A.lower movie + (bottom : ℤ) ≤ (band C).lower ∧
      (band C).upper ≤ A.upper movie - (top : ℤ) ∧ (band C).width + bottom + top ≤ clearance)
    (hRoom : 1 + expansion + expansion ≤ clearance)
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (hSeparation : (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))) :
    (I : Set ι).PairwiseDisjoint fun p => (packet p).reserve.finsetCells := by
  intro p hp q hq hne
  let R := (packet p).geometry
  let S := (packet q).geometry
  have hP := hBand (assign p) (hLabel p hp)
  have hQ := hBand (assign q) (hLabel q hq)
  by_cases he : assign p = assign q
  · have hS : ScheduledRunReserve A (B q) (packet q).reserve movie (normal q) bottom top expansion
        (band (assign p)) := he.symm ▸ S
    obtain ⟨j, hj⟩ := R.projected_separated_sameBand hS (hPos p hp) (hPos q hq) hP.2.2 hRoom
      (hSeparation hp hq hne)
    have h : (packet p).reserve.SeparatedBy (packet q).reserve (1 : ℤ) := ⟨movie.succAbove j, hj⟩
    exact h.disjoint_finsetCells (by decide)
  · have h : (packet p).reserve.SeparatedBy (packet q).reserve (0 : ℤ) := by
      refine ⟨movie, ?_⟩
      rcases distinct_movieBand_order ordered band hOrder (hLabel p hp) (hLabel q hq) he with h | h
      · have hj := runBands_ordered A movie bottom top _ _ hP.2.1 hQ.1 h hP.1 hQ.2.1
        exact Or.inl (by simpa only [add_zero] using R.in_band.2.trans (hj.le.trans S.in_band.1))
      · have hj := runBands_ordered A movie bottom top _ _ hQ.2.1 hP.1 h hQ.1 hP.2.1
        exact Or.inr (by simpa only [add_zero] using S.in_band.2.trans (hj.le.trans R.in_band.1))
    exact h.disjoint_finsetCells le_rfl

namespace ProjectedArray.PositiveArrayStage

/-- Restore all scheduled wrappers after the exact chronological array
joins and expose only the literal run holes and their outgoing ports. -/
theorem restoreScheduledRuns {ι β : Type*} {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {movie : Fin 4} {scale M bottom top expansion a K : ℕ} {base : Finset (Site 3)}
    {L R : ArrayBoundary P movie scale} {start : ℤ} {height : ℕ} {keep : Finset (Site 4)}
    (I : Finset ι) (assign : ι → β) (band : β → EventInterval) (box : ι → HalfOpenLatticeBox 4) (normal : ι → Fin 4)
    (packet : ∀ p, ScheduledRunPacket P A (box p) movie (normal p) M bottom top expansion a K (band (assign p)))
    (hStage : PositiveArrayStage base L R (keep ∪ I.biUnion (fun p => (packet p).reserve.finsetCells)) start height)
    (hKeep : Disjoint keep (I.biUnion fun p => (packet p).reserve.finsetCells))
    (hPair : (I : Set ι).PairwiseDisjoint (fun p => (packet p).reserve.finsetCells)) :
    PositiveArrayStage base L R
      (keep ∪ ((I.biUnion fun p => (box p).finsetCells) ∪ (I.biUnion fun p => (packet p).ports))) start height :=
  refineReserve_family I (fun p => (packet p).reserve.finsetCells) (fun p => (box p).finsetCells)
    (fun p => (packet p).ports) hStage hKeep hPair (fun p _ => (packet p).footprint)
    (fun p _ => (packet p).positive)

end ProjectedArray.PositiveArrayStage
end ContinuousRectangleTilings

