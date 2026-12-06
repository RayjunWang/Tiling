import Theorems.RectangleTilingsUnaryParkedCollectorArrivals
import Theorems.RectangleTilingsActualCollectorSlotJoin

/-! Install unary-parked arrivals on the actual scheduled phase faces
of the collector, with the complete early parking reserve unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem exists_arrivals_at_literalCollectorPhaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M),
    K.count = 3 * (M : ℕ) → finish ≤ left → finish ≡ left [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).incoming.phaseGroup).val
        (Y p).outgoing = (D.Y p).outgoing ∧ (Y p).cut ≤ left ∧
        (Y p).arrival = (K.cell k).lower ∧ (Y p).arrivalWidth ≤ (K.cell k).width ∧
        (Y p).incoming.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).incoming.normalStart = (source p.val).normalStart ∧
        (Y p).incoming.normalLength = (source p.val).normalLength ∧
        FiniteRegionTiling P (Y p).cells ∧ finiteRegionCharge P (source p.val).movieCells +
          finiteRegionCharge P (Y p).incoming.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => u movie < finish)) =
        (Finset.univ.biUnion fun p => (D.Y p).cells).filter (fun u => u movie < finish) := by
  obtain ⟨transverse, hT, place⟩ := D.exists_parkedCollectorArrivals hP hM
  refine ⟨transverse, hT, ?_⟩
  intro left right K hK hLeft hLeftPhase hWidth hSource
  let idx (r : CollectorPhaseGroup M) := (collectorPhaseIndex M r).val
  let atSlot (r : CollectorPhaseGroup M) := (K.cell (idx r)).lower
  have hIndex (r : CollectorPhaseGroup M) : idx r < K.count := hK.symm ▸ (collectorPhaseIndex M r).isLt
  have hTime (r : CollectorPhaseGroup M) : finish ≤ atSlot r := hLeft.trans (K.cell_bounds (hIndex r)).1
  have hPhase (r : CollectorPhaseGroup M) : finish ≡ atSlot r [ZMOD (M : ℤ)] := by
    have h := K.phase (idx r) (hIndex r).le
    rw [← K.cell_lower (hIndex r)] at h
    exact hLeftPhase.trans h.symm
  obtain ⟨Y, hY, hRead⟩ := place atSlot hTime hPhase hSource
  refine ⟨Y, ?_, hRead⟩
  intro p k
  obtain ⟨hOut, hFix, har, hg, hs, hn, hPositive, hCharge⟩ := hY p
  have hExactly : k = idx ((source p.val).phaseGroup) := congrArg idx hg
  have hCut := (D.afterCut p).trans_le
    ((C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2.trans hLeft)
  have hCutEq : (Y p).cut = (D.Y p).cut := by simp only [StraightMovieBridge.cut, hOut]
  refine ⟨hOut, hCutEq.symm ▸ hCut, ?_, ?_, hg, hs, hn, hPositive, hCharge⟩
  · rw [hExactly]
    exact har
  · rw [hExactly, hFix]
    exact (D.widths p).2.2.2.2.2.le.trans (hWidth _ (hIndex _))

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
