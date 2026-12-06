import Theorems.RectangleTilingsUnaryParkingCollectorSlots

/-! Backward parking joins the actual far collector faces by reflecting
its literal chronology. Normal phases remain those of the original boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

include D in
theorem exists_backwardArrivals_at_literalCollectorPhaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M) (center : ℤ),
    K.count = 3 * (M : ℕ) → finish ≤ center - right → finish ≡ center - right [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
        (Y p).cut = (K.cell k).upper ∧ right ≤ (Y p).arrival ∧
        (Y p).outgoing.width ≤ (K.cell k).width ∧
        (Y p).outgoing.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).outgoing.normalStart = (source p.val).normalStart ∧
        (Y p).outgoing.normalLength = (source p.val).normalLength ∧
        (Y p).outgoing.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells) := by
  obtain ⟨transverse, hT, place⟩ := D.exists_parkedCollectorArrivals hP hM
  refine ⟨transverse, hT, ?_⟩
  intro left right K center hK hRight hRightPhase hWidth hSource
  let idx (r : CollectorPhaseGroup M) := (collectorPhaseIndex M r).val
  let atSlot (r : CollectorPhaseGroup M) := center - (K.cell (idx r)).upper
  have hIndex (r : CollectorPhaseGroup M) : idx r < K.count := hK.symm ▸ (collectorPhaseIndex M r).isLt
  have hTime (r : CollectorPhaseGroup M) : finish ≤ atSlot r := by
    have hUp := (K.cell_bounds (hIndex r)).2
    dsimp only [atSlot]
    omega
  have hFrom : right ≡ left [ZMOD (M : ℤ)] := K.final ▸ K.phase K.count le_rfl
  have hPhase (r : CollectorPhaseGroup M) : finish ≡ atSlot r [ZMOD (M : ℤ)] := by
    have hi := hIndex r
    have h := K.phase (idx r + 1) (by omega)
    rw [← K.cell_upper hi] at h
    exact hRightPhase.trans ((Int.ModEq.refl center).sub (hFrom.trans h.symm))
  obtain ⟨back, hBack, _⟩ := place atSlot hTime hPhase hSource
  refine ⟨fun p => (back p).reflect center, ?_⟩
  intro p k
  obtain ⟨hOut, hW, hArrival, hg, hs, hn, hPositive, _⟩ := hBack p
  let Y := (back p).reflect center
  have hNew : Y.outgoing.phaseGroup = (source p.val).phaseGroup := hg
  have hExactly : k = idx ((source p.val).phaseGroup) := congrArg idx hNew
  have hCut : (back p).cut ≤ finish := by
    have h := (D.afterCut p).trans_le ((C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2)
    simpa only [StraightMovieBridge.cut, hOut] using h
  have hStart : Y.cut = center - (back p).arrival := by
    change center - ((back p).arrival + ((back p).arrivalWidth : ℤ)) + ((back p).arrivalWidth : ℤ) =
      center - (back p).arrival
    ring
  have hEnd : right ≤ Y.arrival := by
    change right ≤ center - (back p).cut
    omega
  refine ⟨?_, hEnd, ?_, hNew, hs, hn, ?_, ?_⟩
  · change Y.cut = (K.cell k).upper
    rw [hStart, hArrival, hExactly]
    dsimp only [atSlot]
    ring
  · change (back p).arrivalWidth ≤ (K.cell k).width
    rw [hW, hExactly]
    exact (D.widths p).2.2.2.2.2.le.trans (hWidth _ (hIndex _))
  · change (back p).outgoing.footprint = (R.parked p.val).footprint
    rw [hOut, D.Yfoot p]
  · change FiniteRegionTiling P Y.cells
    rw [StraightMovieBridge.reflect_cells]
    exact hPositive.reflect movie center

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
