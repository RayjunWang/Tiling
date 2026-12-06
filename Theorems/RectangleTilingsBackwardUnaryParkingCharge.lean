import Theorems.RectangleTilingsBackwardUnaryParkingCollectorSlots
import Theorems.RectangleTilingsReflectedRegionCharge

/-! Backward arrivals retain their reflected original source charges,
their fixed actual widths, and the entire already constructed parking
reserve on the upper side of the collector. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace StraightMovieBridge

theorem reflect_outgoing_movieCells {M : ℕ+} {movie : Fin 4}
    (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).outgoing.movieCells = reflectRegion movie center X.incoming.movieCells := by
  simp only [PeriodicMovieClip.movieCells]
  rw [reflectRegion_movie_extruded]
  rfl

end StraightMovieBridge

theorem reflectRegion_filter_before {d : ℕ} (axis : Fin d) (center cut : ℤ)
    (U : Finset (Site d)) :
    (reflectRegion axis center U).filter (fun u => center - cut ≤ u axis) =
      reflectRegion axis center (U.filter fun u => u axis < cut) := by
  ext u
  simp only [Finset.mem_filter, mem_reflectRegion]
  have he : reflectSite axis center u axis = center - 1 - u axis := Function.update_self _ _ _
  rw [he]
  constructor
  · rintro ⟨hu, ht⟩; exact ⟨hu, by omega⟩
  · rintro ⟨hu, ht⟩; exact ⟨hu, by omega⟩

namespace FixedRunParking.UnaryParkingConnectors

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ transverse : ℕ, 0 < transverse ∧
    ∀ {ι κ : Type}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth),
    ∀ {left right : ℤ} (K : LiteralMovieChronology left right M) (center : ℤ),
    K.count = 3 * (M : ℕ) → finish ≤ center - right → finish ≡ center - right [ZMOD (M : ℤ)] →
    (∀ k < K.count, minWidth + (M : ℕ) ≤ (K.cell k).width) →
    (∀ p ∈ I, ∀ j ≠ (source p).normal,
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j) →
    ∃ Y : ↥I → StraightMovieBridge M movie,
      (∀ p,
        let k := (collectorPhaseIndex M (Y p).outgoing.phaseGroup).val
        (Y p).cut = (K.cell k).upper ∧ right ≤ (Y p).arrival ∧
        (Y p).outgoing.width = D.finalWidth p ∧
        (Y p).outgoing.width ≤ (K.cell k).width ∧
        (Y p).outgoing.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).outgoing.normalStart = (source p.val).normalStart ∧
        (Y p).outgoing.normalLength = (source p.val).normalLength ∧
        (Y p).outgoing.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells ∧
        finiteRegionCharge P (reflectRegion movie center (source p.val).movieCells) +
          finiteRegionCharge P (Y p).outgoing.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => center - finish ≤ u movie)) =
        (reflectRegion movie center (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
          (fun u => center - finish ≤ u movie) := by
  obtain ⟨transverse, hT, place⟩ := exists_uniform_parkedCollectorArrivals (movie := movie) hP hM
  refine ⟨transverse, hT, ?_⟩
  intro ι κ ambient I source J obstacle gap margin start finish R C hCount minWidth D left right K center hK hRight hRightPhase hWidth hSource
  have place := place D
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
  obtain ⟨back, hBack, hRead⟩ := place atSlot hTime hPhase hSource
  let Y := fun p => (back p).reflect center
  refine ⟨Y, ?_, ?_⟩
  · intro p k
    obtain ⟨hOut, hW, hArrival, hg, hs, hn, hPositive, hCharge⟩ := hBack p
    have hNew : (Y p).outgoing.phaseGroup = (source p.val).phaseGroup := hg
    have hExactly : k = idx ((source p.val).phaseGroup) := congrArg idx hNew
    have hCut : (back p).cut ≤ finish := by
      have h := (D.afterCut p).trans_le ((C.cell_bounds (index (C := C) (hCount := hCount) p).isLt).2)
      simpa only [StraightMovieBridge.cut, hOut] using h
    have hStart : (Y p).cut = center - (back p).arrival := by
      change center - ((back p).arrival + ((back p).arrivalWidth : ℤ)) + ((back p).arrivalWidth : ℤ) = _
      ring
    have hEnd : right ≤ (Y p).arrival := by
      change right ≤ center - (back p).cut
      omega
    refine ⟨?_, hEnd, hW, ?_, hNew, hs, hn, ?_, ?_, ?_⟩
    · rw [hStart, hArrival, hExactly]
      dsimp only [atSlot]
      ring
    · change (back p).arrivalWidth ≤ (K.cell k).width
      rw [hW, hExactly]
      exact (D.widths p).2.2.2.2.2.le.trans (hWidth _ (hIndex _))
    · change (back p).outgoing.footprint = (R.parked p.val).footprint
      rw [hOut, D.Yfoot p]
    · change FiniteRegionTiling P ((back p).reflect center).cells
      rw [StraightMovieBridge.reflect_cells]
      exact hPositive.reflect movie center
    · rw [show (Y p).outgoing.movieCells = reflectRegion movie center (back p).incoming.movieCells
        from (back p).reflect_outgoing_movieCells center]
      exact finiteRegionCharge_reflect_sum_zero P movie center _ _ hCharge
  · have hUnion : (Finset.univ.biUnion fun p => (Y p).cells) =
        reflectRegion movie center (Finset.univ.biUnion fun p => (back p).cells) := by
      ext u
      simp only [Finset.mem_biUnion, mem_reflectRegion, Y, StraightMovieBridge.reflect_cells]
    rw [hUnion, reflectRegion_filter_before, reflectRegion_filter_before, hRead]

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
  (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)


theorem exists_chargedBackwardArrivals_at_literalCollectorPhaseSlots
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
        (Y p).outgoing.width = D.finalWidth p ∧
        (Y p).outgoing.width ≤ (K.cell k).width ∧
        (Y p).outgoing.phaseGroup = (source p.val).phaseGroup ∧
        (Y p).outgoing.normalStart = (source p.val).normalStart ∧
        (Y p).outgoing.normalLength = (source p.val).normalLength ∧
        (Y p).outgoing.footprint = (R.parked p.val).footprint ∧
        FiniteRegionTiling P (Y p).cells ∧
        finiteRegionCharge P (reflectRegion movie center (source p.val).movieCells) +
          finiteRegionCharge P (Y p).outgoing.movieCells = 0) ∧
      ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => center - finish ≤ u movie)) =
        (reflectRegion movie center (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
          (fun u => center - finish ≤ u movie) := by
  obtain ⟨transverse, hTransverse, build⟩ := exists_uniform_chargedBackwardArrivals_at_literalCollectorPhaseSlots (movie := movie) hP hM
  exact ⟨transverse, hTransverse, build D⟩

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
