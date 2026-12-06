import Theorems.RectangleTilingsBackwardUnaryParkingCharge
import Theorems.RectangleTilingsUnaryParkingWaitingSeed

/-! Read back the exact parked mask at a later collector seam. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount finish minWidth)

theorem extendedCollector_before_seam (seam : ℤ) (hSeam : finish ≤ seam)
    (receive : ↥I → ℤ) (hReceive : ∀ p, seam ≤ receive p)
    (hPhase : ∀ p, finish ≡ receive p [ZMOD (M : ℤ)]) :
    let parked := I.biUnion fun p => (R.parked p).footprint.finsetCells
    let previous := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let extended := (Finset.univ.biUnion fun p => (D.X p).cells) ∪
      (Finset.univ.biUnion fun p => ((D.Y p).withLaterArrival (receive p)
        (by
          have h : (D.Y p).arrival = finish := congrArg PeriodicMovieClip.start (D.parkedExact p)
          rw [h]
          exact hSeam.trans (hReceive p))
        (by
          have h : (D.Y p).arrival = finish := congrArg PeriodicMovieClip.start (D.parkedExact p)
          rw [h]
          exact hPhase p)).cells)
    extended.filter (fun u => u movie < seam) = previous.filter (fun u => u movie < finish) ∪
      extrudedRegion movie finish (seam - finish).toNat parked := by
  intro parked previous extended
  have hX (p : ↥I) : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish := by
    have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell (unaryOrder I p.val)).lower at ht
    change (D.X p).arrivalWidth = D.before p at hw
    rw [ht, hw]
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    have hWidth := (C.cell (unaryOrder I p.val)).width_cast
    have hSum := Int.ofNat_le.mpr (D.slotWidth p)
    push_cast at hSum
    omega
  have hY (p : ↥I) : (D.Y p).outgoing.start ≤ finish := by
    have hCut := D.afterCut p
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have hBound := (C.cell_bounds hk).2
    change (D.Y p).outgoing.start + ((D.Y p).outgoing.width : ℤ) = _ at hCut
    omega
  have hW : ((seam - finish).toNat : ℤ) = seam - finish := Int.toNat_of_nonneg (sub_nonneg.mpr hSeam)
  have hStop : finish + (seam - finish) = seam := by omega
  have hArrival (p : ↥I) : (D.Y p).arrival = finish := congrArg PeriodicMovieClip.start (D.parkedExact p)
  ext u
  simp only [extended, previous, parked, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, mem_extrudedRegion, hW, hStop]
  constructor
  · rintro ⟨⟨p, hp⟩ | ⟨p, hp⟩, hTime⟩
    · exact Or.inl ⟨Or.inl ⟨p, hp⟩, ((D.X p).mem_cells_iff_interval _).mp hp |>.2.1.trans_le (hX p)⟩
    · have hp := (StraightMovieBridge.mem_cells_iff_interval _ _).mp hp
      change (D.Y p).outgoing.start ≤ u movie ∧ u movie < receive p + ((D.Y p).arrivalWidth : ℤ) ∧
        movie.removeNth u ∈ (D.Y p).outgoing.footprint.finsetCells at hp
      by_cases hOld : u movie < finish
      · exact Or.inl ⟨Or.inr ⟨p, ((D.Y p).mem_cells_iff_interval _).mpr
          ⟨hp.1, by rw [hArrival]; omega, hp.2.2⟩⟩, hOld⟩
      · rw [D.Yfoot p] at hp
        exact Or.inr ⟨le_of_not_gt hOld, hTime, p.val, p.property, hp.2.2⟩
  · rintro (⟨⟨p, hp⟩ | ⟨p, hp⟩, hTime⟩ | ⟨hLower, hTime, p, hp, hFoot⟩)
    · exact ⟨Or.inl ⟨p, hp⟩, hTime.trans_le hSeam⟩
    · have hCell := ((D.Y p).mem_cells_iff_interval _).mp hp
      refine ⟨Or.inr ⟨p, (StraightMovieBridge.mem_cells_iff_interval _ _).mpr ?_⟩, hTime.trans_le hSeam⟩
      change (D.Y p).outgoing.start ≤ u movie ∧ u movie < receive p + ((D.Y p).arrivalWidth : ℤ) ∧
        movie.removeNth u ∈ (D.Y p).outgoing.footprint.finsetCells
      exact ⟨hCell.1, by have := hReceive p; omega, hCell.2.2⟩
    · let q : ↥I := ⟨p, hp⟩
      refine ⟨Or.inr ⟨q, (StraightMovieBridge.mem_cells_iff_interval _ _).mpr ?_⟩, hTime⟩
      change (D.Y q).outgoing.start ≤ u movie ∧ u movie < receive q + ((D.Y q).arrivalWidth : ℤ) ∧
        movie.removeNth u ∈ (D.Y q).outgoing.footprint.finsetCells
      refine ⟨(hY q).trans hLower, by have := hReceive q; omega, ?_⟩
      rw [D.Yfoot q]
      exact hFoot

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
