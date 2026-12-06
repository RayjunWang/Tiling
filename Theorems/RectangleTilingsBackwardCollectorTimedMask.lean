import Theorems.RectangleTilingsUnaryParkingCollectorMasks

/-! The unchanged upper connectors and actual collector-facing parked
connectors recover exactly the right outside stream mask. -/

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

theorem backwardCollector_readback_on_outside (seam : ℤ) (hSeam : seam ≤ -finish)
    (Y : ↥I → StraightMovieBridge M movie)
    (hCut : ∀ p, (Y p).cut ≤ seam) (hArrival : ∀ p, -finish ≤ (Y p).arrival)
    (hFoot : ∀ p, (Y p).outgoing.footprint = (R.parked p.val).footprint)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter (fun u => -finish ≤ u movie)) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter (fun u => -finish ≤ u movie)) :
    let parked := I.biUnion fun p => (R.parked p).footprint.finsetCells
    let previous := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let extended := (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => (Y p).cells)
    extended.filter (fun u => seam ≤ u movie) =
      reflectRegion movie 0 (previous.filter (fun u => u movie < finish)) ∪
      extrudedRegion movie seam (-finish - seam).toNat parked := by
  intro parked previous extended
  let first := Finset.univ.biUnion fun p => (D.X p).cells
  let old := Finset.univ.biUnion fun p => (D.Y p).cells
  let new := Finset.univ.biUnion fun p => (Y p).cells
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
  have hFirst u (hu : u ∈ reflectRegion movie 0 first) : -finish ≤ u movie := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp ((mem_reflectRegion _ _ _ _).mp hu)
    have ht := (((D.X p).mem_cells_iff_interval _).mp hp).2.1.trans_le (hX p)
    rw [show reflectSite movie 0 u movie = 0 - 1 - u movie from Function.update_self _ _ _] at ht
    omega
  have hFirstRead : (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) = reflectRegion movie 0 first := by
    rw [reflectRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => (D.X p).reflect_cells 0)
  have hSplit : extended = reflectRegion movie 0 first ∪ new := by
    change (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪ new = _
    rw [hFirstRead]
  have hPrev : previous = first ∪ old := rfl
  have hr : (reflectRegion movie 0 previous).filter (fun u => -finish ≤ u movie) =
      reflectRegion movie 0 first ∪ new.filter (fun u => -finish ≤ u movie) := by
    rw [hPrev, reflectRegion_union, Finset.filter_union, hOld]
    congr 1
    exact Finset.filter_true_of_mem hFirst
  have hOldMask := reflectRegion_filter_before movie 0 finish previous
  rw [zero_sub, hr] at hOldMask
  have hWidth : ((-finish - seam).toNat : ℤ) = -finish - seam := Int.toNat_of_nonneg (sub_nonneg.mpr hSeam)
  have hEnd : seam + (-finish - seam) = -finish := by omega
  rw [hSplit, ← hOldMask]
  ext u
  simp only [Finset.mem_filter, Finset.mem_union, mem_extrudedRegion, hWidth, hEnd]
  constructor
  · rintro ⟨hu | hu, ht⟩
    · exact Or.inl (Or.inl hu)
    · by_cases h : -finish ≤ u movie
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
        have hproj := (((Y p).mem_cells_iff_interval _).mp hp).2.2
        rw [hFoot p] at hproj
        exact Or.inr ⟨ht, lt_of_not_ge h, Finset.mem_biUnion.mpr ⟨p.val, p.property, hproj⟩⟩
  · rintro ((hu | ⟨hu, ht⟩) | ⟨hLower, hUpper, hp⟩)
    · exact ⟨Or.inl hu, hSeam.trans (hFirst u hu)⟩
    · exact ⟨Or.inr hu, hSeam.trans ht⟩
    · obtain ⟨p, hp, hproj⟩ := Finset.mem_biUnion.mp hp
      let q : ↥I := ⟨p, hp⟩
      refine ⟨Or.inr (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, ((Y q).mem_cells_iff_interval _).mpr ?_⟩), hLower⟩
      have hStart : (Y q).outgoing.start ≤ (Y q).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
      refine ⟨hStart.trans ((hCut q).trans hLower), (hUpper.trans_le (hArrival q)).trans_le
        (le_add_of_nonneg_right (Int.natCast_nonneg _)), ?_⟩
      rw [hFoot q]
      exact hproj

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
