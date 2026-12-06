import Theorems.RectangleTilingsStandaloneCapParkingAtFace

/-! Carry the actual isolated cap's parked lanes to the first inward chronology cut. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open scoped Classical

theorem finalOutsideCut_le_standalone_start {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
    {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (R : UpperCapRecodingWindow S) (hLen : 0 < length)
    (hLoc : ∀ c ∈ S.clusters, (S.band c).upper ≤ R.window.lower) : S.finalOutsideCut ≤ R.window.lower := by
  rcases S.finalOutsideCut_collector_or_last_backward hLen with h | ⟨c, hc, h⟩
  · rw [h]
    exact R.after_collector
  · obtain ⟨hc', hDir⟩ := Finset.mem_filter.mp hc
    have hRead := S.eventParkingSpan_readback c
    simp only [hDir, Bool.false_eq_true, if_false] at hRead
    rw [h, hRead.2]
    exact hLoc c hc'

end ContinuousRectangleTilings.UpperCapRecodingWindow

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

open ProjectedArray
open scoped Classical

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- Fill the actual outside gap from the last positive parking slice,
holding the parked lanes and original keys to the exact inward chronology cut.
All cap and parking cells are the same literal cells of the original
certificates. The zero-gap case uses their join directly. -/
theorem actualCapPrefix_after_standalone_parking
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : parking.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hFace : Rcap.window.upper = A.upper movie - (top : ℤ)) (hLeft : S.finalOutsideCut ≤ Rcap.window.lower)
    (hWidth : 0 < minWidth) (hC : 0 < C.height)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let base := (projectedLatticeBox A movie).finsetCells
    let physical := S.finalPhysicalBase
    let held := Z.array.waitingDual M
    let rows := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := rows.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let parked := Finset.univ.biUnion fun p => (parking.parked p).footprint.finsetCells
    let wait := (Rcap.window.lower - S.finalOutsideCut).toNat
    let channels := reflectRegion movie 0 (rows.filter (fun u => u movie < -Rcap.window.lower)) ∪
      extrudedRegion movie S.finalOutsideCut wait parked
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪ reserve) (-Rcap.window.upper) C.height →
    ∃ R : ArrayBoundary P movie scale, R.PhaseMatched M Z.array ∧
      PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪ channels)
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  intro base physical held rows reserve parked wait channels hPark
  have hWaitCast : (wait : ℤ) = Rcap.window.lower - S.finalOutsideCut :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hLeft)
  have hWaitEnd : S.finalOutsideCut + (wait : ℤ) = Rcap.window.lower := by omega
  have hCWidth : (C.height : ℤ) = Rcap.window.upper - Rcap.window.lower := by
    have h := C.height_cast
    omega
  have hCapStart : Rcap.window.lower + (C.height : ℤ) = A.upper movie - (top : ℤ) := by omega
  have hCapWait : wait + C.height = S.finalOutsideWidth := by
    have h := S.finalOutsideWidth_cast
    omega
  have hTime : wait + (C.height + top) = (S.finalOutsideWidth + top) := by omega
  have hCP : (M : ℕ) ∣ C.height :=
    Finset.dvd_sum (fun k hk => C.cell_width_dvd (Finset.mem_range.mp hk))
  have hWaitP : (M : ℕ) ∣ wait := by
    have h := Nat.dvd_sub S.finalOutsideWidth_dvd hCP
    have he : S.finalOutsideWidth - C.height = wait := by omega
    rwa [he] at h
  have hStrict : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have hp := Int.natCast_pos.mpr hC
    omega
  have hWholePhysical := W.finalPhysical_reserve_exact hNest hStrict
  have hPhysIn : physical ⊆ base := by
    apply Finset.biUnion_subset.mpr
    intro p hp
    have h := hNest p ((Finset.mem_filter.mp hp).1)
    have h' : (projectedLatticeBox (B p) movie).IsNestedIn (projectedLatticeBox A movie) :=
      fun j => h (movie.succAbove j)
    exact h'.finsetCells_subset
  have hCapRead : Z.literalCapPhysical =
      extrudedRegion movie (A.upper movie - (top : ℤ)) top physical := by
    let face := A.upper movie - (top : ℤ)
    let cap := extrudedRegion movie face top base
    let full := extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base
    have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top) : ℤ) = A.upper movie := by
      have h := S.finalOutsideWidth_cast
      push_cast
      omega
    have hSub : cap ⊆ full := by
      intro u hu
      obtain ⟨hl, hi, hx⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
      apply (mem_extrudedRegion _ _ _ _ _).mpr
      have hp := Int.natCast_nonneg C.height
      dsimp only [face] at hl hi
      exact ⟨by omega, by omega, hx⟩
    change W.wrappedPhysical ∩ cap = _
    rw [show W.wrappedPhysical ∩ cap = (W.wrappedPhysical ∩ full) ∩ cap by
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hSub], ← hWholePhysical]
    ext u
    simp only [cap, Finset.mem_inter, mem_extrudedRegion]
    have hp (h : face ≤ u movie) : S.finalOutsideCut ≤ u movie := by dsimp only [face] at h; omega
    have hi (h : u movie < face + (top : ℤ)) : u movie < S.finalOutsideCut + ((S.finalOutsideWidth + top) : ℤ) := by
      dsimp only [face] at h
      omega
    exact ⟨fun ⟨⟨_, _, hs⟩, hl, hu, _⟩ => ⟨hl, hu, hs⟩,
      fun ⟨hl, hu, hs⟩ => ⟨⟨hp hl, hi hu, hs⟩, hl, hu, hPhysIn hs⟩⟩
  obtain ⟨hUpperPhase, hUpper⟩ := Z.cap_with_actual_parking_at_literal_face parking C hCount D hFace hM physical hPark
  let out := held.reflectHeight C.height
  have hAssemble : (extrudedRegion movie S.finalOutsideCut wait physical ∪
        (extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical)) =
      W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base := by
    have hFirst := (extrudedRegion_append movie physical S.finalOutsideCut wait C.height).2
    rw [hWaitEnd] at hFirst
    rw [← hWholePhysical, hCapRead, ← Finset.union_assoc, hFirst]
    have hd : S.finalOutsideCut + ((wait + C.height : ℕ) : ℤ) = A.upper movie - (top : ℤ) := by
      push_cast
      omega
    have hSecond := (extrudedRegion_append movie physical S.finalOutsideCut (wait + C.height) top).2
    rw [hd, Nat.add_assoc, hTime] at hSecond
    exact hSecond
  by_cases hZero : wait = 0
  · have hStart : Rcap.window.lower = S.finalOutsideCut := by rw [hZero, Nat.cast_zero, add_zero] at hWaitEnd; exact hWaitEnd.symm
    have hTime0 : C.height + top = (S.finalOutsideWidth + top) := by omega
    have hExtrudedZero (U : Finset (Site 3)) : extrudedRegion movie S.finalOutsideCut 0 U = ∅ := by
      ext u
      simp only [mem_extrudedRegion, Nat.cast_zero, add_zero, Finset.notMem_empty, iff_false]
      omega
    have hPhys : extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical =
        W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base := by
      simpa only [hZero, hExtrudedZero, Finset.empty_union] using hAssemble
    have hKeep : (extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (rows.filter (fun u => u movie < -Rcap.window.lower)) =
        (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪ channels := by
      simp only [channels, hZero, hExtrudedZero, Finset.union_empty, hPhys]
    have hUpper' : PositiveArrayStage base out (ArrayBoundary.empty P movie scale)
      ((extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (rows.filter (fun u => u movie < -Rcap.window.lower)))
      Rcap.window.lower (C.height + top) := hUpper
    refine ⟨out, hUpperPhase, ?_⟩
    rw [hKeep] at hUpper'
    let stageAt (start : ℤ) (width : ℕ) : Prop := PositiveArrayStage base out
      (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪ channels) start width
    exact Eq.mp (congrArg₂ stageAt hStart hTime0) hUpper'
  have hWaitPos := Nat.pos_of_ne_zero hZero
  let z := -Rcap.window.lower - 1
  have hz : -Rcap.window.upper ≤ z ∧ z < -Rcap.window.upper + (C.height : ℤ) := by
    have h := Int.natCast_pos.mpr hC
    dsimp only [z]
    omega
  have hSlice : projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪ reserve) =
      physical ∪ parked := by
    have e : projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height physical ∪ reserve) =
        projectedRegionSlice movie z (extrudedRegion movie (-Rcap.window.upper) C.height physical) ∪
          projectedRegionSlice movie z reserve := by
      ext u
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [e, D.reserve_lastSlice_eq_parked hWidth hC]
    congr 1
    ext u
    exact (mem_projectedRegionSlice_extrudedRegion movie (-Rcap.window.upper) z C.height physical u).trans (and_iff_right hz)
  obtain ⟨hBase, hA, hTile⟩ := hPark.constantInventory_slice_positive z hz (physical ∪ parked) hSlice
  let U := out.periodicRepresentative M
  have hU : U.Fits (base \ (physical ∪ parked)) wait := by
    intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWaitPos hWaitP), fun x hx => ?_⟩
    exact hA (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  have left := PositiveArrayStage.constantInventory_of_projected_tiling M U base (physical ∪ parked)
    S.finalOutsideCut wait hM hWaitP hBase hU (by exact hTile)
  have hJoin : U.PhaseMatched M out := ArrayBoundary.phaseMatched_symm (out.periodicRepresentative_phase M)
  have upper' : PositiveArrayStage base out (ArrayBoundary.empty P movie scale)
      ((extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (rows.filter (fun u => u movie < -Rcap.window.lower)))
      (S.finalOutsideCut + (wait : ℤ)) (C.height + top) := hWaitEnd.symm ▸ hUpper
  have hTogether := left.appendFinal upper' hM hWaitP hJoin
  have hKeep : extrudedRegion movie S.finalOutsideCut wait (physical ∪ parked) ∪
      ((extrudedRegion movie Rcap.window.lower C.height physical ∪ Z.literalCapPhysical) ∪
        reflectRegion movie 0 (rows.filter (fun u => u movie < -Rcap.window.lower))) =
      (W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base) ∪ channels := by
    rw [← hAssemble]
    ext u
    simp only [channels, Finset.mem_union, mem_extrudedRegion]
    tauto
  rw [hKeep, hTime] at hTogether
  exact ⟨U, ArrayBoundary.phaseMatched_trans hJoin hUpperPhase, hTogether⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

