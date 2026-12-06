import Theorems.RectangleTilingsPositiveMovieSlices
import Theorems.RectangleTilingsStationaryArrayHold

/-! A positive event-and-parking stage supplies the positive projected
seed for its following stationary wait.  The seed is its literal last
lattice slice, with exactly the outgoing carrier support and actual
physical/parked reserve.  No separation of individual arrays is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

namespace PositiveArrayStage

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
  {base : Finset (Site 3)} {input output : ArrayBoundary P movie scale}
  {reserve : Finset (Site 4)} {start : ℤ} {height : ℕ}

theorem outgoingSlice_positive
    (H : PositiveArrayStage base input output reserve start height)
    (hHeight : 0 < height)
    (hInput : ∀ p ∈ input.carriers, input.height p < height)
    (hOutput : ∀ p ∈ output.carriers, output.height p < height)
    (physical : Finset (Site 3))
    (hReserve : projectedRegionSlice movie (start + (height : ℤ) - 1) reserve = physical) :
    physical ⊆ base ∧ output.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ output.footprintSupport)) := by
  let z := start + (height : ℤ) - 1
  have hz : start ≤ z ∧ z < start + (height : ℤ) := by
    have hp := Int.natCast_pos.mpr hHeight
    dsimp only [z]
    omega
  have hBelow : projectedRegionSlice movie z (input.below start) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := (mem_projectedRegionSlice movie z _ x).mp hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hh
    have ht := (mem_extrudedRegion _ _ _ _ _).mp hpx
    have hs := Int.ofNat_lt.mpr (hInput p hp)
    simp only [Fin.insertNth_apply_same] at ht
    change start ≤ z ∧ z < start + (input.height p : ℤ) ∧ _ at ht
    dsimp only [z] at ht
    omega
  have hAbove : projectedRegionSlice movie z (output.above start height) = output.footprintSupport := by
    ext x
    constructor
    · intro hx
      have hh := (mem_projectedRegionSlice movie z _ x).mp hx
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hh
      have ht := (mem_extrudedRegion _ _ _ _ _).mp hpx
      exact Finset.mem_biUnion.mpr ⟨p, hp, by simpa only [Fin.removeNth_insertNth] using ht.2.2⟩
    · intro hx
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      apply (mem_projectedRegionSlice movie z _ x).mpr
      apply Finset.mem_biUnion.mpr
      refine ⟨p, hp, (mem_extrudedRegion _ _ _ _ _).mpr ?_⟩
      have ho := hOutput p hp
      have hs : (output.height p : ℤ) < height := Int.ofNat_lt.mpr ho
      have ht : ((height - output.height p : ℕ) : ℤ) = (height : ℤ) - output.height p :=
        Nat.cast_sub ho.le
      simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
      change start + (output.height p : ℤ) ≤ z ∧
        z < start + (output.height p : ℤ) + ((height - output.height p : ℕ) : ℤ) ∧ _
      rw [ht]
      exact ⟨by dsimp only [z]; omega, by dsimp only [z]; omega, hpx⟩
  have hBase : projectedRegionSlice movie z (extrudedRegion movie start height base) = base := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height base x).trans (and_iff_right hz)
  have slice_union (U V : Finset (Site 4)) : projectedRegionSlice movie z (U ∪ V) =
      projectedRegionSlice movie z U ∪ projectedRegionSlice movie z V := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_union]
  have hPositive := H.positive.movieSlice movie z
  rw [projectedRegionSlice_sdiff, hBase, slice_union, slice_union, hReserve, hBelow, hAbove,
    Finset.empty_union] at hPositive
  have hPhysical : physical ⊆ base := by
    intro x hx
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hIn := H.reserveSubset ((mem_projectedRegionSlice movie z _ x).mp hxR)
    have h := (mem_projectedRegionSlice movie z _ x).mpr hIn
    rwa [hBase] at h
  have hSupport : output.footprintSupport ⊆ base \ physical := by
    intro x hx
    have hb : x ∈ base := by
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      exact (H.outputFits p hp).2 hpx
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hxP
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxA : x ∈ projectedRegionSlice movie z (output.above start height) := by rwa [hAbove]
    exact Finset.disjoint_left.mp H.reserveDisjoint ((mem_projectedRegionSlice movie z _ x).mp hxR)
      (Finset.mem_union_right _ ((mem_projectedRegionSlice movie z _ x).mp hxA))
  exact ⟨hPhysical, hSupport, hPositive⟩

theorem wait_of_outgoingSlice
    (H : PositiveArrayStage base input output reserve start height)
    (hHeight : 0 < height)
    (hInput : ∀ p ∈ input.carriers, input.height p < height)
    (hOutput : ∀ p ∈ output.carriers, output.height p < height)
    (physical : Finset (Site 3))
    (hReserve : projectedRegionSlice movie (start + (height : ℤ) - 1) reserve = physical)
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hPeriod : (M : ℕ) ∣ waitHeight) :
    (output.periodicRepresentative M).carriers = output.carriers ∧
      (output.periodicRepresentative M).footprintSupport = output.footprintSupport ∧
      output.PhaseMatched M (output.periodicRepresentative M) ∧
      PositiveArrayStage base (output.periodicRepresentative M) (output.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight physical) waitStart waitHeight := by
  obtain ⟨hPhysical, hSupport, hPositive⟩ := H.outgoingSlice_positive hHeight hInput hOutput physical hReserve
  refine ⟨rfl, output.periodicRepresentative_footprintSupport M, output.periodicRepresentative_phase M, ?_⟩
  apply constantInventory_of_projected_tiling M (output.periodicRepresentative M) base physical
    waitStart waitHeight hM hPeriod hPhysical
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWait hPeriod), ?_⟩
    intro x hx
    exact hSupport (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hPositive

/-- A genuine positive final parking cell makes the whole event's old
input strictly earlier than the final slice.  Only the local outgoing
heights of that last cell need a strict bound.
-/
theorem wait_after_positive_tail
    {a b c d : ArrayBoundary P movie scale} {leftReserve rightReserve : Finset (Site 4)}
    {eventHeight tailHeight : ℕ}
    (left : PositiveArrayStage base a b leftReserve start eventHeight)
    (right : PositiveArrayStage base c d rightReserve (start + (eventHeight : ℤ)) tailHeight)
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hEventPeriod : (M : ℕ) ∣ eventHeight) (hPhase : b.PhaseMatched M c)
    (hTail : 0 < tailHeight) (hOutput : ∀ p ∈ d.carriers, d.height p < tailHeight)
    (physical : Finset (Site 3))
    (hReserve : projectedRegionSlice movie
      ((start + (eventHeight : ℤ)) + (tailHeight : ℤ) - 1) rightReserve = physical)
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hWaitPeriod : (M : ℕ) ∣ waitHeight) :
    d.PhaseMatched M (d.periodicRepresentative M) ∧
      (d.periodicRepresentative M).carriers = d.carriers ∧
      (d.periodicRepresentative M).footprintSupport = d.footprintSupport ∧
      PositiveArrayStage base (d.periodicRepresentative M) (d.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight physical) waitStart waitHeight := by
  let whole := left.append right hM hEventPeriod hPhase
  have hPositiveHeight : 0 < eventHeight + tailHeight := by omega
  have hOld (p : ArrayCarrier P) (hp : p ∈ a.carriers) : a.height p < eventHeight + tailHeight :=
    (left.inputFits p hp).1.trans_lt (by omega)
  have hNew (p : ArrayCarrier P) (hp : p ∈ (d.shiftHeight eventHeight).carriers) :
      (d.shiftHeight eventHeight).height p < eventHeight + tailHeight :=
    Nat.add_lt_add_left (hOutput p hp) eventHeight
  have hSliceReserve : projectedRegionSlice movie (start + ((eventHeight + tailHeight : ℕ) : ℤ) - 1)
      (leftReserve ∪ rightReserve) = physical := by
    ext x
    simp only [mem_projectedRegionSlice, Finset.mem_union]
    have hRight : Fin.insertNth movie (start + ((eventHeight + tailHeight : ℕ) : ℤ) - 1) x ∈ rightReserve ↔
        x ∈ physical := by
      have he := (mem_projectedRegionSlice movie
        ((start + (eventHeight : ℤ)) + (tailHeight : ℤ) - 1) rightReserve x).symm
      rw [hReserve] at he
      simpa only [Nat.cast_add, add_assoc] using he
    rw [hRight]
    have hNo : Fin.insertNth movie (start + ((eventHeight + tailHeight : ℕ) : ℤ) - 1) x ∉ leftReserve := by
      intro hx
      have ht := (mem_extrudedRegion _ _ _ _ _).mp (left.reserveSubset hx)
      simp only [Fin.insertNth_apply_same, Nat.cast_add] at ht
      have hp := Int.natCast_pos.mpr hTail
      omega
    exact or_iff_right hNo
  obtain ⟨hPhysical, hSupport, hPositive⟩ := whole.outgoingSlice_positive hPositiveHeight hOld hNew physical hSliceReserve
  have hSupports : (d.shiftHeight eventHeight).footprintSupport = d.footprintSupport := rfl
  rw [hSupports] at hSupport hPositive
  refine ⟨d.periodicRepresentative_phase M, rfl, d.periodicRepresentative_footprintSupport M, ?_⟩
  apply constantInventory_of_projected_tiling M (d.periodicRepresentative M) base physical
    waitStart waitHeight hM hWaitPeriod hPhysical
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWait hWaitPeriod), ?_⟩
    intro x hx
    exact hSupport (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hPositive

/-- In a real constant-inventory parking cell the two literal array
boundaries already partition the full support.  Any interior slice is
a positive waiting seed, with no strictness assumption on their heights.
-/
theorem constantInventory_slice_positive
    {A : ArrayBoundary P movie scale}
    (H : PositiveArrayStage base A A reserve start height)
    (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie z reserve = physical) :
    physical ⊆ base ∧ A.footprintSupport ⊆ base \ physical ∧
      FiniteRegionTiling (deleteAxisPalette P movie) (base \ (physical ∪ A.footprintSupport)) := by
  have hFull := A.below_union_above_eq_full_support start height (fun p hp => (H.inputFits p hp).1)
  have hPositive := H.positive.movieSlice movie z
  have hBase : projectedRegionSlice movie z (extrudedRegion movie start height base) = base := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height base x).trans (and_iff_right hz)
  have hFoot : projectedRegionSlice movie z (extrudedRegion movie start height A.footprintSupport) = A.footprintSupport := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start z height A.footprintSupport x).trans (and_iff_right hz)
  have hPair : projectedRegionSlice movie z (reserve ∪ extrudedRegion movie start height A.footprintSupport) =
      physical ∪ A.footprintSupport := by
    ext x
    have he : projectedRegionSlice movie z (reserve ∪ extrudedRegion movie start height A.footprintSupport) =
        projectedRegionSlice movie z reserve ∪ projectedRegionSlice movie z
          (extrudedRegion movie start height A.footprintSupport) := by
      ext y
      simp only [mem_projectedRegionSlice, Finset.mem_union]
    rw [he, hReserve, hFoot]
  rw [hFull, projectedRegionSlice_sdiff, hBase, hPair] at hPositive
  have hPhysical : physical ⊆ base := by
    intro x hx
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxB := (mem_projectedRegionSlice movie z _ x).mpr
      (H.reserveSubset ((mem_projectedRegionSlice movie z _ x).mp hxR))
    rwa [hBase] at hxB
  have hSupport : A.footprintSupport ⊆ base \ physical := by
    intro x hx
    have hb : x ∈ base := by
      obtain ⟨p, hp, hpx⟩ := Finset.mem_biUnion.mp hx
      exact (H.inputFits p hp).2 hpx
    refine Finset.mem_sdiff.mpr ⟨hb, ?_⟩
    intro hxP
    have hxR : x ∈ projectedRegionSlice movie z reserve := by rwa [hReserve]
    have hxA : x ∈ projectedRegionSlice movie z (extrudedRegion movie start height A.footprintSupport) := by rwa [hFoot]
    have hDisj := H.reserveDisjoint
    rw [hFull] at hDisj
    exact Finset.disjoint_left.mp hDisj ((mem_projectedRegionSlice movie z _ x).mp hxR)
      ((mem_projectedRegionSlice movie z _ x).mp hxA)
  exact ⟨hPhysical, hSupport, hPositive⟩

theorem wait_of_constantInventory_slice
    {A : ArrayBoundary P movie scale}
    (H : PositiveArrayStage base A A reserve start height)
    (z : ℤ) (hz : start ≤ z ∧ z < start + (height : ℤ))
    (physical : Finset (Site 3)) (hReserve : projectedRegionSlice movie z reserve = physical)
    (M : ℕ+) (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (waitStart : ℤ) (waitHeight : ℕ) (hWait : 0 < waitHeight) (hPeriod : (M : ℕ) ∣ waitHeight) :
    A.PhaseMatched M (A.periodicRepresentative M) ∧
      (A.periodicRepresentative M).carriers = A.carriers ∧
      (A.periodicRepresentative M).footprintSupport = A.footprintSupport ∧
      PositiveArrayStage base (A.periodicRepresentative M) (A.periodicRepresentative M)
        (extrudedRegion movie waitStart waitHeight physical) waitStart waitHeight := by
  obtain ⟨hPhysical, hSupport, hPositive⟩ := H.constantInventory_slice_positive z hz physical hReserve
  refine ⟨A.periodicRepresentative_phase M, rfl, A.periodicRepresentative_footprintSupport M, ?_⟩
  apply constantInventory_of_projected_tiling M (A.periodicRepresentative M) base physical
    waitStart waitHeight hM hPeriod hPhysical
  · intro p hp
    refine ⟨(Nat.mod_lt _ M.pos).le.trans (Nat.le_of_dvd hWait hPeriod), ?_⟩
    intro x hx
    exact hSupport (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  · simpa only [ArrayBoundary.periodicRepresentative_footprintSupport] using hPositive

end PositiveArrayStage

end ContinuousRectangleTilings.ProjectedArray
