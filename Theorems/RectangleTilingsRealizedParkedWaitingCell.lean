import Theorems.RectangleTilingsPositiveParkedPrefixWaiting
import Theorems.RectangleTilingsActualOutsideParkingChronologies
import Theorems.RectangleTilingsArrayMovieReflection

/-! Read the positive parked-prefix wait into the exact physical and
bridge union of the actual movie. The opposite outside direction uses
the same stationary region and complementary array phases, with every
original key and footprint unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem waiting_keep_of_parked_chain {κ ζ : Type}
    (T : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M)
    (hEvents : ∀ c ∈ S.clusters, ∃ j < T.count, T.cell j = S.eventParkingSpan c)
    (k : ℕ) (hk : k < T.count) (hNot : ∀ c ∈ S.clusters, T.cell k ≠ S.eventParkingSpan c)
    {g0 physicalBound physicalGap : ℕ}
    (V : ScheduledWaitingInventory P A I B movie g0 physicalBound physicalGap kind (T.cell k).lower (T.cell k).width)
    (J : Finset κ) (source : κ → PeriodicMovieClip M movie)
    (registry : Finset ζ) (obstacle : ζ → HalfOpenLatticeBox 3) (parkGap margin : ℕ)
    (R : FixedRunParking M movie (projectedLatticeBox A movie) J source registry obstacle parkGap margin)
    (born : κ → Fin T.count) (X Y : κ → StraightMovieBridge M movie)
    (hInput : ∀ p ∈ J, (T.cell (born p).val).lower ≤ (X p).outgoing.start ∧
      (X p).arrival + ((X p).arrivalWidth : ℤ) ≤ (T.cell (born p).val).upper)
    (hPark : ∀ p ∈ J, (T.cell (born p).val).lower ≤ (Y p).outgoing.start ∧
      (Y p).cut ≤ (T.cell (born p).val).upper ∧ A.upper movie - (top : ℤ) ≤ (Y p).arrival)
    (hNoBirth : ∀ p ∈ J, (born p).val ≠ k)
    (hFoot : ∀ p ∈ J, (Y p).outgoing.footprint = (R.parked p).footprint) :
    let slab := extrudedRegion movie (T.cell k).lower (T.cell k).width (projectedLatticeBox A movie).finsetCells
    let chain := J.biUnion fun p => (X p).cells ∪ (Y p).cells
    let physical := V.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let lanes := (FixedRunParking.processedKeys J (fun p => (born p).val) k).biUnion
      fun p => (R.parked p).footprint.finsetCells
    (W.wrappedPhysical ∪ chain) ∩ slab = extrudedRegion movie (T.cell k).lower (T.cell k).width (physical ∪ lanes) := by
  intro slab chain physical lanes
  have hWidth : (T.cell k).lower + ((T.cell k).width : ℤ) = (T.cell k).upper := by
    have h := (T.cell k).width_cast
    omega
  have hBounds := T.cell_bounds hk
  have hClearSpan := T.non_event_cell_clear S.clusters S.eventParkingSpan hEvents k hk hNot
  have hClear (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters) :
      (S.band c).upper ≤ (T.cell k).lower ∨ (T.cell k).lower + ((T.cell k).width : ℤ) ≤ (S.band c).lower := by
    rcases hClearSpan c hc with h | h
    · exact Or.inl ((le_max_left _ _).trans h)
    · exact Or.inr (hWidth.trans_le (h.trans (min_le_left _ _)))
  have hPhysical : W.wrappedPhysical ∩ slab = extrudedRegion movie (T.cell k).lower (T.cell k).width physical :=
    (W.wrappedPhysical_eventFreeGap_readback _ _ ⟨hBounds.1, by rw [hWidth]; exact hBounds.2⟩ hClear).trans V.reserve_readback.symm
  have hChain := StraightMovieBridge.online_parkedChain_waiting_cell_readback T J born X Y hInput hPark k hk hNoBirth
  have hLanes : ((J.filter fun p => (born p).val < k).biUnion fun p => (Y p).outgoing.footprint.finsetCells) = lanes := by
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [hFoot p (Finset.mem_filter.mp hp).1]
  rw [hLanes] at hChain
  have hSub : chain.filter (fun u => (T.cell k).lower ≤ u movie ∧ u movie < (T.cell k).upper) ⊆ slab := by
    rw [hChain]
    intro u hu
    obtain ⟨hl, hh, hx⟩ := (mem_extrudedRegion _ _ _ _ u).mp hu
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hl, hh,
      (R.nested p (Finset.mem_filter.mp hp).1).finsetCells_subset hx⟩
  have hIntersect : chain ∩ slab = chain.filter (fun u => (T.cell k).lower ≤ u movie ∧ u movie < (T.cell k).upper) := by
    ext u
    constructor
    · intro hu
      obtain ⟨hc, hs⟩ := Finset.mem_inter.mp hu
      obtain ⟨hl, hh, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hs
      exact Finset.mem_filter.mpr ⟨hc, hl, by omega⟩
    · intro hu
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).1, hSub hu⟩
  rw [Finset.union_inter_distrib_right, hPhysical, hIntersect, hChain]
  ext u
  simp only [Finset.mem_union, mem_extrudedRegion]
  tauto

end ScheduledMovieRealization

namespace ProjectedArray.ArrayBoundary

def waitingDual {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (M : ℕ+) : ArrayBoundary P movie scale :=
  (A.periodicRepresentative M).reflectHeight (M : ℕ)

theorem waitingDual_footprintSupport {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : ArrayBoundary P movie scale) (M : ℕ+) : (A.waitingDual M).footprintSupport = A.footprintSupport := rfl

end ProjectedArray.ArrayBoundary

theorem ProjectedArray.PositiveArrayStage.reverse_waiting_representative
    {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ} (M : ℕ+)
    (held : ArrayBoundary P movie scale) (base physical : Finset (Site 3)) (lo : ℤ) (height : ℕ)
    (hPeriod : (M : ℕ) ∣ height) (hInside : held.footprintSupport ⊆ base)
    (hStage : PositiveArrayStage base ((held.waitingDual M).periodicRepresentative M)
      ((held.waitingDual M).periodicRepresentative M) (extrudedRegion movie lo height physical) lo height) :
    let actual := ((held.waitingDual M).periodicRepresentative M).reflectHeight height
    actual.PhaseMatched M held ∧ actual.carriers = held.carriers ∧ actual.footprintSupport = held.footprintSupport ∧
      PositiveArrayStage base actual actual (extrudedRegion movie lo height physical) lo height := by
  intro actual
  let dual := held.waitingDual M
  have hDualFit : dual.Fits base (M : ℕ) := by
    intro p hp
    refine ⟨Nat.sub_le _ _, ?_⟩
    exact (Finset.subset_biUnion_of_mem (fun q => (arrayFootprint movie (held.atom q) scale).finsetCells) hp).trans hInside
  have hLength : Nat.ModEq (M : ℕ) height (M : ℕ) :=
    (Nat.modEq_zero_iff_dvd.mpr hPeriod).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have hReflected := (ArrayBoundary.phaseMatched_symm (dual.periodicRepresentative_phase M)).reflectHeight
    hStage.inputFits hDualFit hLength
  have hDouble : (dual.reflectHeight (M : ℕ)).PhaseMatched M held := by
    refine ⟨rfl, fun p hp => ?_⟩
    change Nat.ModEq (M : ℕ) ((M : ℕ) - ((M : ℕ) - held.height p % (M : ℕ))) (held.height p)
    rw [Nat.sub_sub_self (Nat.mod_lt _ M.pos).le]
    exact ((held.periodicRepresentative_phase M).2 p hp).symm
  refine ⟨ArrayBoundary.phaseMatched_trans hReflected hDouble, rfl, rfl, ?_⟩
  have h := hStage.reflect (2 * lo + (height : ℤ))
  have hTime : 2 * lo + (height : ℤ) - (lo + (height : ℤ)) = lo := by ring
  rw [reflectRegion_movie_extruded, hTime] at h
  exact h

end ContinuousRectangleTilings
