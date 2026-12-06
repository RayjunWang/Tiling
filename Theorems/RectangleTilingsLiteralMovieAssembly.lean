import Theorems.RectangleTilingsLiteralMovieChronology
import Theorems.RectangleTilingsOuterCapArrayStage
import Theorems.RectangleTilingsDirectionalCapSlices

/-!
# Exact physical reserve and phase joins for the literal movie

The hypotheses are the local event, stationary and collector compiler
outputs on their actual cells, followed by the arbitrary-height final
cap. The conclusion retains the original physical holes on their exact
supports. No independent inventory balancing or charge erasure is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)

def height : ℕ := (Finset.range C.count).sum (fun k => (C.cell k).width)

theorem height_cast : (C.height : ℤ) = finish - start := C.total_width

theorem height_dvd : (M : ℕ) ∣ C.height := by
  apply Finset.dvd_sum
  intro k hk
  exact C.cell_width_dvd (Finset.mem_range.mp hk)

theorem stageReserve_biUnion (movie : Fin 4) (base : Finset (Site 3))
    (physical : Finset (Site 4)) (channels : ℕ → Finset (Site 4)) :
    (Finset.range C.count).biUnion (fun k => (physical ∩
        extrudedRegion movie (C.cell k).lower (C.cell k).width base) ∪ channels k) =
      (physical ∩ extrudedRegion movie start C.height base) ∪
        (Finset.range C.count).biUnion channels := by
  unfold height
  rw [← C.physicalReserve_biUnion movie base physical]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  aesop

open ProjectedArray

/-- All local joins use the actual outgoing and incoming arrays. The
last height is allowed to have the residue of the ambient height. -/
theorem composeWithFinalCap {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (base : Finset (Site 3)) (physical : Finset (Site 4))
    (input output : ℕ → ArrayBoundary P movie scale)
    (channels : ℕ → Finset (Site 4))
    (capInput : ArrayBoundary P movie scale) (capChannels : Finset (Site 4)) (capHeight : ℕ)
    (hCount : 0 < C.count)
    (hM : ∀ R ∈ P, (R movie : ℕ) ∣ (M : ℕ))
    (hStage : ∀ k < C.count,
      PositiveArrayStage base (input k) (output k)
        ((physical ∩ extrudedRegion movie (C.cell k).lower (C.cell k).width base) ∪ channels k)
        (C.cell k).lower (C.cell k).width)
    (hPhase : ∀ k, k + 1 < C.count →
      ArrayBoundary.PhaseMatched (M : ℕ) (output k) (input (k + 1)))
    (hCap : PositiveArrayStage base capInput (ArrayBoundary.empty P movie scale)
      ((physical ∩ extrudedRegion movie finish capHeight base) ∪ capChannels) finish capHeight)
    (hCapPhase : ArrayBoundary.PhaseMatched (M : ℕ) (output (C.count - 1)) capInput)
    (hPhysical : physical ⊆ extrudedRegion movie start (C.height + capHeight) base) :
    PositiveArrayStage base (input 0) (ArrayBoundary.empty P movie scale)
      (physical ∪ ((Finset.range C.count).biUnion channels ∪ capChannels))
      start (C.height + capHeight) := by
  let n := C.count - 1
  have hn : n + 1 = C.count := by dsimp only [n]; omega
  let reserve (k : ℕ) := (physical ∩
    extrudedRegion movie (C.cell k).lower (C.cell k).width base) ∪ channels k
  obtain ⟨_, initial⟩ := PositiveArrayStage.concat_periodic (M : ℕ) hM
    (fun k => (C.cell k).lower) (fun k => (C.cell k).width) input output reserve n
    (fun k hk => hStage k (by omega))
    (fun k hk => C.cell_width_dvd (by omega))
    (fun k hk => by
      have hw := (C.cell k).width_cast
      rw [C.cell_next (by omega)] at hw
      change (C.cell (k + 1)).lower = (C.cell k).lower + ((C.cell k).width : ℤ)
      omega)
    (fun k hk => hPhase k (by omega))
  have hOrigin : (C.cell 0).lower = start := (C.cell_lower hCount).trans C.origin
  have hKeep := C.stageReserve_biUnion movie base physical channels
  change (Finset.range C.count).biUnion reserve = _ at hKeep
  rw [hn, hOrigin, hKeep] at initial
  change PositiveArrayStage base (input 0)
    ((output n).shiftHeight ((Finset.range n).sum (fun k => (C.cell k).width)))
    ((physical ∩ extrudedRegion movie start C.height base) ∪ (Finset.range C.count).biUnion channels)
    start C.height at initial
  have hElapsed : (M : ℕ) ∣ (Finset.range n).sum (fun k => (C.cell k).width) := by
    apply Finset.dvd_sum
    intro k hk
    exact C.cell_width_dvd (by have h := Finset.mem_range.mp hk; omega)
  have hCap' := hCap
  have hFinish : finish = start + (C.height : ℤ) := by have h := C.height_cast; omega
  rw [hFinish] at hCap'
  have hJoin := initial.appendFinal hCap' hM C.height_dvd
    (hCapPhase.shiftHeight_left hElapsed)
  rw [← hFinish] at hJoin
  have hSlabs := (extrudedRegion_append movie base start C.height capHeight).2
  rw [← hFinish] at hSlabs
  have hRead : (physical ∩ extrudedRegion movie start C.height base) ∪
      (physical ∩ extrudedRegion movie finish capHeight base) = physical := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hv := hPhysical hu
      rw [← hSlabs] at hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
  have hReserve : ((physical ∩ extrudedRegion movie start C.height base) ∪
      (Finset.range C.count).biUnion channels) ∪
      ((physical ∩ extrudedRegion movie finish capHeight base) ∪ capChannels) =
        physical ∪ ((Finset.range C.count).biUnion channels ∪ capChannels) := by
    rw [show ((physical ∩ extrudedRegion movie start C.height base) ∪
      (Finset.range C.count).biUnion channels) ∪
      ((physical ∩ extrudedRegion movie finish capHeight base) ∪ capChannels) =
      ((physical ∩ extrudedRegion movie start C.height base) ∪
      (physical ∩ extrudedRegion movie finish capHeight base)) ∪
      ((Finset.range C.count).biUnion channels ∪ capChannels) by
        simp only [Finset.union_assoc, Finset.union_comm, Finset.union_left_comm], hRead]
  rw [hReserve] at hJoin
  exact hJoin

end LiteralMovieChronology

/-- The literal ambient prism, without a periodicity assumption. -/
theorem literalMovie_ambient_prism (ambient : HalfOpenLatticeBox 4) (movie : Fin 4)
    (start : ℤ) (height : ℕ) (hLo : ambient.lower movie = start)
    (hHi : ambient.upper movie = start + (height : ℤ)) :
    extrudedRegion movie start height (projectedLatticeBox ambient movie).finsetCells = ambient.finsetCells := by
  rw [extrudedRegion_box, extrudedBox_projected_eq_of_normal_endpoints ambient movie start height hLo hHi]

/-- Original admissibility supplies the physical reserve inclusion
needed by the movie assembly; no new physical support is substituted. -/
theorem directionalHoles_subset_literalMovie {ι : Type*} (ambient : HalfOpenLatticeBox 4)
    (holes : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (M g0 B0 G : ℕ) (kind : ι → DirectionalHoleKind movie)
    (hGeom : ∀ p ∈ holes, DirectionalHoleAdmissible ambient (B p) movie M g0 B0 G (kind p))
    (start : ℤ) (height : ℕ) (hLo : ambient.lower movie = start)
    (hHi : ambient.upper movie = start + (height : ℤ)) :
    holes.biUnion (fun p => (B p).finsetCells) ⊆
      extrudedRegion movie start height (projectedLatticeBox ambient movie).finsetCells := by
  rw [literalMovie_ambient_prism ambient movie start height hLo hHi]
  exact Finset.biUnion_subset.mpr fun p hp => (hGeom p hp).nested.finsetCells_subset

end ContinuousRectangleTilings
