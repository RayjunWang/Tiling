import Theorems.RectangleTilingsNoEventOutsideMachineInput
import Theorems.RectangleTilingsTerminalStreamCharge

/-! The actual upper-cap source charge is unchanged by its stationary approach. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace UpperCapRecodingWindow

theorem no_clusters_standalone {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (U : UpperCapRecodingWindow S) (empty : S.clusters = ∅) :
    U.window.upper = A.upper movie - (top : ℤ) ∧ U.crossing.width = 0 ∧
    S.time.lo + (length : ℤ) ≤ U.window.lower := by
  have h : U.window.upper = A.upper movie - (top : ℤ) := by
    rcases U.location with ⟨h, _⟩ | ⟨C, hC, _⟩
    · exact h
    · exact (Finset.notMem_empty _ (empty ▸ hC)).elim
  have hd := U.crossing.width_cast
  change (U.crossing.width : ℤ) = A.upper movie - (top : ℤ) - U.window.upper at hd
  exact ⟨h, by omega, U.after_collector⟩

end UpperCapRecodingWindow

namespace ScheduledMovieRealization.UpperCapMachineOutput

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

/-- Extending the same original cap streams to the collector seam
changes neither the true original charge nor the finite source count. -/
theorem noBackwardOutsidePorts_trueCharge
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ i, (T i : ℕ) ∣ (M : ℕ))
    (hLength : 0 < length) (hNo : S.backwardEvents = ∅) (hGuard : 0 ≤ guard) :
    finiteRegionCharge P (Z.channels ∪ extrudedRegion movie S.outsideStart S.finalOutsideWidth Z.capCrossingLanes) =
      finiteRegionCharge P Z.channels := by
  let span := extrudedRegion movie S.outsideStart S.finalOutsideWidth Z.capCrossingLanes
  have hCut := S.finalOutsideCut_eq_collector_of_no_backward hLength hNo
  have hEnd : S.outsideStart + (S.finalOutsideWidth : ℤ) = A.upper movie - (top : ℤ) := by
    rw [S.finalOutsideWidth_cast, hCut]
    ring
  have hd : Disjoint Z.channels span := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    rw [← Z.ports.cover] at hu
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have h := ((Z.ports.box p).mem_finsetCells_iff _).mp hp movie
    have hFace : (Z.ports.box p).lower movie = A.upper movie - (top : ℤ) := Z.ports.on_face p
    have h' := (mem_extrudedRegion _ _ _ _ _).mp hv
    omega
  have hz : finiteRegionCharge P span = 0 := by
    rw [show span = extrudedRegion movie S.outsideStart S.finalOutsideWidth
      (Finset.univ.biUnion fun p => (Z.ports.footprint p).finsetCells) from rfl, extrudedRegion_biUnion]
    unfold finiteRegionCharge
    rw [Finset.sum_biUnion (fun p _ q _ hne => extrudedRegion_disjoint movie _ _
      ((Z.port_pair hne).disjoint_finsetCells hGuard))]
    exact Finset.sum_eq_zero fun p _ =>
      (Z.ports.asPeriodicMovieClip p).periodic_extrusion_charge_zero hP hM S.outsideStart
        S.finalOutsideWidth S.finalOutsideWidth_dvd
  rw [finiteRegionCharge_union _ _ _ hd, hz, add_zero]

end ScheduledMovieRealization.UpperCapMachineOutput
end ContinuousRectangleTilings
