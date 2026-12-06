import Theorems.RectangleTilingsActualGuardedCapBank
import Theorems.RectangleTilingsUpperCapParkingReadback

/-! The literal upper-cap crossing clears the complete physical inventory of its own window. -/

set_option autoImplicit false
set_option maxHeartbeats 5200000
noncomputable section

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

theorem clear_cap_physical_inventory (p : Fin Z.ports.count) (q : ι)
    (hq : q ∈ physicalCapInventory I A B movie true) :
    (Z.ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) space := by
  cases he : (kind q).isBaseRun
  · have hOwner : (Sum.inl q : ι ⊕ ι) ∈ W.upperCapOwners :=
      Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hq, he⟩)
    exact Z.active_clear p (Sum.inl q) hOwner
  · have hOwner : (Sum.inr q : ι ⊕ ι) ∈ W.upperCapOwners :=
      Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hq, he⟩)
    exact Z.active_clear p (Sum.inr q) hOwner

/-- Both ordinary columns and complete run wrappers in the actual crossing
are covered, including the native columns already present in the cap. -/
theorem clear_crossing_physical_inventory (p : Fin Z.ports.count) (q : ι)
    (hq : q ∈ physicalMovieBandInventory I B movie Rcap.crossing) :
    (Z.ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox q) movie) (min space (lookWidth : ℤ)) := by
  by_cases hCap : q ∈ physicalCapInventory I A B movie true
  · exact (Z.clear_cap_physical_inventory p q hCap).lower_gap (min_le_left _ _)
  · have hLook : q ∈ capLookaheadInventory I A B movie Rcap.crossing true := by
      unfold capLookaheadInventory
      exact (@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mpr ⟨hq, hCap⟩
    have h := (Z.neighbor_clear p q hLook).lower_gap (min_le_right space (lookWidth : ℤ))
    exact (h.symm.mono_endpoints (fun j => ⟨(Y.contains_physical q hLook j).1,
      (Y.contains_physical q hLook j).2.2⟩)).symm

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
