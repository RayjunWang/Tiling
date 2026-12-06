import Theorems.RectangleTilingsOrdinaryFreeOutside

/-! The outside cap streams preserve the original literal physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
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

theorem wholeOutside_no_backward_physical_disjoint
    (hLength : 0 < length) (hNone : S.backwardEvents = ∅) (hSpace : 0 ≤ space)
    (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let base := (projectedLatticeBox A movie).finsetCells
    let kept := Z.channels ∪ extrudedRegion movie S.outsideStart S.finalOutsideWidth Z.capCrossingLanes
    Disjoint (W.wrappedPhysical ∩ extrudedRegion movie S.outsideStart S.rightHeight base) kept := by
  intro base kept
  let cap := W.upperCapOwners.biUnion (fun q => (X.footprint q).finsetCells)
  have hGapCap : S.finalPhysicalBase ⊆ cap := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hI, hNative, hWall⟩ := Finset.mem_filter.mp hp
    have hCap := (mem_physicalCapInventory I A B movie true p).mpr ⟨hI, hWall⟩
    have hOwner : Sum.inl p ∈ W.upperCapOwners :=
      Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hCap, hNative⟩)
    refine Finset.mem_biUnion.mpr ⟨.inl p, hOwner, ?_⟩
    rw [X.owner_exact _ hOwner]
    simpa only [Sum.elim_inl, id_eq, W.physicalBox_eq_native p hNative] using hx
  have hCut := S.finalOutsideCut_eq_collector_of_no_backward hLength hNone
  have hh := S.rightHeight_eq_bootstrap_of_no_backward hLength hNone
  have hz (u : Site 4) (hu : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.outsideStart S.rightHeight base) :
      movie.removeNth u ∈ cap := by
    rw [← hCut, hh] at hu
    by_cases zero : S.finalOutsideWidth = 0
    · have hFace : S.finalOutsideCut = A.upper movie - (top : ℤ) := by
        have h := S.finalOutsideWidth_cast
        rw [zero, Nat.cast_zero] at h
        omega
      rw [zero, Nat.zero_add, hFace, ← X.exact_clip] at hu
      exact ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
    · have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
        have h := S.finalOutsideWidth_cast
        have hp := Int.natCast_pos.mpr (Nat.pos_of_ne_zero zero)
        omega
      rw [← W.finalPhysical_reserve_exact hNest hGap] at hu
      exact hGapCap ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2
  apply Finset.disjoint_left.mpr
  intro u hu hk
  obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.mp (hz u hu)
  have hLane : movie.removeNth u ∈ Z.capCrossingLanes := by
    rcases Finset.mem_union.mp hk with h | h
    · rw [← Z.ports.asPeriodicMovieClip_cover] at h
      obtain ⟨p, _, h⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, ((mem_extrudedRegion _ _ _ _ _).mp h).2.2⟩
    · exact ((mem_extrudedRegion _ _ _ _ _).mp h).2.2
  obtain ⟨p, _, hv⟩ := Finset.mem_biUnion.mp hLane
  have hd := (Z.active_clear p q hq).disjoint_finsetCells hSpace
  rw [X.owner_exact q hq] at hp
  exact Finset.disjoint_left.mp hd hv hp

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput
