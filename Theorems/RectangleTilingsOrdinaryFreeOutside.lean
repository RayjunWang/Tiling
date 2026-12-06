import Theorems.RectangleTilingsGenuineUpperCapBootstrap
import Theorems.RectangleTilingsInitialOutsideEventReadback
import Theorems.RectangleTilingsScheduledOutsideArrayBalance
import Theorems.RectangleTilingsExactMovieChannelCharges

/-! The literal collector joins directly to a cap on a side with no events. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ} {upper bound : ℕ} {cells : Finset (Site 4)}

/-- Extend a backward port to an earlier literal plane along its same
periodic projected footprint. The original port remains the upper
piece, and no other port or array position changes. -/
def extendBackward (X : LiteralMoviePorts M movie face upper bound false cells)
    (gap : ℕ) (hPair : Pairwise fun p q => Disjoint (X.footprint p).finsetCells (X.footprint q).finsetCells) :
    LiteralMoviePorts M movie (face - (gap : ℤ)) (gap + upper) bound false
      (cells ∪ extrudedRegion movie (face - (gap : ℤ)) gap
        (Finset.univ.biUnion fun p => (X.footprint p).finsetCells)) where
  count := X.count
  count_le := X.count_le
  box := fun p => extrudedBox movie (face - (gap : ℤ)) (gap + X.movieWidth p) (X.footprint p)
  normal := X.normal
  normal_ne := X.normal_ne
  normal_pos := by
    intro p
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (X.normal_ne p)
    rw [← hj, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have hp := X.normal_pos p
    rw [← hj] at hp
    exact hp
  periodic := by
    intro p
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (X.normal_ne p)
    rw [← hj, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    have hp := X.periodic p
    rw [← hj] at hp
    exact hp
  transverse := by
    intro p j hj
    by_cases he : j = movie
    · subst j
      obtain ⟨h, h'⟩ := X.movieWidth_pos_le p
      rw [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
      exact ⟨Int.natCast_pos.mpr (h.trans_le (Nat.le_add_left _ _)), Int.ofNat_le.mpr (Nat.add_le_add_left h' _)⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
      have hh := X.transverse p (movie.succAbove k) hj
      rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact ⟨hh.1, hh.2.trans (Int.ofNat_le.mpr (Nat.le_add_left _ _))⟩
  on_face := by simp [extrudedBox]
  disjoint := by
    intro p q hpq
    rw [← extrudedRegion_box, ← extrudedRegion_box]
    apply Finset.disjoint_left.mpr
    intro x hp hq
    exact Finset.disjoint_left.mp (hPair hpq)
      ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hq).2.2
  cover := by
    have hPiece (p : Fin X.count) :
        (extrudedBox movie (face - (gap : ℤ)) (gap + X.movieWidth p) (X.footprint p)).finsetCells =
          (X.box p).finsetCells ∪ extrudedRegion movie (face - (gap : ℤ)) gap (X.footprint p).finsetCells := by
      rw [← extrudedRegion_box, ← (extrudedRegion_append movie (X.footprint p).finsetCells
        (face - (gap : ℤ)) gap (X.movieWidth p)).2, Finset.union_comm,
        sub_add_cancel, extrudedRegion_box]
      have hb : extrudedBox movie face (X.movieWidth p) (X.footprint p) = X.box p := by
        have h := X.asPeriodicMovieClip_box p
        change extrudedBox movie (X.asPeriodicMovieClip p).start (X.movieWidth p) (X.footprint p) = X.box p at h
        simpa only [X.asPeriodicMovieClip_endpoints p, Bool.false_eq_true, if_false] using h
      rw [hb]
    simp_rw [hPiece]
    rw [Finset.biUnion_union, X.cover, extrudedRegion_biUnion]

end ProjectedArray.LiteralMoviePorts

namespace ScheduledDirectionalMovie

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  (S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K)

theorem finalOutsideCut_eq_collector_of_no_backward (hLength : 0 < length) (h : S.backwardEvents = ∅) :
    S.finalOutsideCut = S.outsideStart := by
  rcases S.finalOutsideCut_collector_or_last_backward hLength with he | ⟨c, hc, _⟩
  · exact he
  · exact (Finset.notMem_empty c (h ▸ hc)).elim

theorem leftHeight_eq_bootstrap_of_no_forward (hLength : 0 < length)
    (h : ∀ c ∈ S.clusters, S.towardCollector c ≠ true) :
    S.leftHeight = bottom + S.initialOutsideWidth := by
  have hc := (S.initialOutsideCut_eq_collector_iff_no_forward hLength).mpr h
  have hl := S.leftHeight_end
  have ho := S.initialBootstrap_end
  omega

theorem rightHeight_eq_bootstrap_of_no_backward (hLength : 0 < length) (h : S.backwardEvents = ∅) :
    S.rightHeight = S.finalOutsideWidth + top := by
  have hc := S.finalOutsideCut_eq_collector_of_no_backward hLength h
  have hl := S.rightHeight_end
  have ho := S.finalOutsideWidth_cast
  omega

end ScheduledDirectionalMovie

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem wholeOutside_of_no_forward_events {scale : ℕ}
    (hLength : 0 < length) (hNone : ∀ c ∈ S.clusters, S.towardCollector c ≠ true)
    (hBottom : 0 < bottom) (hPeriod : (M : ℕ) ∣ bottom)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let base := (projectedLatticeBox A movie).finsetCells
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      (W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) bottom base) (A.lower movie) bottom →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) ∪ ∅)
      (A.lower movie) S.leftHeight := by
  intro base hCap
  simpa only [S.leftHeight_eq_bootstrap_of_no_forward hLength hNone, Finset.union_empty] using
    W.bootstrap_from_actualBottomCap hBottom hPeriod hM hNest hCap

namespace UpperCapMachineOutput

variable {W} {κ : Type} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {Rcap : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X Rcap regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

/-- On the side with no backward event, the genuine cap seed reaches
the exact collector cut directly. The same original outlets continue
through the gap and retain a literal periodic normal. -/
theorem wholeOutside_of_no_backward_events
    (hLength : 0 < length) (hNone : S.backwardEvents = ∅) (hTop : 0 < top)
    (hGuard : 0 ≤ guard)
    (hM : ∀ T ∈ P, (T movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A) :
    let base := (projectedLatticeBox A movie).finsetCells
    let kept := Z.channels ∪ extrudedRegion movie S.outsideStart S.finalOutsideWidth Z.capCrossingLanes
    ∃ input : ArrayBoundary P movie scale,
      input.PhaseMatched M Z.array ∧ input.carriers = Z.array.carriers ∧
      input.footprintSupport = Z.array.footprintSupport ∧
      PositiveArrayStage base input (ArrayBoundary.empty P movie scale)
        ((W.wrappedPhysical ∩ extrudedRegion movie S.outsideStart S.rightHeight base) ∪ kept)
        S.outsideStart S.rightHeight ∧
      ∃ Ports : LiteralMoviePorts M movie S.outsideStart (S.finalOutsideWidth + (aperture + (M : ℕ))) portBound false kept,
        Ports.count = Z.ports.count ∧
        regionChargeToArrayLaurent P M movie (finiteRegionCharge P kept) = 0 := by
  intro base kept
  have hCut := S.finalOutsideCut_eq_collector_of_no_backward hLength hNone
  have hh := S.rightHeight_eq_bootstrap_of_no_backward hLength hNone
  obtain ⟨input, hp, hk, hSupp, _, hStage⟩ := Z.bootstrap_actualUpperCap hTop hNest hM
  have hFace : (A.upper movie - (top : ℤ)) - (S.finalOutsideWidth : ℤ) = S.outsideStart := by
    rw [S.finalOutsideWidth_cast, hCut]
    ring
  let Q := Z.ports.extendBackward S.finalOutsideWidth (fun p q hn => (Z.port_pair hn).disjoint_finsetCells hGuard)
  have hPort : ∃ Ports : LiteralMoviePorts M movie ((A.upper movie - (top : ℤ)) - (S.finalOutsideWidth : ℤ))
      (S.finalOutsideWidth + (aperture + (M : ℕ))) portBound false
      (Z.channels ∪ extrudedRegion movie ((A.upper movie - (top : ℤ)) - (S.finalOutsideWidth : ℤ))
        S.finalOutsideWidth Z.capCrossingLanes), Ports.count = Z.ports.count := ⟨Q, rfl⟩
  rw [hFace] at hPort
  obtain ⟨ports, hCount⟩ := hPort
  refine ⟨input, hp, hk, hSupp, ?_, ports, hCount, ports.mapped_literal_charge_zero⟩
  simpa only [hCut, hh, kept] using hStage

end UpperCapMachineOutput
end ScheduledMovieRealization
end ContinuousRectangleTilings
