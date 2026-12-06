import Theorems.RectangleTilingsStandaloneCapParkedPrefix
import Theorems.RectangleTilingsBackwardCollectorTimedMask

/-! Read the actual standalone cap prefix from the same stable bridges as the inward event chain. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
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

theorem actualCapPrefix_from_standalone_bank_bridges
    {ζ : Type} {J : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3} {parkingGap parkingMargin minWidth : ℕ}
    (parking : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip J obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : parking.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth)
    (hFace : Rcap.window.upper = A.upper movie - (top : ℤ)) (hLeft : S.finalOutsideCut ≤ Rcap.window.lower)
    (hWidth : 0 < minWidth) (hC : 0 < C.height)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ)) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    (Q : ↥(Finset.univ : Finset (Fin Z.ports.count)) → StraightMovieBridge M movie)
    (hCut : ∀ p, (Q p).cut ≤ S.finalOutsideCut) (hArrival : ∀ p, Rcap.window.lower ≤ (Q p).arrival)
    (hFoot : ∀ p, (Q p).outgoing.footprint = (parking.parked p.val).footprint)
    (hOnto : ((Finset.univ.biUnion fun p => (Q p).cells).filter (fun u => Rcap.window.lower ≤ u movie)) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
        (fun u => Rcap.window.lower ≤ u movie)) :
    let base := (projectedLatticeBox A movie).finsetCells
    let held := Z.array.waitingDual M
    let previous := (Finset.univ.biUnion fun p => (D.X p).cells) ∪ (Finset.univ.biUnion fun p => (D.Y p).cells)
    let reserve := previous.filter fun u => -Rcap.window.upper ≤ u movie ∧ u movie < -Rcap.window.lower
    let bridges := (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪ (Finset.univ.biUnion fun p => (Q p).cells)
    let right := extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base
    bridges ⊆ A.finsetCells →
    PositiveArrayStage base held held
      (extrudedRegion movie (-Rcap.window.upper) C.height S.finalPhysicalBase ∪ reserve) (-Rcap.window.upper) C.height →
    ∃ R : ArrayBoundary P movie scale, R.PhaseMatched M Z.array ∧
      PositiveArrayStage base R (ArrayBoundary.empty P movie scale) ((W.wrappedPhysical ∪ bridges) ∩ right)
        S.finalOutsideCut (S.finalOutsideWidth + top) := by
  intro base held previous reserve bridges right hInside hPark
  have hRead := D.backwardCollector_readback_on_outside S.finalOutsideCut
    (by simpa only [neg_neg] using hLeft) Q hCut
    (by simpa only [neg_neg] using hArrival) hFoot (by simpa only [neg_neg] using hOnto)
  simp only [neg_neg] at hRead
  have hFinalEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    have h := S.finalOutsideWidth_cast
    push_cast
    omega
  have hFilter : bridges ∩ right = bridges.filter (fun u => S.finalOutsideCut ≤ u movie) := by
    ext u
    simp only [right, Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
    refine ⟨fun ⟨hb, hStart, _, _⟩ => ⟨hb, hStart⟩, fun ⟨hb, hStart⟩ => ?_⟩
    have hu := A.mem_finsetCells_iff u |>.mp (hInside hb)
    have hBase : movie.removeNth u ∈ base := ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr
      (fun j => hu (movie.succAbove j))
    exact ⟨hb, hStart, by rw [hFinalEnd]; exact (hu movie).2, hBase⟩
  obtain ⟨R, hPhase, hStage⟩ := Z.actualCapPrefix_after_standalone_parking parking C hCount D hFace hLeft hWidth hC
    hM hNest hPark
  refine ⟨R, hPhase, ?_⟩
  rw [Finset.union_inter_distrib_right, hFilter, hRead]
  exact hStage

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

