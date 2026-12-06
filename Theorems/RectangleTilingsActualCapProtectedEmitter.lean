import Theorems.RectangleTilingsActualCapStartupContracts
import Theorems.RectangleTilingsActualCapNativeFarMargins

/-! Emit the actual upper cap from its reserved chart, using native
owner readback to establish the late collector far margin. -/

set_option autoImplicit false
set_option maxHeartbeats 8600000
noncomputable section

namespace ContinuousRectangleTilings.ActualCapEmitterFarCompiler

open ProjectedArray
open scoped Classical

theorem emitActualProtected
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad capHeight : ℕ} {guard radius : ℤ}
    {scale capCount coarse arrayBound portBound arrayGap : ℕ} {space : ℤ} {far roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space far roomFloor)
    {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
    {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
    {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
    (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
    (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
    (C : MixedCapCollars P M movie (projectedLatticeBox A movie) (Y.owners.disjSum bank)
      (Sum.elim Y.footprint blank) (A.upper movie - (top : ℤ)) top pad coarse radius space)
    {events side width depth margin outerMargin reserveGap : ℕ}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap)
    {minimum bound clearance : ℕ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p)) :
    let base := projectedLatticeBox A movie
    let tag := upperCapEndpointTag M events top
    let n := Fintype.card (MovieEndpointTag M events)
    let e := (Fintype.equivFin (MovieEndpointTag M events)).symm
    let row := movieEndpointRow ∘ e
    let col := movieEndpointColumn ∘ e
    2 * I.card + bank.card ≤ capCount → 0 < side → roomFloor ≤ side → capHeight ≤ top →
    ((Y.owners.disjSum bank).biUnion (fun p => ((Sum.elim Y.footprint blank) p).finsetCells) =
      Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) →
    (∀ p, C.outer (.inl p) = Y.chart.outer p) →
    (∀ q : ↥Y.owners, (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (Y.chart.collars q).count) →
    (∀ q : ↥bank, (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin → far ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 2 * (far : ℤ) + (bound : ℤ) + 2 * ((capWidth + 4 * coarse + W.expansion : ℕ) : ℤ) ≤
      base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧ 0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers → (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal) := by
  intro base tag n e row col hCount hSide hRoom hTop hRead hOuter hOld hBlank hGrid hFar hBase hSpan hNative hRoomClear
  exact emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    hCount hSide hRoom hTop hRead hOuter (fun q hq => (hOld q).trans hq) hBlank hGrid hBase (Or.inr hFar) hSpan
    (Y.chart_actual_native_far bank blank C hGeom hNative hOuter hOld hBlank) hRoomClear

end ContinuousRectangleTilings.ActualCapEmitterFarCompiler
