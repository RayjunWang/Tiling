import Theorems.RectangleTilingsPreselectedTimedSourceBatch
import Theorems.RectangleTilingsPositiveTimedNativeBatch
import Theorems.RectangleTilingsGuardedSharedBankCap
import Theorems.RectangleTilingsGuardedSharedBankCapFar
import Theorems.RectangleTilingsUniformRealizedUpperCap
import Theorems.RectangleTilingsRealizedUpperCapLookahead
import Theorems.RectangleTilingsAttachedCapReservedChart
import Theorems.RectangleTilingsCapWithFixedParkingBank

/-! Contracts of the independently compiled stages used by the single
cap startup budget. Each contract names the actual local data it consumes. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

def ActualCapTimedBankCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minWidth slot transverse : ℕ) : Prop :=
    ∀ {ι κ ν : Type} [Fintype ν] {mesh : ℕ+} {phase : Site 3} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
      (L : PreselectedTransverseLanes mesh phase A I J O side gap margin)
      (key : ν ↪ ι) (source : ν → PeriodicMovieClip M movie) (hKey : ∀ p, key p ∈ I)
      (W : EventInterval) (arrival : ℤ) (slack upper : ℕ),
    0 < Fintype.card ν → Fintype.card ν * slot ≤ W.width → (M : ℕ) ∣ W.width →
    W.upper ≤ arrival → W.upper ≡ arrival [ZMOD (M : ℤ)] →
    upper + (M : ℕ) + 2 * slack ≤ side → gap ≤ slack →
    (∀ p, (source p).start + ((source p).width : ℤ) ≤ W.lower ∧
      (source p).start + ((source p).width : ℤ) ≡ W.lower [ZMOD (M : ℤ)]) →
    (∀ p, (source p).footprint.IsNestedIn A) →
    (∀ p j, (source p).footprint.lower j < (source p).footprint.upper j) →
    (∀ p j, j ≠ (source p).normal →
      (transverse : ℤ) ≤ (source p).footprint.upper j - (source p).footprint.lower j ∧
      (source p).footprint.upper j - (source p).footprint.lower j ≤ (upper : ℤ)) →
    (∀ p q, q ∈ I → ∀ n, Disjoint (L.box (q, n)).finsetCells (source p).footprint.finsetCells) →
    ∃ R : FixedRunParking M movie A (Finset.univ : Finset ν) source J O gap margin,
    ∃ C : LiteralMovieChronology W.lower W.upper M, ∃ hCount : C.count = (Finset.univ : Finset ν).card,
    Nonempty (FixedRunParking.UnaryParkingConnectors (P := P) R C hCount arrival minWidth) ∧
      (∀ p, (R.parked p).footprint.IsNestedIn (L.box (key p, (source p).normal))) ∧
      (∀ p, R.shift p = (L.pullbackKeys Finset.univ key (fun q _ => hKey q)).sourceShift slack source p) ∧
      (∀ k < C.count, slot ≤ (C.cell k).width)

def ActualCapPositiveParkingCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) : Prop :=
    ∀ {ι κ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale),
    clearance ≤ margin → sourceGap ≤ gap → I.Nonempty → I.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ (physical ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height physical ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height

def ActualCapEmitterCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (aperture pad : ℕ) (guard : ℤ) (capHeight : ℕ) (radius : ℤ) (scale capCount coarse arrayBound portBound arrayGap : ℕ) (space : ℤ) (roomFloor : ℕ) : Prop :=
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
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
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (∀ j, 4 * (pad : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0)

def ActualCapNativeColumnCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (pad : ℕ) (radius : ℤ) (topFloor : ℕ) : Prop :=
    ∀ g0 B0 reserveWidth coarse : ℕ, ∀ space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S),
      topFloor ≤ top → top < g0 → W.expansion = reserveWidth →
      (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
      Nonempty (ScheduledMovieRealization.UpperCapCollars W pad coarse width radius space)

def ActualCapLookaheadCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse)))

def ActualCapAttachedChartCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ {ι κ θ : Type} {movie : Fin 4} {base : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie base I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
      {bankSide bankGap bankMargin : ℕ}
      (L : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
        bankOwners bankObstacle bankSide bankGap bankMargin)
      {events side width depth margin outerMargin guard : ℕ} {J : Finset θ} {O : θ → HalfOpenLatticeBox 3}
      (G : SharedMovieEndpointGrid M events base J O side width depth margin outerMargin guard)
      (event : Fin events) (reverse : Bool) (padding : ℕ) (tag : MovieEndpointTag M events),
    let bank := (Finset.univ : Finset (Unit × Fin 3))
    let added := bank.disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    let E := Sum.elim L.box (G.eventRoomEnvelope event reverse padding)
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space → 0 < coarse →
    6 * coarse + 1 + 2 * padding ≤ margin → 4 * coarse ≤ outerMargin →
    large ≤ side + 2 * padding → 2 * space ≤ ((side + 2 * padding : ℕ) : ℤ) →
    (M : ℕ) ∣ side → (M : ℕ) ∣ padding →
    large ≤ bankSide → 2 * space ≤ (bankSide : ℤ) → (M : ℕ) ∣ bankSide →
    (∀ j, (large : ℤ) ≤ base.upper j - base.lower j ∧ 2 * space ≤ base.upper j - base.lower j) →
    0 < bankMargin → 4 * coarse ≤ bankMargin → 6 * coarse + 1 ≤ bankGap →
    (∀ p ∈ I, G.machine.SeparatedBy (X.outer p) (6 * (coarse : ℤ) + 1)) →
    (∀ q : Unit × Fin 3, G.machine.SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q : Unit × Fin 3, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    tag.1 ≠ some event →
    ∃ blank : (Unit × Fin 3) ⊕ Fin (M : ℕ) → HalfOpenLatticeBox 3,
    ∃ C : MixedCapCollars P M movie base (I.disjSum added) (Sum.elim F blank) start height pad coarse radius space,
      added.card = 3 + (M : ℕ) ∧
      (I.disjSum added).biUnion (fun p => ((Sum.elim F blank) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, C.outer (.inl p) = X.outer p) ∧
      (∀ q, C.outer (.inr q) = E q) ∧
      (∀ (q : ↥added), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) ∧
      (∀ p : ↥I, (C.collars ⟨.inl p.val, Finset.inl_mem_disjSum.mpr p.property⟩).count = (X.collars p).count) ∧
      (∀ p ∈ I.disjSum added, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1))

def ActualCapStandaloneChartCompiler (P : Finset (Box 4)) (M : ℕ+) (cutoff : ℕ) : Prop :=
    ∀ {ι τ κ : Type} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie A I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {keys : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
      {side gap margin : ℕ} (L : PreselectedTransverseLanes mesh phase A keys J O side gap margin),
    let bank := keys.product (Finset.univ : Finset (Fin 3))
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space →
    large ≤ side → 2 * space ≤ (side : ℤ) →
    (∀ j, (large : ℤ) ≤ A.upper j - A.lower j ∧ 2 * space ≤ A.upper j - A.lower j) →
    (M : ℕ) ∣ side → 0 < margin → 4 * coarse ≤ margin → 6 * coarse + 1 ≤ gap →
    (∀ p ∈ I, ∀ q ∈ bank, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    ∃ emptyHole : τ × Fin 3 → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie A (I.disjSum bank) (Sum.elim F emptyHole) start height pad coarse radius space,
      (I.disjSum bank).biUnion (fun p => ((Sum.elim F emptyHole) p).finsetCells) =
        I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ q, Y.outer (.inr q) = L.box q) ∧
      (∀ q (hq : q ∈ bank), (Y.collars ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩).count = 0) ∧
      (∀ q : ↥I, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count) ∧
      (∀ q ∈ bank, (emptyHole q).finsetCells = ∅)

def ActualCapPositiveParkingCompilerWithFixed (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) : Prop :=
    ∀ {ι κ σ : Type} {A : HalfOpenLatticeBox 3} {I : Finset ι}
      {source : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
      {gap margin : ℕ} {start finish : ℤ}
      (F : FixedRunParking M movie A I source J obstacle gap margin)
      (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
      (E : F.UnaryParkingConnectors (P := P) C hCount finish minWidth)
      (_residue : Site 3) (active : Finset κ) (physical : Finset (Site 3))
      {scale : ℕ} (held : ArrayBoundary P movie scale)
      (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie) (registered : σ → κ),
    let fixedRaw := fixed.biUnion (fun q => (fixedClip q).footprint.finsetCells)
    clearance ≤ margin → sourceGap ≤ gap → I.card + fixed.card ≤ sourceCount → active.card ≤ nativeCount → active ⊆ J →
    (∀ q ∈ I, StationaryUnaryRod A (source q) C₀ rawBound clearance) →
    (∀ q ∈ I, let j := (source q).normal
      ((source q).footprint.lower j = A.lower j ∨ (source q).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (source q).footprint.upper j - (source q).footprint.lower j) →
    (∀ q ∈ I, ∀ j ≠ (source q).normal, (minimumPort : ℤ) ≤
      (source q).footprint.upper j - (source q).footprint.lower j) →
    ((I : Set ι).Pairwise fun q u => (source q).footprint.SeparatedBy (source u).footprint (separation : ℤ)) →
    (∀ q ∈ I, ∀ j ∈ J, (source q).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ u ∈ fixed, StationaryUnaryRod A (fixedClip u) C₀ rawBound clearance) →
    (∀ u ∈ fixed, let j := (fixedClip u).normal
      ((fixedClip u).footprint.lower j = A.lower j ∨ (fixedClip u).footprint.upper j = A.upper j) →
      ((pad + (M : ℕ) : ℕ) : ℤ) ≤ (fixedClip u).footprint.upper j - (fixedClip u).footprint.lower j) →
    (∀ u ∈ fixed, registered u ∈ J ∧ obstacle (registered u) = (fixedClip u).footprint) →
    ((fixed : Set σ).Pairwise fun u v => (fixedClip u).footprint.SeparatedBy (fixedClip v).footprint (sourceGap : ℤ)) →
    (∀ u ∈ fixed, ∀ j ∈ active, (fixedClip u).footprint.SeparatedBy (obstacle j) (sourceGap : ℤ)) →
    (∀ k < C.count, slotNeed ≤ (C.cell k).width) → (M : ℕ) ≤ C.height →
    (∀ p ∈ held.carriers, held.height p ≤ (M : ℕ)) →
    (∀ j, (room : ℤ) ≤ A.upper j - A.lower j) →
    (∀ i ∈ active, (obstacle i).IsNestedIn A) →
    (∀ i ∈ active, ∀ j, (minimumPhysical : ℤ) ≤ (obstacle i).upper j - (obstacle i).lower j ∧
      (obstacle i).upper j - (obstacle i).lower j ≤ (physicalBound : ℤ)) →
    (∀ i ∈ active, ∀ j, ((obstacle i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (obstacle i).lower j - A.lower j) ∧
      ((obstacle i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (obstacle i).upper j)) →
    ((active : Set κ).Pairwise fun i j => (obstacle i).SeparatedBy (obstacle j) (nativeGuard : ℤ)) →
    (active.biUnion fun q => (obstacle q).finsetCells) = physical ∪ held.footprintSupport →
    Disjoint physical held.footprintSupport →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (A.finsetCells \ ((physical ∪ fixedRaw) ∪ held.footprintSupport)) = 0 →
    PositiveArrayStage A.finsetCells held held
      (extrudedRegion movie start C.height (physical ∪ fixedRaw) ∪ E.literalBridgeCells.filter (fun u => start ≤ u movie ∧ u movie < finish))
      start C.height

theorem ActualCapPositiveParkingCompilerWithFixed.withoutFixed (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room : ℕ) :
    ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room →
      ActualCapPositiveParkingCompiler P M movie minimumPort minimumPhysical C₀ rawBound minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room := by
  intro solve
  intro ι κ A I source J obstacle gap margin start finish F C hCount E residue active physical scale held
    hMargin hGap hSome hCounts hNativeCount hActive hRod hContact hPortWide hPair hSourceRaw
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis hZero
  obtain ⟨p, _⟩ := hSome
  let fixed : Finset κ := ∅
  let emptyClip : κ → PeriodicMovieClip M movie := fun _ => source p
  have hTile := solve F C hCount E residue active physical held fixed emptyClip id
    hMargin hGap (by simpa only [fixed, Finset.card_empty, Nat.add_zero] using hCounts) hNativeCount hActive
    hRod hContact hPortWide hPair hSourceRaw
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim) (fun u hu => (Finset.notMem_empty u hu).elim)
    (fun u hu => (Finset.notMem_empty u hu).elim)
    hSlots hHeight hHeldHeight hRoom' hNest hSize hWall hNativePair hRead hDis
    (by simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hZero)
  simpa only [fixed, Finset.biUnion_empty, Finset.union_empty] using hTile

def ActualCapEmitterFarCompiler (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (aperture pad : ℕ) (guard : ℤ) (capHeight : ℕ) (radius : ℤ) (scale capCount coarse arrayBound portBound arrayGap : ℕ) (space : ℤ) (far roomFloor : ℕ) : Prop :=
    ∀ {ι κ ζ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (T : UpperCapRecodingWindow S)
      {capWidth : ℕ} (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
      (Y : ScheduledMovieRealization.UpperCapLookahead X T regularGuard lookWidth lookReach)
      (bank : Finset ζ) (blank : ζ → HalfOpenLatticeBox 3)
      (C : MixedCapCollars P M movie (projectedLatticeBox A movie)
        (Y.owners.disjSum bank) (Sum.elim Y.footprint blank)
        (A.upper movie - (top : ℤ)) top pad coarse radius space)
      (events side width depth margin outerMargin reserveGap : ℕ)
      (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J obstacle side width depth margin outerMargin reserveGap),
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
    (∀ (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (C.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = 0) →
    (∀ (q : ↥bank), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) →
    4 * coarse ≤ outerMargin →
    (∀ j, (coarse : ℤ) ≤ base.upper j - base.lower j) →
    (far ≤ pad ∨ far ≤ outerMargin) →
    (∀ j, 2 * (far : ℤ) + 2 * ((max pad far : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j) →
    (∀ (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count), let j := (C.collars q).normal p
      (far : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
      (far : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j) →
    (∀ p ∈ Y.owners.disjSum bank, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) →
    ∃ Z : ScheduledMovieRealization.UpperCapMachineOutput Y scale aperture arrayBound portBound guard obstacle J
      ((M : ℕ) + 1) ((M : ℕ) + 1) width depth side margin arrayGap reserveGap n row col,
      Z.machine = G.machine ∧
      0 < Z.ports.count ∧
      (∀ p ∈ Z.array.carriers, (arrayFootprint movie (Z.array.atom p) scale).IsNestedIn (G.room tag)) ∧
      ((Z.array.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
        (arrayFootprint movie (Z.array.atom p) scale).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) (arrayGap : ℤ)) ∧
      (∀ p q, q ∈ Z.array.carriers →
        (Z.ports.footprint p).SeparatedBy (arrayFootprint movie (Z.array.atom q) scale) space) ∧
      (∀ p q, q ∈ bank → (Z.ports.footprint p).SeparatedBy (C.outer (.inr q)) 0) ∧
      (∀ p, let c := Z.ports.orientedParkingClip p
        (far : ℤ) ≤ c.footprint.lower c.normal - base.lower c.normal ∨
        (far : ℤ) ≤ base.upper c.normal - c.footprint.upper c.normal)

theorem ActualCapEmitterFarCompiler.withoutFar
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {aperture pad : ℕ} {guard : ℤ}
    {capHeight : ℕ} {radius : ℤ} {scale capCount coarse arrayBound portBound arrayGap : ℕ} {space : ℤ} {roomFloor : ℕ}
    (emit : ActualCapEmitterFarCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space pad roomFloor) :
    ActualCapEmitterCompiler P M movie aperture pad guard capHeight radius scale capCount
      coarse arrayBound portBound arrayGap space roomFloor := by
  intro ι κ ζ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W T capWidth X
    regularGuard lookWidth lookReach Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
    base tag n e row col hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase hSpan hClear
  have hSpan' (j) : 2 * (pad : ℤ) + 2 * ((max pad pad : ℕ) : ℤ) + (M : ℤ) ≤ base.upper j - base.lower j := by
    simp only [max_self]
    have h := hSpan j
    omega
  have hFar (q : ↥(Y.owners.disjSum bank)) (p : Fin (C.collars q).count) :
      let j := (C.collars q).normal p
      (pad : ℤ) ≤ ((C.collars q).box p).lower j - base.lower j ∨
        (pad : ℤ) ≤ base.upper j - ((C.collars q).box p).upper j := by
    intro j
    have h := (C.port_wall q p).1
    exact Or.inl (by change base.lower j + (pad : ℤ) ≤ ((C.collars q).box p).lower j at h; omega)
  obtain ⟨Z, hMachine, hPos, hHeld, hPair, hOldNew, hBank, _⟩ :=
    emit W T X Y bank blank C events side width depth margin outerMargin reserveGap J obstacle G
      hCount hSide hRoom hTop hRead hOld hOldZero hBankZero hOuter hBase (Or.inl le_rfl) hSpan' hFar hClear
  exact ⟨Z, hMachine, hPos, hHeld, hPair, hOldNew, hBank⟩
end ContinuousRectangleTilings
