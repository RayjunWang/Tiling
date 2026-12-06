import Theorems.RectangleTilingsFinishLiteralMachineWorld
import Theorems.RectangleTilingsPositiveGroupedMachineCollar
import Theorems.RectangleTilingsPositiveLiteralMachineCollar

/-! Assemble the complete original punctured region with the same
registered external and machine keys on every time slab. -/

set_option autoImplicit false
set_option maxHeartbeats 12500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem finish_registered_literal_machine_world
    {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top H middle gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top (H + middle + H)
      gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S)
    {scale collar center : ℕ} {room : HalfOpenLatticeBox 3} {L R : ArrayBoundary P movie scale}
    (X : FixedOutsideSplitArrayMachine P M movie scale room L R S.time.lo H middle)
    (T : MachineRecodingTiming M S.time.lo H middle collar center)
    (C : LiteralMovieChronology T.left.upper T.right.lower M)
    (hM : ∀ V ∈ P, (V movie : ℕ) ∣ (M : ℕ))
    (hBottom : (M : ℕ) ∣ bottom) (hH : (M : ℕ) ∣ H) (hMiddle : (M : ℕ) ∣ middle)
    (hLen : 0 < H + middle + H) (hRaw : ∀ p ∈ I, (B p).IsNestedIn A)
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    {α β : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    {parkedL : Fin Sₗ.count → PeriodicMovieClip M movie} {parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie}
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hOldLeft : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ T.left.lower ∧
      (YL p).cut ≤ T.left.lower ∧ (YL p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells)
    (hOldRight : ∀ p ∈ E, T.right.upper ≤ (XR p).outgoing.start ∧
      T.right.upper ≤ (YR p).arrival ∧ (YR p).outgoing.footprint.finsetCells ⊆ (projectedLatticeBox A movie).finsetCells) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let keys := (J.disjSum Finset.univ).disjSum (E.disjSum Finset.univ)
    let channel := Sum.elim channelL channelR
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let world := W.wrappedPhysical ∪ streams
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let localL := Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells
    let localR := Finset.univ.biUnion fun p => (D.original p).cells ∪ (D.bridge p).cells
    let closeTime := S.time.lo + ((H + middle : ℕ) : ℤ)
    ∀ owned : ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count)) → Finset (Site 4),
    (∀ p ∈ keys, channel p ⊆ A.finsetCells) →
    (∀ p ∈ keys, channel p ∩ W.wrappedPhysical = owned p) →
    keys.biUnion owned = W.runChannels →
    (keys : Set ((α ⊕ Fin Sₗ.count) ⊕ (β ⊕ Fin Sᵣ.count))).PairwiseDisjoint channel →
    (∀ p ∈ keys, FiniteRegionTiling P (channel p)) →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      (world ∩ extrudedRegion movie (A.lower movie) S.leftHeight base) (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      (world ∩ extrudedRegion movie S.outsideStart S.rightHeight base) S.outsideStart S.rightHeight →
    room.finsetCells ⊆ base → U.footprintSupport ⊆ base →
    Disjoint world (extrudedRegion movie (S.time.lo + (H : ℤ)) middle U.footprintSupport) →
    (∀ p ∈ U.carriers, U.height p + ArrayBoundary.incrementSelected (movie := movie) X.parts.updated p ≤ middle) →
    phys ∪ padL ⊆ base \ room.finsetCells → phys ∪ padR ⊆ base \ room.finsetCells →
    streams ∩ extrudedRegion movie S.time.lo H base = X.forward ∪ extrudedRegion movie S.time.lo H padL →
    streams ∩ extrudedRegion movie closeTime H base = X.backward ∪ extrudedRegion movie closeTime H padR →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ localL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ localR)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys channelL channelR keys channel streams world padL padR localL localR closeTime owned
    hInside hOwner hCover hPair hPositive hStageL hStageR hRoom hTracks hSafe hFit hPadL hPadR hReadL hReadR
    hExteriorL hExteriorR hCollarL hCollarR hCenter
  have hStreams : keys.biUnion channel = streams := by
    ext u
    simp only [streams, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      · exact Or.inr ⟨p, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr hp, hu⟩
  obtain ⟨hCollarReadL, hCollarReadR⟩ := W.literal_registered_machine_collar_residuals X T C hLen hRaw hZero
    J XL YL E XR YR Sₗ Sᵣ F D hCount hLeft hRight hOldLeft hOldRight
  have finish := W.finish_literal_machine_world X T hM hBottom hH hMiddle hLen hRaw hZero
    keys channel owned hInside hOwner hCover hPair hPositive padL padR
  dsimp only at finish
  rw [hStreams] at finish
  exact finish hStageL hStageR hRoom hTracks hSafe hFit hPadL hPadR hReadL hReadR hExteriorL hExteriorR
    (hCollarReadL.symm ▸ hCollarL) hCenter (hCollarReadR.symm ▸ hCollarR)

end ContinuousRectangleTilings.ScheduledMovieRealization
