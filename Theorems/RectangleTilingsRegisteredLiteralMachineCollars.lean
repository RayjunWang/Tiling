import Theorems.RectangleTilingsRegisteredLiteralMachineCenter
import Theorems.RectangleTilingsLiteralMachineCollars

/-! Both unary collar reserves are exact restrictions of the same complete
external and machine channels used in the registered center. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical

theorem forward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).arrival = (C.cell (actualCollectorReceive Y p)).lower)
    (hWidth : (Y p).arrivalWidth ≤ (C.cell (actualCollectorReceive Y p)).width) :
    left ≤ (Y p).arrival ∧ (Y p).arrival + ((Y p).arrivalWidth : ℤ) ≤ right := by
  let k := actualCollectorReceive Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).incoming.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).arrivalWidth : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).arrival = (C.cell k).lower at hTime
  omega

theorem backward_bridge_bounds {α : Type} {M : ℕ+} {movie : Fin 4} {left right : ℤ}
    (C : LiteralMovieChronology left right M) (hCount : C.count = 3 * (M : ℕ))
    (Y : α → StraightMovieBridge M movie) (p : α)
    (hTime : (Y p).cut = (C.cell (actualCollectorEmit Y p)).upper)
    (hWidth : (Y p).outgoing.width ≤ (C.cell (actualCollectorEmit Y p)).width) :
    left ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ right := by
  let k := actualCollectorEmit Y p
  have hk : k < C.count := hCount.symm ▸ (collectorPhaseIndex M (Y p).outgoing.phaseGroup).isLt
  have hSlab := C.cell_bounds hk
  have hSize := (C.cell k).width_cast
  have hWidth' : ((Y p).outgoing.width : ℤ) ≤ (C.cell k).width := Int.ofNat_le.mpr hWidth
  change (Y p).cut = (C.cell k).upper at hTime
  have hCut : (Y p).outgoing.start + ((Y p).outgoing.width : ℤ) = (C.cell k).upper := hTime
  exact ⟨by omega, hTime.trans_le hSlab.2⟩

private theorem biUnion_channels {α : Type} {M : ℕ+} {movie : Fin 4} (J : Finset α)
    (X Y : α → StraightMovieBridge M movie) :
    (J.biUnion fun p => (X p).cells ∪ (Y p).cells) =
      (J.biUnion fun p => (X p).cells) ∪ (J.biUnion fun p => (Y p).cells) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, and_or_left, exists_or]

theorem machine_channel_union {α μ : Type} [Fintype μ] {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (X Y : α → StraightMovieBridge M movie) (U V : μ → StraightMovieBridge M movie) :
    ((J.disjSum Finset.univ).biUnion (Sum.elim (fun p => (X p).cells ∪ (Y p).cells)
      (fun p => (U p).cells ∪ (V p).cells))) =
    ((J.biUnion fun p => (X p).cells) ∪ (J.biUnion fun p => (Y p).cells)) ∪
      ((Finset.univ.biUnion fun p => (U p).cells) ∪ (Finset.univ.biUnion fun p => (V p).cells)) := by
  rw [← biUnion_channels J X Y, ← biUnion_channels (Finset.univ : Finset μ) U V]
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p | p, hp, hu⟩
    · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
    · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
  · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
    · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
    · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩

theorem literal_registered_machine_collar_residuals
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
    let free := base \ X.parts.middleInput.footprintSupport
    let physical := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    let localL := Finset.univ.biUnion fun p => (F.original p).cells ∪ (F.bridge p).cells
    let localR := Finset.univ.biUnion fun p => (D.original p).cells ∪ (D.bridge p).cells
    (extrudedRegion movie T.left.lower T.left.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie T.left.lower T.left.width free \
        (extrudedRegion movie T.left.lower T.left.width (physical ∪ padL) ∪ localL)) ∧
    (extrudedRegion movie T.right.lower T.right.width free \ (W.wrappedPhysical ∪ streams) =
      extrudedRegion movie T.right.lower T.right.width free \
        (extrudedRegion movie T.right.lower T.right.width (physical ∪ padR) ∪ localR)) := by
  intro base free physical channelL channelR streams padL padR localL localR
  let eL := J.biUnion fun p => (XL p).cells
  let eR := E.biUnion fun p => (XR p).cells
  let yL := J.biUnion fun p => (YL p).cells
  let yR := E.biUnion fun p => (YR p).cells
  have hSplitL : (J.disjSum Finset.univ).biUnion channelL = (eL ∪ yL) ∪ localL := by
    change _ = ((J.biUnion fun p => (XL p).cells) ∪ (J.biUnion fun p => (YL p).cells)) ∪ localL
    rw [← biUnion_channels J XL YL]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, localL]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
      · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩
  have hSplitR : (E.disjSum Finset.univ).biUnion channelR = (eR ∪ yR) ∪ localR := by
    change _ = ((E.biUnion fun p => (XR p).cells) ∪ (E.biUnion fun p => (YR p).cells)) ∪ localR
    rw [← biUnion_channels E XR YR]
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, localR]
    constructor
    · rintro ⟨p | p, hp, hu⟩
      · exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, Finset.mem_union.mp hu⟩
      · exact Or.inr ⟨p, Finset.mem_union.mp hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨p, hu⟩)
      · exact ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, Finset.mem_union.mpr hu⟩
      · exact ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ _), Finset.mem_union.mpr hu⟩
  have hSplit : streams = ((eL ∪ yL) ∪ (eR ∪ yR)) ∪ (localL ∪ localR) := by
    change (J.disjSum Finset.univ).biUnion channelL ∪ (E.disjSum Finset.univ).biUnion channelR = _
    rw [hSplitL, hSplitR]
    ac_rfl
  have hOrder : T.left.upper ≤ T.right.lower := by
    rw [T.right_lower]
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have hOldLAway : ∀ u ∈ eL, u movie < T.left.lower := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((XL p).mem_cells_iff_interval u).mp hu).2.1.trans_le (hOldLeft p hp).1
  have hOldRAway : ∀ u ∈ eR, T.right.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (hOldRight p hp).1.trans (((XR p).mem_cells_iff_interval u).mp hu).1
  have hParkLAway : ∀ u ∈ yL, u movie < T.right.lower := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (((YL p).mem_cells_iff_interval u).mp hu).2.1.trans_le
      (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).2
  have hParkRAway : ∀ u ∈ yR, T.left.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    exact (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).1.trans
      (((YR p).mem_cells_iff_interval u).mp hu).1
  have hLocalLAway : ∀ u ∈ localL, u movie < T.right.lower := by
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact (F.originalAway p u hu).trans_le hOrder
    · exact (((F.bridge p).mem_cells_iff_interval u).mp hu).2.1.trans_le
        (forward_bridge_bounds C hCount F.bridge p (F.terminalTime p).2.1 (F.terminalTime p).2.2).2
  have hLocalRAway : ∀ u ∈ localR, T.left.upper ≤ u movie := by
    intro u hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hOrder.trans (D.originalAway p u hu)
    · exact (backward_bridge_bounds C hCount D.bridge p (D.terminalTime p).2.1 (D.terminalTime p).2.2).1.trans
        (((D.bridge p).mem_cells_iff_interval u).mp hu).1
  have hFullL : ∀ p ∈ J, (YL p).outgoing.start ≤ T.left.lower ∧
      T.left.upper ≤ (YL p).arrival + ((YL p).arrivalWidth : ℤ) ∧ (YL p).outgoing.footprint.finsetCells ⊆ base := by
    intro p hp
    have hStart : (YL p).outgoing.start ≤ (YL p).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hArrive := (forward_bridge_bounds C hCount YL p (hLeft p hp).1 (hLeft p hp).2).1
    exact ⟨hStart.trans (hOldLeft p hp).2.1, hArrive.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)),
      (hOldLeft p hp).2.2⟩
  have hFullR : ∀ p ∈ E, (YR p).outgoing.start ≤ T.right.lower ∧
      T.right.upper ≤ (YR p).arrival + ((YR p).arrivalWidth : ℤ) ∧ (YR p).outgoing.footprint.finsetCells ⊆ base := by
    intro p hp
    have hStart : (YR p).outgoing.start ≤ (YR p).cut := le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact ⟨hStart.trans (backward_bridge_bounds C hCount YR p (hRight p hp).1 (hRight p hp).2).2,
      (hOldRight p hp).2.1.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)), (hOldRight p hp).2.2⟩
  have hLeftAway : ∀ u ∈ (eL ∪ eR) ∪ (yR ∪ localR), u movie < T.left.lower ∨ T.left.upper ≤ u movie := by
    intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with (hu | hu) | (hu | hu)
    · exact Or.inl (hOldLAway u hu)
    · exact Or.inr (hOrder.trans (T.right.ordered.trans (hOldRAway u hu)))
    · exact Or.inr (hParkRAway u hu)
    · exact Or.inr (hLocalRAway u hu)
  have hRightAway : ∀ u ∈ (eL ∪ eR) ∪ (yL ∪ localL), u movie < T.right.lower ∨ T.right.upper ≤ u movie := by
    intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with (hu | hu) | (hu | hu)
    · exact Or.inl ((hOldLAway u hu).trans_le (T.left.ordered.trans hOrder))
    · exact Or.inr (hOldRAway u hu)
    · exact Or.inl (hParkLAway u hu)
    · exact Or.inl (hLocalLAway u hu)
  constructor
  · have hStreamL : streams = yL ∪ (localL ∪ ((eL ∪ eR) ∪ (yR ∪ localR))) := by rw [hSplit]; ac_rfl
    rw [hStreamL]
    exact W.literal_machine_collar_residual X T true hLen hRaw hZero J YL localL ((eL ∪ eR) ∪ (yR ∪ localR))
      hFullL hLeftAway
  · have hStreamR : streams = yR ∪ (localR ∪ ((eL ∪ eR) ∪ (yL ∪ localL))) := by rw [hSplit]; ac_rfl
    rw [hStreamR]
    exact W.literal_machine_collar_residual X T false hLen hRaw hZero E YR localR ((eL ∪ eR) ∪ (yL ∪ localL))
      hFullR hRightAway

end ContinuousRectangleTilings.ScheduledMovieRealization
