import Theorems.RectangleTilingsRegisteredMachineChannelFamily
import Theorems.RectangleTilingsRegisteredMachineTrackSafety
import Theorems.RectangleTilingsLiteralParkedMachineExterior
import Theorems.RectangleTilingsBilateralOutsideStageReadback

/-! Finish the actual punctured room from positive outside stages and
the solved literal machine pieces. Channel ownership, track safety and
the birth/death masks are consequences of the selected parking geometry. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray StraightMovieBridge
open scoped Classical

theorem outside_and_machine_channels_union
    {α β μ ν : Type} [Fintype μ] [Fintype ν] {d : ℕ}
    (J : Finset α) (E : Finset β)
    (outsideL : α → Finset (Site d)) (outsideR : β → Finset (Site d))
    (machineL : μ → Finset (Site d)) (machineR : ν → Finset (Site d)) :
    ((J.disjSum Finset.univ).biUnion (Sum.elim outsideL machineL)) ∪
      ((E.disjSum Finset.univ).biUnion (Sum.elim outsideR machineR)) =
      (J.biUnion outsideL ∪ E.biUnion outsideR) ∪ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨p | p, hp, hu⟩ | ⟨p | p, hp, hu⟩)
    · exact Or.inl (Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
    · exact Or.inr (Or.inl ⟨p, Finset.mem_univ _, hu⟩)
    · exact Or.inl (Or.inr ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩)
    · exact Or.inr (Or.inr ⟨p, Finset.mem_univ _, hu⟩)
  · rintro ((⟨p, hp, hu⟩ | ⟨p, hp, hu⟩) | (⟨p, _, hu⟩ | ⟨p, _, hu⟩))
    · exact Or.inl ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact Or.inr ⟨.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
    · exact Or.inl ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ p), hu⟩
    · exact Or.inr ⟨.inr p, Finset.inr_mem_disjSum.mpr (Finset.mem_univ p), hu⟩

theorem finish_machine_from_positive_outside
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
    {α β κ ν : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    {lw rw lb rb minimum parkingGap parkingMargin slotNeed : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    {registration : Finset ν} {registeredBox : ν → HalfOpenLatticeBox 3}
    (plan : BilateralMachineUnaryParking (P := P) T Sₗ Sᵣ (projectedLatticeBox A movie)
      registration registeredBox parkingGap parkingMargin minimum slotNeed)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C plan.left.parked)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C plan.right.parked)
    (hCount : C.count = 3 * (M : ℕ))
    (hLeft : ∀ p ∈ J, (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hEarly : ∀ p ∈ J, (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧ (YL p).cut ≤ S.time.lo)
    (hLate : ∀ p ∈ E, S.outsideStart ≤ (XR p).outgoing.start ∧ S.outsideStart ≤ (YR p).arrival)
    (hNewLeft : ∀ p u, u ∈ (F.bridge p).cells → T.left.lower ≤ u movie)
    (hNewRight : ∀ p u, u ∈ (D.bridge p).cells → u movie < T.right.upper)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomPhysical : ∀ p ∈ S.time.active, Disjoint room.finsetCells (projectedLatticeBox (B p) movie).finsetCells)
    (hRoomIn : ∃ q ∈ Q, room = obstacle q)
    (hPhysicalIn : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    {cutoff pad rawBound oldBound sourceGuard minSource space : ℕ} {portGuard : ℤ}
    (hFaceL : GuardedParkingFace Sₗ X.parts.middleInput minSource space portGuard)
    (hFaceR : GuardedParkingFace Sᵣ X.parts.middleInput minSource space portGuard)
    (hPortGuard : 0 ≤ portGuard)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle cutoff minimum pad rawBound oldBound sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim plan.left.parked plan.right.parked) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound sourceGuard) :
    let base := (projectedLatticeBox A movie).finsetCells
    let U := X.parts.middleInput
    let free := base \ U.footprintSupport
    let phys := S.time.active.biUnion fun p => (projectedLatticeBox (B p) movie).finsetCells
    let outsideL := fun p => (XL p).cells ∪ (YL p).cells
    let outsideR := fun p => (XR p).cells ∪ (YR p).cells
    let machineL := fun p => (F.original p).cells ∪ (F.bridge p).cells
    let machineR := fun p => (D.original p).cells ∪ (D.bridge p).cells
    let outside := J.biUnion outsideL ∪ E.biUnion outsideR
    let world := W.wrappedPhysical ∪ (outside ∪ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR))
    let padL := J.biUnion fun p => (YL p).outgoing.footprint.finsetCells
    let padR := E.biUnion fun p => (YR p).outgoing.footprint.finsetCells
    (∀ p ∈ J, outsideL p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideL p)) →
    (∀ p ∈ E, outsideR p ⊆ A.finsetCells ∧ FiniteRegionTiling P (outsideR p)) →
    (J : Set α).PairwiseDisjoint outsideL → (E : Set β).PairwiseDisjoint outsideR →
    outside ∩ W.wrappedPhysical = W.runChannels →
    PositiveArrayStage base (ArrayBoundary.empty P movie scale) L
      ((W.wrappedPhysical ∪ J.biUnion outsideL) ∩ extrudedRegion movie (A.lower movie) S.leftHeight base)
      (A.lower movie) S.leftHeight →
    PositiveArrayStage base R (ArrayBoundary.empty P movie scale)
      ((W.wrappedPhysical ∪ E.biUnion outsideR) ∩ extrudedRegion movie S.outsideStart S.rightHeight base)
      S.outsideStart S.rightHeight →
    phys ∪ padL ⊆ base \ room.finsetCells → phys ∪ padR ⊆ base \ room.finsetCells →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padL) ∪ room.finsetCells)) →
    FiniteRegionTiling (deleteAxisPalette P movie) (base \ ((phys ∪ padR) ∪ room.finsetCells)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.lower T.left.width free \
      (extrudedRegion movie T.left.lower T.left.width (phys ∪ padL) ∪ Finset.univ.biUnion machineL)) →
    FiniteRegionTiling P (extrudedRegion movie T.right.lower T.right.width free \
      (extrudedRegion movie T.right.lower T.right.width (phys ∪ padR) ∪ Finset.univ.biUnion machineR)) →
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ world) →
    FiniteRegionTiling P (A.finsetCells \ W.rawPhysical) := by
  intro base U free phys outsideL outsideR machineL machineR outside world padL padR
    hOutsideL hOutsideR hPairL hPairR hOwner hStageL hStageR hPadL hPadR hExtL hExtR hCollarL hCollarR hCenter
  let outsideClip := continuingLaneClip YL YR
  let parked := Sum.elim plan.left.parked plan.right.parked
  let localKeys := (Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count))
  let streams := (((J.disjSum (Finset.univ : Finset (Fin Sₗ.count))).biUnion (Sum.elim outsideL machineL))) ∪
    ((E.disjSum (Finset.univ : Finset (Fin Sᵣ.count))).biUnion (Sum.elim outsideR machineR))
  have hS (p : Fin Sₗ.count) : Sum.inl p ∈ localKeys := Finset.inl_mem_disjSum.mpr (Finset.mem_univ p)
  have hD (p : Fin Sᵣ.count) : Sum.inr p ∈ localKeys := Finset.inr_mem_disjSum.mpr (Finset.mem_univ p)
  have hJl (p : α) (hp : p ∈ J) : Sum.inl p ∈ J.disjSum E := Finset.inl_mem_disjSum.mpr hp
  have hEr (p : β) (hp : p ∈ E) : Sum.inr p ∈ J.disjSum E := Finset.inr_mem_disjSum.mpr hp
  have hOutRoom (p : α ⊕ β) (hp : p ∈ J.disjSum E) :
      Disjoint (outsideClip p).footprint.finsetCells room.finsetCells := by
    obtain ⟨q, hq, he⟩ := hRoomIn
    rw [he]
    exact (hOutside.physical p hp q hq).disjoint_finsetCells (Int.natCast_nonneg _)
  have hParkRoom (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) (hp : p ∈ localKeys) :
      Disjoint (parked p).footprint.finsetCells room.finsetCells := by
    obtain ⟨q, hq, he⟩ := hRoomIn
    rw [he]
    exact (hRegistered.physical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq)).disjoint_finsetCells (Int.natCast_nonneg _)
  have hParkPhysical (p : Fin Sₗ.count ⊕ Fin Sᵣ.count) (hp : p ∈ localKeys) (q : ι) (hq : q ∈ S.time.active) :
      Disjoint (parked p).footprint.finsetCells (projectedLatticeBox (B q) movie).finsetCells := by
    obtain ⟨r, hr, hn⟩ := hPhysicalIn q hq
    exact ((hRegistered.physical p hp (.inl r) (Finset.inl_mem_disjSum.mpr hr)).disjoint_finsetCells
      (Int.natCast_nonneg _)).mono_right hn.finsetCells_subset
  have hOutBetween (p : α) (hp : p ∈ J) (q : β) (hq : q ∈ E) :
      Disjoint (YL p).outgoing.footprint.finsetCells (YR q).outgoing.footprint.finsetCells :=
    (hOutside.pair (hJl p hp) (hEr q hq) (Sum.inl_ne_inr)).disjoint_finsetCells (Int.natCast_nonneg _)
  have hCross (p : α ⊕ β) (hp : p ∈ J.disjSum E) (q : Fin Sₗ.count ⊕ Fin Sᵣ.count) :
      Disjoint (outsideClip p).footprint.finsetCells (continuingLaneClip F.bridge D.bridge q).footprint.finsetCells := by
    have hq : q ∈ localKeys := by cases q with | inl q => exact hS q | inr q => exact hD q
    have h := (hRegistered.physical q hq (.inr p) (Finset.inr_mem_disjSum.mpr hp)).disjoint_finsetCells (Int.natCast_nonneg _)
    cases q with
    | inl q => exact (F.bridge_footprint_cells q).symm ▸ h.symm
    | inr q => exact (D.bridge_footprint_cells q).symm ▸ h.symm
  have hL (p : α) (hp : p ∈ J) : (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ S.time.lo ∧
      (YL p).cut ≤ S.time.lo ∧ (YL p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(hEarly p hp).1, (hEarly p hp).2, (hOutside.nested (.inl p) (hJl p hp)).finsetCells_subset⟩
  have hR (p : β) (hp : p ∈ E) : S.outsideStart ≤ (XR p).outgoing.start ∧
      S.outsideStart ≤ (YR p).arrival ∧ (YR p).outgoing.footprint.finsetCells ⊆ base :=
    ⟨(hLate p hp).1, (hLate p hp).2, (hOutside.nested (.inr p) (hEr p hp)).finsetCells_subset⟩
  have hTracksRoom (p : ArrayCarrier P) (hp : p ∈ U.carriers) :
      (arrayFootprint movie (U.atom p) scale).finsetCells ⊆ room.finsetCells :=
    (X.parts.ordinaryMiddle.inputFits p hp).2
  obtain ⟨hTracks, hSafe, hFit⟩ := W.literal_machine_middle_tracks X T C hLen hRaw hZero J XL YL E XR YR Sₗ Sᵣ F D
    hRoom.finsetCells_subset hRoomPhysical (fun p hp => (hOutRoom (.inl p) (hJl p hp)).symm)
    (fun p hp => (hOutRoom (.inr p) (hEr p hp)).symm) (fun p hp => (hEarly p hp).1)
    (fun p hp => (hLate p hp).1) hFaceL hFaceR
    (fun p q hq => (hParkRoom (.inl p) (hS p)).mono_right (hTracksRoom q hq))
    (fun p q hq => (hParkRoom (.inr p) (hD p)).mono_right (hTracksRoom q hq))
  have hMachineIn := W.machine_channels_inside_disjoint_physical X T C hLen hRaw hZero Sₗ Sᵣ F D
    hRoom.finsetCells_subset hRoomPhysical hCount hNewLeft hNewRight
    (fun p => (hRegistered.nested (.inl p) (hS p)).finsetCells_subset)
    (fun p => (hRegistered.nested (.inr p) (hD p)).finsetCells_subset)
    (fun p => hParkPhysical (.inl p) (hS p)) (fun p => hParkPhysical (.inr p) (hD p))
  obtain ⟨hAllPositive, hMachinePair⟩ := plan.positive_machine_channels C F D portGuard hPortGuard hFaceL.pair hFaceR.pair
  obtain ⟨hInside, hCover⟩ := W.registered_machine_channel_owners J E outsideL outsideR machineL machineR
    hOutsideL hOutsideR (fun p => ⟨(hMachineIn p).1, (hMachineIn p).2.1, hAllPositive p⟩) hOwner
  have hOldL (p : Site 4) (hp : p ∈ X.forward) : movie.removeNth p ∈ room.finsetCells :=
    ((mem_extrudedRegion _ _ _ _ p).mp (X.parts.birthStage.reserveSubset hp)).2.2
  have hOldR (p : Site 4) (hp : p ∈ X.backward) : movie.removeNth p ∈ room.finsetCells :=
    ((mem_extrudedRegion _ _ _ _ p).mp (X.parts.deathStage.reserveSubset hp)).2.2
  have hPair := registered_machine_channel_pairing T C J XL YL E XR YR Sₗ Sᵣ F D room.finsetCells hCount hLeft hRight
    (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1) hOldL hOldR
    (fun p hp => hOutRoom (.inl p) (hJl p hp)) (fun p hp => hOutRoom (.inr p) (hEr p hp))
    hOutBetween hCross hPairL hPairR hMachinePair (fun p => (hMachineIn p).2.2)
  obtain ⟨hReadL, hReadR⟩ := literal_machine_outer_streams X T C J XL YL E XR YR Sₗ Sᵣ F D
    hRoom.finsetCells_subset hCount hLeft hRight hL hR hNewLeft hNewRight
  obtain ⟨hFullL, hFullR⟩ := W.positive_outside_with_both_channel_families L R T C J XL YL E XR YR
    hCount hLeft hRight (fun p hp => (hEarly p hp).1) (fun p hp => (hLate p hp).1) hStageL hStageR
  have hMachineUnion : ∀ p ∈ (Finset.univ.biUnion machineL ∪ Finset.univ.biUnion machineR),
      S.time.lo ≤ p movie ∧ p movie < S.outsideStart := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      have ht := (mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inl p)).2.2 hp)
      exact ⟨ht.1, ht.2.1⟩
    · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      exact ⟨((mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inr p)).2.2 hp)).1,
        ((mem_extrudedRegion _ _ _ _ u).mp ((hMachineIn (.inr p)).2.2 hp)).2.1⟩
  have hStages (lo : ℤ) (height : ℕ) (hTime : lo + (height : ℤ) ≤ S.time.lo ∨ S.outsideStart ≤ lo) :
      world ∩ extrudedRegion movie lo height base =
        (W.wrappedPhysical ∪ outside) ∩ extrudedRegion movie lo height base := by
    ext u
    constructor
    · rintro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      rcases Finset.mem_union.mp hw with ha | ha
      · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ha, hs⟩
      · rcases Finset.mem_union.mp ha with hb | hb
        · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hb, hs⟩
        · obtain ⟨hX, hY⟩ := hMachineUnion u hb
          obtain ⟨hLo, hHi, _⟩ := (mem_extrudedRegion _ _ _ _ u).mp hs
          exact False.elim (hTime.elim (fun h => (not_lt_of_ge hX) (hHi.trans_le h))
            (fun h => (not_lt_of_ge (h.trans hLo)) hY))
    · rintro hu
      obtain ⟨hw, hs⟩ := Finset.mem_inter.mp hu
      refine Finset.mem_inter.mpr ⟨?_, hs⟩
      exact (Finset.mem_union.mp hw).elim (Finset.mem_union_left _)
        (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hWorld : W.wrappedPhysical ∪ streams = world := by
    exact congrArg (W.wrappedPhysical ∪ ·) (outside_and_machine_channels_union J E outsideL outsideR machineL machineR)
  have hTLeft (p : α) (hp : p ∈ J) :
      (XL p).arrival + ((XL p).arrivalWidth : ℤ) ≤ T.left.lower ∧ (YL p).cut ≤ T.left.lower ∧
        (YL p).outgoing.footprint.finsetCells ⊆ base := by
    have ht : S.time.lo ≤ T.left.lower := T.left_lower.symm ▸ le_add_of_nonneg_right (Int.natCast_nonneg _)
    exact ⟨(hL p hp).1.trans ht, (hL p hp).2.1.trans ht, (hL p hp).2.2⟩
  have hTRight (p : β) (hp : p ∈ E) :
      T.right.upper ≤ (XR p).outgoing.start ∧ T.right.upper ≤ (YR p).arrival ∧
        (YR p).outgoing.footprint.finsetCells ⊆ base := by
    have ht : T.right.upper ≤ S.outsideStart := by
      rw [T.right_upper]
      unfold ScheduledDirectionalMovie.outsideStart
      push_cast
      omega
    exact ⟨ht.trans (hR p hp).1, ht.trans (hR p hp).2.1, (hR p hp).2.2⟩
  have close := W.finish_registered_literal_machine_world X T C hM hBottom hH hMiddle hLen hRaw hZero J XL YL E XR YR
    Sₗ Sᵣ F D hCount hLeft hRight hTLeft hTRight
  dsimp only at close
  exact close _ (fun p hp => (hInside p hp).1) (fun _ _ => rfl) hCover hPair
    (fun p hp => (hInside p hp).2)
    (hWorld.symm ▸ ((hStages _ _ (Or.inl S.leftHeight_end.le)).symm ▸ hFullL))
    (hWorld.symm ▸ ((hStages _ _ (Or.inr le_rfl)).symm ▸ hFullR))
    hRoom.finsetCells_subset hTracks hSafe hFit hPadL hPadR hReadL hReadR hExtL hExtR hCollarL hCollarR
    (hWorld.symm ▸ hCenter)

end ContinuousRectangleTilings.ScheduledMovieRealization
