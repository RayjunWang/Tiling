import Theorems.RectangleTilingsBilateralMachineCollectorBridges
import Theorems.RectangleTilingsCollectorMachineRegisteredInterleave
import Theorems.RectangleTilingsLiteralMachineCenter
import Theorems.RectangleTilingsCapOnlyCollectorCharge

/-! Use the same actual original and parked channels in the center, the
outside stage reserves, and the final literal machine world. -/

set_option autoImplicit false
set_option maxHeartbeats 9500000
noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization
open ProjectedArray StraightMovieBridge
open scoped Classical BigOperators

private theorem channel_unions {α β : Type} {M : ℕ+} {movie : Fin 4}
    (J : Finset α) (E : Finset β) (X Y : α → StraightMovieBridge M movie)
    (U V : β → StraightMovieBridge M movie) :
    (J.biUnion fun p => (X p).cells ∪ (Y p).cells) ∪ (E.biUnion fun p => (U p).cells ∪ (V p).cells) =
      ((J.biUnion fun p => (X p).cells) ∪ (E.biUnion fun p => (U p).cells)) ∪
        ((J.biUnion fun p => (Y p).cells) ∪ (E.biUnion fun p => (V p).cells)) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_biUnion, exists_or, and_or_left]
  constructor
  · rintro ((hx | hy) | (hu | hv))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hy)
    · exact Or.inl (Or.inr hu)
    · exact Or.inr (Or.inr hv)
  · rintro ((hx | hu) | (hy | hv))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hu)
    · exact Or.inl (Or.inr hy)
    · exact Or.inr (Or.inr hv)

/-- The original outside sources and the two actual machine faces supply
the checked center, with the physical registry and original charges kept. -/
theorem tile_registered_literal_machine_center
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
    {cutoff minimum capMinimum scale3 oldBound pad physicalBound rawBound physicalCount sourceCount : ℕ}
    {kb oldFat oldClear : Fin 3 → ℕ}
    (budget : ParkedCollectorCenterBudget P M movie cutoff minimum capMinimum scale3 oldBound pad
      physicalBound rawBound physicalCount sourceCount kb oldFat oldClear)
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (hLen : 0 < H + middle + H)
    {g0 B0 G sourceWidth exportBound trackSpace trackCount : ℕ} {portGuard : ℤ}
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0)
    (hMachine : GuardedExactArrayMachineData X sourceWidth exportBound trackSpace trackCount portGuard)
    (hRoom : room.IsNestedIn (projectedLatticeBox A movie))
    (hRoomWall : ∀ j,
      (projectedLatticeBox A movie).lower j + (budget.numerics.sourceGuard : ℤ) ≤ room.lower j ∧
      room.upper j + (budget.numerics.sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper j)
    (hRoomPhysical : ∀ p ∈ S.time.active,
      room.SeparatedBy (projectedLatticeBox (B p) movie) (budget.numerics.sourceGuard : ℤ))
    (hGuardPhysical : budget.numerics.sourceGuard ≤ G)
    (hGuardTrack : budget.numerics.sourceGuard ≤ trackSpace)
    (hMinPhysical : budget.spineMinimum ≤ g0) (hMinTrack : budget.spineMinimum ≤ scale)
    (hBoundPhysical : B0 ≤ physicalBound) (hBoundTrack : scale * (M : ℕ) ≤ physicalBound)
    (hCountPhysical : S.time.active.card + trackCount ≤ physicalCount)
    {α β κ : Type}
    (J : Finset α) (XL YL : α → StraightMovieBridge M movie)
    (E : Finset β) (XR YR : β → StraightMovieBridge M movie)
    (sourceL : α → Finset (Site 4)) (sourceR : β → Finset (Site 4))
    {lw rw lb rb : ℕ}
    (Sₗ : LiteralMoviePorts M movie (S.time.lo + (H : ℤ)) lw lb true X.forward)
    (Sᵣ : LiteralMoviePorts M movie (S.time.lo + ((H + middle : ℕ) : ℤ)) rw rb false X.backward)
    (parkedL : Fin Sₗ.count → PeriodicMovieClip M movie) (parkedR : Fin Sᵣ.count → PeriodicMovieClip M movie)
    (F : MachineCollectorFace (P := P) (minWidth := minimum) Sₗ C parkedL)
    (D : MachineCollectorFace (P := P) (minWidth := minimum) Sᵣ C parkedR)
    (Q : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3)
    (hOutside : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (J.disjSum E) (continuingLaneClip YL YR) Q obstacle
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegistered : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      ((Finset.univ : Finset (Fin Sₗ.count)).disjSum (Finset.univ : Finset (Fin Sᵣ.count)))
      (Sum.elim parkedL parkedR) (Q.disjSum (J.disjSum E))
      (Sum.elim obstacle (fun p => (continuingLaneClip YL YR p).footprint))
      cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard)
    (hRegPhysical : ∀ p ∈ S.time.active, ∃ q ∈ Q, (projectedLatticeBox (B p) movie).IsNestedIn (obstacle q))
    (hRegTrack : ∀ p ∈ X.parts.middleInput.carriers, ∃ q ∈ Q,
      (arrayFootprint movie (X.parts.middleInput.atom p) scale).IsNestedIn (obstacle q))
    (hAmbient : ∀ j, (budget.numerics.ambientMinimum : ℤ) ≤
      (projectedLatticeBox A movie).upper j - (projectedLatticeBox A movie).lower j)
    (hClock : ∀ k < C.count, budget.numerics.movieMinimum ≤ (C.cell k).width)
    (hCount : C.count = 3 * (M : ℕ)) (hSources : J.card + E.card + Sₗ.count + Sᵣ.count ≤ sourceCount)
    (hWidth : minimum + (M : ℕ) ≤ oldBound)
    (hLeft : ∀ p ∈ J, (YL p).cut ≤ T.left.upper ∧
      (YL p).arrival = (C.cell (actualCollectorReceive YL p)).lower ∧
      (YL p).arrivalWidth ≤ (C.cell (actualCollectorReceive YL p)).width)
    (hRight : ∀ p ∈ E, T.right.lower ≤ (YR p).arrival ∧
      (YR p).cut = (C.cell (actualCollectorEmit YR p)).upper ∧
      (YR p).outgoing.width ≤ (C.cell (actualCollectorEmit YR p)).width)
    (hLeftWidth : ∀ p ∈ J, minimum ≤ (YL p).arrivalWidth ∧ (YL p).arrivalWidth ≤ oldBound)
    (hRightWidth : ∀ p ∈ E, minimum ≤ (YR p).outgoing.width ∧ (YR p).outgoing.width ≤ oldBound)
    (hSource : (∑ p ∈ J, finiteRegionCharge P (sourceL p)) + (∑ p ∈ E, finiteRegionCharge P (sourceR p)) +
      finiteRegionCharge P (X.forward ∪ X.backward) = 0)
    (hL : ∀ p ∈ J, finiteRegionCharge P (sourceL p) + finiteRegionCharge P (YL p).incoming.movieCells = 0)
    (hR : ∀ p ∈ E, finiteRegionCharge P (sourceR p) + finiteRegionCharge P (YR p).outgoing.movieCells = 0)
    (hPrefix : ∀ p ∈ J, ∀ u ∈ (XL p).cells, u movie < T.left.upper)
    (hSuffix : ∀ p ∈ E, ∀ u ∈ (XR p).cells, T.right.lower ≤ u movie) :
    let base := (projectedLatticeBox A movie).finsetCells
    let free := base \ X.parts.middleInput.footprintSupport
    let channelL := Sum.elim (fun p => (XL p).cells ∪ (YL p).cells) (fun p => (F.original p).cells ∪ (F.bridge p).cells)
    let channelR := Sum.elim (fun p => (XR p).cells ∪ (YR p).cells) (fun p => (D.original p).cells ∪ (D.bridge p).cells)
    let streams := ((J.disjSum Finset.univ).biUnion channelL) ∪ ((E.disjSum Finset.univ).biUnion channelR)
    FiniteRegionTiling P (extrudedRegion movie T.left.upper center free \ (W.wrappedPhysical ∪ streams)) := by
  intro base free channelL channelR streams
  let JL := J.disjSum (Finset.univ : Finset (Fin Sₗ.count))
  let JR := E.disjSum (Finset.univ : Finset (Fin Sᵣ.count))
  let left := Sum.elim YL F.bridge
  let right := Sum.elim YR D.bridge
  let first := JL.biUnion (fun p => ((Sum.elim XL F.original) p).cells)
  let last := JR.biUnion (fun p => ((Sum.elim XR D.original) p).cells)
  let sourcesL := Sum.elim sourceL (fun p => (Sₗ.box p).finsetCells)
  let sourcesR := Sum.elim sourceR (fun p => (Sᵣ.box p).finsetCells)
  have hSpatial := CollectorSpatialCatalogue.interleave_registered_machine J E Finset.univ Finset.univ
    (fun p => (YL p).outgoing) (fun p => (YR p).outgoing) parkedL parkedR
    Q obstacle cutoff minimum pad rawBound oldBound budget.numerics.sourceGuard hOutside hRegistered
  have hCatalogue : CollectorSpatialCatalogue M movie (projectedLatticeBox A movie)
      (JL.disjSum JR) (continuingLaneClip left right) Q obstacle cutoff minimum pad rawBound oldBound
      budget.numerics.sourceGuard := by
    apply hSpatial.congr_clips
    · rintro ((p | p) | (p | p)) _
      · rfl
      · exact F.footprint p
      · rfl
      · exact D.footprint p
    · rintro ((p | p) | (p | p)) _
      · rfl
      · exact F.normal p
      · rfl
      · exact D.normal p
  have hFaceDisjoint : Disjoint X.forward X.backward := by
    apply Finset.disjoint_left.mpr
    intro u hf hb
    rw [← Sₗ.cover] at hf
    rw [← Sᵣ.cover] at hb
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hb
    have hp' := ((Sₗ.box p).mem_finsetCells_iff u).mp hp movie
    have hq' := ((Sᵣ.box q).mem_finsetCells_iff u).mp hq movie
    have hl : (Sₗ.box p).upper movie = S.time.lo + (H : ℤ) := Sₗ.on_face p
    have hr : (Sᵣ.box q).lower movie = S.time.lo + ((H + middle : ℕ) : ℤ) := Sᵣ.on_face q
    omega
  have hSource' : (∑ p ∈ JL, finiteRegionCharge P (sourcesL p)) +
      (∑ p ∈ JR, finiteRegionCharge P (sourcesR p)) = 0 := by
    have hSumL : (∑ p ∈ JL, finiteRegionCharge P (sourcesL p)) =
        ∑ p ∈ JL, (Sum.elim (fun q => finiteRegionCharge P (sourceL q))
          (fun q => finiteRegionCharge P (Sₗ.box q).finsetCells)) p :=
      Finset.sum_congr rfl (fun p _ => by cases p <;> rfl)
    have hSumR : (∑ p ∈ JR, finiteRegionCharge P (sourcesR p)) =
        ∑ p ∈ JR, (Sum.elim (fun q => finiteRegionCharge P (sourceR q))
          (fun q => finiteRegionCharge P (Sᵣ.box q).finsetCells)) p :=
      Finset.sum_congr rfl (fun p _ => by cases p <;> rfl)
    rw [hSumL, hSumR, collectorMachineSource_sum]
    simp only [← LiteralMoviePorts.asPeriodicMovieClip_cells, ← LiteralMoviePorts.trueCharge_eq_sum_originalKeys]
    rwa [finiteRegionCharge_union _ _ _ hFaceDisjoint] at hSource
  have hStart : ∀ p ∈ JL, (left p).cut ≤ T.left.upper ∧
      (left p).arrival = (C.cell (actualCollectorReceive left p)).lower ∧
      (left p).arrivalWidth ≤ (C.cell (actualCollectorReceive left p)).width := by
    rintro (p | p) hp
    · exact hLeft p (Finset.inl_mem_disjSum.mp hp)
    · exact F.terminalTime p
  have hFinish : ∀ p ∈ JR, T.right.lower ≤ (right p).arrival ∧
      (right p).cut = (C.cell (actualCollectorEmit right p)).upper ∧
      (right p).outgoing.width ≤ (C.cell (actualCollectorEmit right p)).width := by
    rintro (p | p) hp
    · exact hRight p (Finset.inl_mem_disjSum.mp hp)
    · exact D.terminalTime p
  have hLeftWidth' : ∀ p ∈ JL, minimum ≤ (left p).arrivalWidth ∧ (left p).arrivalWidth ≤ oldBound := by
    rintro (p | p) hp
    · exact hLeftWidth p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(F.width p).1, (F.width p).2.le.trans hWidth⟩
  have hRightWidth' : ∀ p ∈ JR, minimum ≤ (right p).outgoing.width ∧ (right p).outgoing.width ≤ oldBound := by
    rintro (p | p) hp
    · exact hRightWidth p (Finset.inl_mem_disjSum.mp hp)
    · exact ⟨(D.width p).1, (D.width p).2.le.trans hWidth⟩
  have hL' : ∀ p ∈ JL, finiteRegionCharge P (sourcesL p) + finiteRegionCharge P (left p).incoming.movieCells = 0 := by
    rintro (p | p) hp
    · exact hL p (Finset.inl_mem_disjSum.mp hp)
    · exact F.charge p
  have hR' : ∀ p ∈ JR, finiteRegionCharge P (sourcesR p) + finiteRegionCharge P (right p).outgoing.movieCells = 0 := by
    rintro (p | p) hp
    · exact hR p (Finset.inl_mem_disjSum.mp hp)
    · exact D.charge p
  have hFirst : ∀ u ∈ first, u movie < T.left.upper := by
    intro u hu
    obtain ⟨p | p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    · exact hPrefix p (Finset.inl_mem_disjSum.mp hp) u hu
    · exact F.originalAway p u hu
  have hLast : ∀ u ∈ last, T.right.lower ≤ u movie := by
    intro u hu
    obtain ⟨p | p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    · exact hSuffix p (Finset.inl_mem_disjSum.mp hp) u hu
    · exact D.originalAway p u hu
  have hStreams : streams = (first ∪ last) ∪ ((JL.biUnion fun p => (left p).cells) ∪ (JR.biUnion fun p => (right p).cells)) := by
    change (JL.biUnion channelL) ∪ (JR.biUnion channelR) = _
    have hChannelL : channelL = fun p => ((Sum.elim XL F.original) p).cells ∪ (left p).cells := by
      funext p
      cases p <;> rfl
    have hChannelR : channelR = fun p => ((Sum.elim XR D.original) p).cells ∪ (right p).cells := by
      funext p
      cases p <;> rfl
    rw [hChannelL, hChannelR]
    exact channel_unions JL JR (Sum.elim XL F.original) left (Sum.elim XR D.original) right
  rw [hStreams]
  exact W.tile_literal_machine_center X T C budget hP hM hLen hGeom hSep hZero hMachine hRoom hRoomWall
    hRoomPhysical hGuardPhysical hGuardTrack hMinPhysical hMinTrack hBoundPhysical hBoundTrack hCountPhysical
    JL left JR right Q obstacle hCatalogue hRegPhysical hRegTrack hAmbient hClock hCount
    (by simpa only [JL, JR, collectorMachineSource_card, Finset.card_univ, Fintype.card_fin] using hSources)
    (fun p hp => (hStart p hp).2) (fun p hp => (hFinish p hp).2) hLeftWidth' hRightWidth'
    (fun p hp => (hStart p hp).1) (fun p hp => (hFinish p hp).1) sourcesL sourcesR hSource' hL' hR'
    first last hFirst hLast

end ContinuousRectangleTilings.ScheduledMovieRealization
