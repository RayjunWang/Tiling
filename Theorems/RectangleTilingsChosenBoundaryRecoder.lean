import Theorems.RectangleTilingsScheduledBoundaryLanes

/-! The chosen actual boundary lanes supply the positive gap and neutral
terminal data for the recoder's two pads and its complete phase list. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace ContinuousRectangleTilings.BoundaryRetainingLane

open ProjectedArray
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {W : EventInterval}
  {pad terminalMin slotWidth n m : ℕ}

theorem tile_boundaryRecoder_from_chosen_lanes
    (D : BoundaryRecoderChronology M W pad (terminalMin + (M : ℕ)) slotWidth)
    (left : Fin n → PeriodicMovieClip M movie) (right : Fin m → PeriodicMovieClip M movie)
    (L : ∀ p, BoundaryRetainingLane P (left p) W true (D.targetOffset true (left p).phaseGroup) terminalMin)
    (R : ∀ q, BoundaryRetainingLane P (right q) W false (D.targetOffset false (right q).phaseGroup) terminalMin)
    (base : Finset (Site 3)) (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hFreeL : ∀ p, (left p).footprint.finsetCells ⊆ base)
    (hFreeR : ∀ q, (right q).footprint.finsetCells ⊆ base)
    (hApartL : Pairwise fun p q => Disjoint (left p).footprint.finsetCells (left q).footprint.finsetCells)
    (hApartR : Pairwise fun p q => Disjoint (right p).footprint.finsetCells (right q).footprint.finsetCells)
    (hAcross : ∀ p q, Disjoint (left p).footprint.finsetCells (right q).footprint.finsetCells)
    (hFree : finiteRegionCharge (deleteAxisPalette P movie) base = 0)
    (hBoundary : finiteRegionCharge P (familyBoundary left ∪ familyBoundary right) = 0) :
    let BLeft := Finset.univ.biUnion fun p => (left p).footprint.finsetCells
    let BRight := Finset.univ.biUnion fun q => (right q).footprint.finsetCells
    let X := fun p => (L p).bridge
    let Y := fun q => (R q).bridge
    let I := (Finset.univ : Finset (Fin n)).disjSum (Finset.univ : Finset (Fin m))
    let terminal := Sum.elim (fun p => (X p).incoming) (fun q => (Y q).outgoing)
    let receive := fun p => (collectorPhaseIndex M (X p).incoming.phaseGroup).val
    let emit := fun q => (collectorPhaseIndex M (Y q).outgoing.phaseGroup).val
    (finiteRegionCharge (deleteAxisPalette P movie) (base \ BLeft) = 0 →
      FiniteRegionTiling P (extrudedRegion movie W.lower pad (base \ BLeft))) →
    (finiteRegionCharge (deleteAxisPalette P movie) (base \ BRight) = 0 →
      FiniteRegionTiling P (extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear (base \ BRight))) →
    (∀ r : CollectorPhaseGroup M, let k := (collectorPhaseIndex M r).val
      let group := I.filter (fun p => (terminal p).phaseGroup = r)
      let old := StraightMovieBridge.continuingCollectorLanes Finset.univ X receive Finset.univ Y emit k
      finiteRegionCharge (deleteAxisPalette P movie) (base \ old) = 0 →
      (∀ level : ℤ, let active := group.filter (fun p => (terminal p).normalStart ≤ level ∧
          level < (terminal p).normalStart + ((terminal p).normalLength : ℤ))
        finiteRegionCharge (deleteAxisPalette P (movie.succAbove r.1))
          (active.biUnion fun p => (terminal p).crossSection) = 0) →
      FiniteRegionTiling P (extrudedRegion movie (D.core.cell k).lower (D.core.cell k).width (base \ old) \
        group.biUnion (fun p => (terminal p).movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie W.lower W.width base \ (familyBoundary left ∪ familyBoundary right)) := by
  intro BLeft BRight X Y I terminal receive emit fillLeft fillRight fillSlots
  have hX (p : Fin n) : (X p).outgoing.footprint = (left p).footprint := (L p).bridge_footprint
  have hY (q : Fin m) : (Y q).outgoing.footprint = (right q).footprint := (R q).bridge_footprint
  have hXT (p : Fin n) : (X p).incoming.footprint = (left p).footprint := (L p).terminal_normalSupport.1
  have hYT (q : Fin m) : (Y q).outgoing.footprint = (right q).footprint := (R q).terminal_normalSupport.1
  have hFreeX (p : Fin n) : (X p).outgoing.footprint.finsetCells ⊆ base := by rw [hX]; exact hFreeL p
  have hFreeY (q : Fin m) : (Y q).outgoing.footprint.finsetCells ⊆ base := by rw [hY]; exact hFreeR q
  have hXL (p : Fin n) := scheduled_forward D (left p) (L p)
  have hYR (q : Fin m) := scheduled_backward D (right q) (R q)
  have normalPair (p q : Fin n ⊕ Fin m) (hne : p ≠ q) :
      Disjoint (terminal p).footprint.finsetCells (terminal q).footprint.finsetCells := by
    rcases p with p | p <;> rcases q with q | q
    · change Disjoint (X p).incoming.footprint.finsetCells (X q).incoming.footprint.finsetCells
      rw [hXT, hXT]
      exact hApartL (fun h => hne (congrArg Sum.inl h))
    · change Disjoint (X p).incoming.footprint.finsetCells (Y q).outgoing.footprint.finsetCells
      rw [hXT, hYT]
      exact hAcross p q
    · change Disjoint (Y p).outgoing.footprint.finsetCells (X q).incoming.footprint.finsetCells
      rw [hYT, hXT]
      exact (hAcross q p).symm
    · change Disjoint (Y p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells
      rw [hYT, hYT]
      exact hApartR (fun h => hne (congrArg Sum.inr h))
  have hDisTerminal : (I : Set (Fin n ⊕ Fin m)).PairwiseDisjoint (fun p => (terminal p).movieCells) :=
    fun p _ q _ h => Finset.disjoint_left.mpr fun u hu hv =>
      Finset.disjoint_left.mp (normalPair p q h)
        ((mem_extrudedRegion _ _ _ _ _).mp hu).2.2 ((mem_extrudedRegion _ _ _ _ _).mp hv).2.2
  have cross {A B : Finset (Site 4)}
      (hA : ∀ u ∈ A, ∃ p, movie.removeNth u ∈ (left p).footprint.finsetCells)
      (hB : ∀ u ∈ B, ∃ q, movie.removeNth u ∈ (right q).footprint.finsetCells) : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp⟩ := hA u hu
    obtain ⟨q, hq⟩ := hB u hv
    exact Finset.disjoint_left.mp (hAcross p q) hp hq
  have bL (u : Site 4) (hu : u ∈ familyBoundary left) :
      ∃ p, movie.removeNth u ∈ (left p).footprint.finsetCells := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact ⟨p, ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2⟩
  have bR (u : Site 4) (hu : u ∈ familyBoundary right) :
      ∃ q, movie.removeNth u ∈ (right q).footprint.finsetCells := by
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
    exact ⟨q, ((mem_extrudedRegion _ _ _ _ _).mp hq).2.2⟩
  have tL (u : Site 4) (hu : u ∈ familyTerminal L) :
      ∃ p, movie.removeNth u ∈ (left p).footprint.finsetCells := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    have h := ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2
    rw [(L p).terminal_normalSupport.1] at h
    exact ⟨p, h⟩
  have tR (u : Site 4) (hu : u ∈ familyTerminal R) :
      ∃ q, movie.removeNth u ∈ (right q).footprint.finsetCells := by
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
    have h := ((mem_extrudedRegion _ _ _ _ _).mp hq).2.2
    rw [(R q).terminal_normalSupport.1] at h
    exact ⟨q, h⟩
  have hTerminalRegion : I.biUnion (fun p => (terminal p).movieCells) = familyTerminal L ∪ familyTerminal R := by
    ext u
    simp only [I, familyTerminal, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨p, hp, hu⟩
      cases p with
      | inl p => exact Or.inl ⟨p, Finset.inl_mem_disjSum.mp hp, hu⟩
      | inr q => exact Or.inr ⟨q, Finset.inr_mem_disjSum.mp hp, hu⟩
    · rintro (⟨p, hp, hu⟩ | ⟨q, hq, hu⟩)
      · exact ⟨Sum.inl p, Finset.inl_mem_disjSum.mpr hp, hu⟩
      · exact ⟨Sum.inr q, Finset.inr_mem_disjSum.mpr hq, hu⟩
  have hTerminalCharge : finiteRegionCharge P (I.biUnion (fun p => (terminal p).movieCells)) = 0 := by
    rw [hTerminalRegion, finiteRegionCharge_union _ _ _ (cross tL tR),
      family_terminal_charge L hApartL, family_terminal_charge R hApartR,
      ← finiteRegionCharge_union _ _ _ (cross bL bR)]
    exact hBoundary

  have hRaw : finiteRegionCharge (deleteAxisPalette P movie) (base \ (∅ : Finset (Site 3))) = 0 := by
    simpa only [Finset.sdiff_empty] using hFree
  obtain ⟨_, hCore⟩ := StraightMovieBridge.tile_twoEndedCollector_of_phaseSlots hP hM D.core D.count base ∅
    Finset.univ X Finset.univ Y hDisTerminal hTerminalCharge hRaw
    (fun p _ => by simpa only [Finset.sdiff_empty] using hFreeX p)
    (fun q _ => by simpa only [Finset.sdiff_empty] using hFreeY q)
    (fun p _ q _ h => by
      change Disjoint (X p).outgoing.footprint.finsetCells (X q).outgoing.footprint.finsetCells
      rw [hX, hX]
      exact hApartL h)
    (fun p _ q _ h => by
      change Disjoint (Y p).outgoing.footprint.finsetCells (Y q).outgoing.footprint.finsetCells
      rw [hY, hY]
      exact hApartR h)
    (fun p _ q _ => by rw [hX, hY]; exact hAcross p q)
    (fun p _ => ⟨(hXL p).1.trans_le (le_add_of_nonneg_right (Int.natCast_nonneg _)),
      (hXL p).2.1, (hXL p).2.2.1⟩)
    (fun q _ => ⟨(hYR q).2.1, (by
      rw [show (Y q).arrival = W.upper from (hYR q).1]
      exact sub_le_self _ (Int.natCast_nonneg _)), (hYR q).2.2.1⟩)
    (fun r hDomain hActive => by
      simpa only [Finset.empty_union] using
        (fillSlots r (by simpa only [Finset.empty_union] using hDomain) hActive))
  have hPadCharge {k : ℕ} (F : Fin k → PeriodicMovieClip M movie)
      (hSub : ∀ p, (F p).footprint.finsetCells ⊆ base)
      (hSep : Pairwise fun p q => Disjoint (F p).footprint.finsetCells (F q).footprint.finsetCells) :
      finiteRegionCharge (deleteAxisPalette P movie) (base \ Finset.univ.biUnion (fun p => (F p).footprint.finsetCells)) = 0 := by
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ (Finset.biUnion_subset.mpr fun p _ => hSub p), hFree]
    have hZ : finiteRegionCharge (deleteAxisPalette P movie)
        (Finset.univ.biUnion (fun p => (F p).footprint.finsetCells)) = 0 := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ h => hSep h)]
      apply Finset.sum_eq_zero
      intro p _
      exact (F p).footprint_charge_zero hP hM
    rw [hZ, sub_zero]
  let bridges := (Finset.univ.biUnion fun p => (X p).cells) ∪ (Finset.univ.biUnion fun q => (Y q).cells)
  have hCore' : FiniteRegionTiling P
      (extrudedRegion movie (W.lower + (pad : ℤ)) D.core.height base \ bridges) := by
    rw [D.core.residual_movie_clip_eq movie base bridges]
    simpa only [Finset.sdiff_empty] using hCore
  have gL (u : Site 4) (hu : u ∈ familyGap L) :
      ∃ p, movie.removeNth u ∈ (left p).footprint.finsetCells := by
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
    exact ⟨p, ((mem_extrudedRegion _ _ _ _ _).mp hp).2.2⟩
  have gR (u : Site 4) (hu : u ∈ familyGap R) :
      ∃ q, movie.removeNth u ∈ (right q).footprint.finsetCells := by
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
    exact ⟨q, ((mem_extrudedRegion _ _ _ _ _).mp hq).2.2⟩
  have hRead : bridges.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) =
      (familyBoundary left ∪ familyBoundary right) ∪ (familyGap L ∪ familyGap R) := by
    unfold bridges
    rw [Finset.filter_union, family_inside_readback L, family_inside_readback R]
    ac_rfl
  have hAway : Disjoint (familyBoundary left ∪ familyBoundary right) (familyGap L ∪ familyGap R) :=
    Finset.disjoint_union_left.mpr ⟨
      Finset.disjoint_union_right.mpr ⟨family_boundary_disjoint_gap L hApartL, cross bL gR⟩,
      Finset.disjoint_union_right.mpr ⟨(cross gL bR).symm, family_boundary_disjoint_gap R hApartR⟩⟩
  have hLeft : FiniteRegionTiling P
      (extrudedRegion movie W.lower pad (base \ Finset.univ.biUnion (fun p => (X p).outgoing.footprint.finsetCells))) := by
    simpa only [hX] using fillLeft (hPadCharge left hFreeL hApartL)
  have hRight : FiniteRegionTiling P (extrudedRegion movie (W.upper - (D.rear : ℤ)) D.rear
      (base \ Finset.univ.biUnion (fun q => (Y q).outgoing.footprint.finsetCells))) := by
    simpa only [hY] using fillRight (hPadCharge right hFreeR hApartR)
  exact StraightMovieBridge.finish_boundaryRecoder_of_actual_pads_core D base Finset.univ X Finset.univ Y
    (fun p _ => ⟨(hXL p).1, (hXL p).2.2.2⟩) (fun q _ => ⟨(hYR q).2.2.2.1, (hYR q).2.2.2.2, (hYR q).1⟩)
    (fun p _ => hFreeX p) (fun q _ => hFreeY q)
    _ _ hRead hAway ((family_positive_gap L hApartL).union (family_positive_gap R hApartR) (cross gL gR))
    hLeft hRight hCore'

end ContinuousRectangleTilings.BoundaryRetainingLane

