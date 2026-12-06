import Theorems.RectangleTilingsAttachedCapParkingRegistry
import Theorems.RectangleTilingsAttachedCapFirstTiming
import Theorems.RectangleTilingsActualFinalOutsidePhysical
import Theorems.RectangleTilingsScheduledRunBandReadback
import Theorems.RectangleTilingsScheduledRunOwnerUniqueness
import Theorems.RectangleTilingsAttachedCapTimedSources
import Theorems.RectangleTilingsForwardUnaryParkingCharge

/-! The cap's own channel has empty physical ownership throughout the
attached upper prefix, including the real complete run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray

theorem reflectedOriginal_start_ge {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {base : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie base I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : R.UnaryParkingConnectors (P := P) C hCount finish minWidth) (p : ↥I) :
    -finish ≤ ((D.X p).reflect 0).outgoing.start := by
  have ht := congrArg PeriodicMovieClip.start (D.arrivalExact p)
  have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
  let k := unaryOrder I p.val
  change (D.X p).arrival = (C.cell k).lower at ht
  change (D.X p).arrivalWidth = D.before p at hw
  have hk : k < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hB := (C.cell_bounds hk).2
  have hW := (C.cell k).width_cast
  have hSum := Int.ofNat_le.mpr (D.slotWidth p)
  push_cast at hSum
  change (D.before p : ℤ) + (D.after p : ℤ) ≤ ((C.cell k).width : ℤ) at hSum
  have hNonneg := Int.natCast_nonneg (D.after p)
  change -finish ≤ 0 - ((D.X p).arrival + ((D.X p).arrivalWidth : ℤ))
  omega

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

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

theorem attachedCap_originalLane_avoids_wrappedPhysical
    (F : S.BackwardEventChronology) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false)
    (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    {g0 B0 G : ℕ} (hLength : 0 < length) (hRec : 0 < S.recodingHeight)
    (hTop : top + 1 < g0) (hSpace : 0 ≤ space)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    (p : Fin Z.ports.count) (u : Site 4) (hTime : Rcap.window.lower ≤ u movie)
    (hLane : movie.removeNth u ∈ (Z.ports.footprint p).finsetCells) :
    u ∉ W.wrappedPhysical := by
  intro hu
  let base := (projectedLatticeBox A movie).finsetCells
  let face := A.upper movie - (top : ℤ)
  have hNest : ∀ q ∈ I, (B q).IsNestedIn A := fun q hq => (hGeom q hq).nested
  have hU : ∀ j, A.lower j ≤ u j ∧ u j < A.upper j := by
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hu
    exact (A.mem_finsetCells_iff u).mp ((W.physicalBox_nested hNest q hq).finsetCells_subset hu)
  have hBase : movie.removeNth u ∈ base :=
    ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr (fun j => hU (movie.succAbove j))
  have hCapClear (q : ι) (hq : q ∈ physicalCapInventory I A B movie true)
      (hProjection : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells) : False :=
    Finset.disjoint_left.mp ((Z.clear_cap_physical_inventory p q hq).disjoint_finsetCells hSpace) hLane hProjection
  have hCrossClear (q : ι) (hq : q ∈ physicalMovieBandInventory I B movie Rcap.crossing)
      (hProjection : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells) : False :=
    Finset.disjoint_left.mp ((Z.clear_crossing_physical_inventory p q hq).disjoint_finsetCells
      (le_min hSpace (Int.natCast_nonneg _))) hLane hProjection
  obtain ⟨_, _, hFinal, _, hUpper⟩ := Rcap.attached_first_backward_timing F hLength c hc hDir hWindow hLast
  by_cases hCapTime : face ≤ u movie
  · have hEnd : face + (top : ℤ) = A.upper movie := by dsimp [face]; ring
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie face top base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hCapTime, hEnd.symm ▸ (hU movie).2, hBase⟩⟩
    change u ∈ W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top base at hClip
    rw [← X.exact_clip] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    rw [X.owner_exact q hq] at hFoot
    exact hCapClear (Sum.elim id id q) (W.upperCapOwners_mem q hq) hFoot
  by_cases hGapTime : S.finalOutsideCut ≤ u movie
  · have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) :=
      hGapTime.trans_lt (lt_of_not_ge hCapTime)
    have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
      rw [Nat.cast_add, S.finalOutsideWidth_cast]
      ring
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top) base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr ⟨hGapTime, hEnd.symm ▸ (hU movie).2, hBase⟩⟩
    rw [← W.finalPhysical_reserve_exact hNest hGap] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    obtain ⟨hqI, hNonrun, hQ⟩ := Finset.mem_filter.mp hq
    exact hCapClear q ((mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hQ⟩)
      (by simpa only [W.physicalBox_eq_native q hNonrun] using hFoot)
  by_cases hEventTime : Rcap.window.upper ≤ u movie
  · obtain ⟨q, hq, hMem⟩ := Finset.mem_biUnion.mp hu
    have hGeomU := ((W.physicalBox q).mem_finsetCells_iff _).mp hMem
    have hProj : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells :=
      ((projectedLatticeBox (W.physicalBox q) movie).mem_finsetCells_iff _).mpr
        (fun j => hGeomU (movie.succAbove j))
    have hCrossTime : Rcap.crossing.lower ≤ u movie ∧ u movie < Rcap.crossing.upper := by
      change Rcap.window.upper ≤ u movie ∧ u movie < A.upper movie - (top : ℤ)
      exact ⟨hEventTime, lt_of_not_ge hCapTime⟩
    cases hr : (kind q).isBaseRun
    · rw [W.physicalBox_eq_native q hr] at hGeomU
      exact hCrossClear q ((mem_physicalMovieBandInventory I B movie Rcap.crossing q).mpr
        ⟨hq, u movie, hCrossTime, hGeomU movie⟩) hProj
    · let r : PhysicalRunIndex I kind := ⟨q, hq, hr⟩
      have hPhys : W.physicalBox q = (W.packet r).reserve := W.physicalBox_eq_run r
      rw [hPhys] at hGeomU
      have hc' : c ∈ S.ordered := List.mem_toFinset.mp (S.order_cover.symm ▸ hc)
      have hInterior (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.ordered) :
          A.lower movie + (bottom : ℤ) ≤ (S.band d).lower ∧ (S.band d).upper ≤ face := by
        have hd' : d ∈ S.clusters := S.order_cover ▸ List.mem_toFinset.mpr hd
        exact ⟨(S.band_bounds d hd').1, (S.band_bounds d hd').2.2.1⟩
      have hOwn := ((W.packet r).geometry.movie_active_iff_assignedBand S.ordered S.band (S.assign r) c
        (S.assigned r) hc' S.order_separated hInterior (u movie)
        ⟨hUpper ▸ hEventTime, hFinal ▸ lt_of_not_ge hGapTime⟩).mp (hGeomU movie)
      by_cases hTouch : (B q).upper movie = A.upper movie
      · exact hCapClear q ((mem_physicalCapInventory I A B movie true q).mpr ⟨hq, hTouch⟩) hProj
      · have hPositive (s : PhysicalRunIndex I kind) : (B s.val).lower movie < (B s.val).upper movie := by
          have he := (hGeom s.val s.property.1).minimum_width movie
          have hm : (0 : ℤ) < g0 := by omega
          omega
        obtain ⟨_, hLow, hHigh⟩ := S.run_events_at_assignment hPositive r
        have hNoLow : (B q).lower movie ≠ A.lower movie := by
          intro he
          have hx := (W.packet r).geometry.movie_window.1
          change (W.packet r).reserve.lower movie = directionalRunWindowLower A (B q) movie _ at hx
          rw [directionalRunWindowLower, if_pos he] at hx
          have hh := (W.packet r).geometry.in_band.1
          rw [hx, hOwn] at hh
          have hRec := S.towardCollector_readback c hc
          simp only [hDir, Bool.false_eq_true, if_false] at hRec
          have hTime := S.time.within
          omega
        rw [hOwn, if_neg hNoLow] at hLow
        rw [hOwn, if_neg hTouch] at hHigh
        have hPos := hPositive r
        change (B q).lower movie < (B q).upper movie at hPos
        have hClear : q ∈ physicalMovieBandInventory I B movie Rcap.crossing := by
          apply (mem_physicalMovieBandInventory I B movie Rcap.crossing q).mpr
          refine ⟨hq, (B q).lower movie, ⟨?_, ?_⟩, le_rfl, hPos⟩
          · change Rcap.window.upper ≤ (B q).lower movie
            rw [hUpper]
            change (S.band c).lower + (S.padding : ℤ) ≤ (B q).lower movie at hLow
            omega
          · change (B q).lower movie < A.upper movie - (top : ℤ)
            change (B q).upper movie + (S.padding : ℤ) ≤ (S.band c).upper at hHigh
            have hB := (S.band_bounds c hc).2.2.1
            omega
        exact hCrossClear q hClear hProj
  · have hEnd : Rcap.window.lower + (S.recodingHeight : ℤ) = Rcap.window.upper := by
      have h := Rcap.window.width_cast
      rw [Rcap.width] at h
      omega
    have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie Rcap.window.lower S.recodingHeight base :=
      Finset.mem_inter.mpr ⟨hu, (mem_extrudedRegion _ _ _ _ _).mpr
        ⟨hTime, hEnd.symm ▸ lt_of_not_ge hEventTime, hBase⟩⟩
    rw [← Rcap.stationaryInventory_wrapped_readback W hEnd V] at hClip
    obtain ⟨q, hq, hFoot⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
    have hProj : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells := by
      rwa [W.physicalBox_eq_native q (V.nonrun q hq)]
    rcases Rcap.stationary_owner_cap_or_crossing hRec hTop hGeom V q hq with hc | hc
    · exact hCapClear q hc hProj
    · exact hCrossClear q hc hProj

theorem attachedCap_originalBridge_readback
    (F : S.BackwardEventChronology) (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false) (hWindow : Rcap.window = S.recodingInterval c)
    (hLast : ∀ d ∈ S.clusters, d ≠ c → (S.band d).upper < (S.band c).lower)
    {g0 B0 G : ℕ} (hLength : 0 < length) (hRec : 0 < S.recodingHeight)
    (hTop : top + 1 < g0) (hSpace : 0 ≤ space)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (V : ScheduledWaitingInventory P A I B movie g0 B0 G kind Rcap.window.lower S.recodingHeight)
    {ζ : Type} {eventWidth eventBound parkingGap parkingMargin minWidth : ℕ}
    {eventRegion : Finset (Site 4)}
    (event : LiteralMoviePorts M movie Rcap.window.upper eventWidth eventBound false eventRegion)
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (backwardCapEventKeys Z.ports event)
      (backwardCapEventSource Z.ports event) registry obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (backwardCapEventKeys Z.ports event).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth) (p : Fin Z.ports.count) :
    let key : ↥(backwardCapEventKeys Z.ports event) := ⟨Sum.inl p, by simp⟩
    let XR := (D.X key).reflect 0
    Rcap.window.lower ≤ XR.outgoing.start ∧
      XR.outgoing.footprint = Z.ports.footprint p ∧
      FiniteRegionTiling P XR.cells ∧ XR.cells ∩ W.wrappedPhysical = ∅ := by
  intro key XR
  have hStart : Rcap.window.lower ≤ XR.outgoing.start := by
    simpa only [neg_neg] using D.reflectedOriginal_start_ge key
  have hFoot : XR.outgoing.footprint = Z.ports.footprint p := by
    exact D.Xfoot key
  have hPositive : FiniteRegionTiling P XR.cells := by
    rw [show XR.cells = reflectRegion movie 0 (D.X key).cells from (D.X key).reflect_cells 0]
    exact (D.Xpositive key).reflect movie 0
  refine ⟨hStart, hFoot, hPositive, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h := (XR.mem_cells_iff_interval u).mp hu
  have hLane := h.2.2
  rw [hFoot] at hLane
  exact Z.attachedCap_originalLane_avoids_wrappedPhysical F c hc hDir hWindow hLast hLength hRec hTop
    hSpace hGeom V p u (hStart.trans h.1) hLane hv

theorem standaloneCap_originalBridge_readback
    (hWindow : Rcap.window.upper = A.upper movie - (top : ℤ))
    (hEarlier : S.finalOutsideCut ≤ Rcap.window.lower) (hRec : 0 < S.recodingHeight)
    (hSpace : 0 ≤ space) (hNest : ∀ p ∈ I, (B p).IsNestedIn A)
    {ζ : Type} {parkingGap parkingMargin minWidth : ℕ}
    {registry : Finset ζ} {obstacle : ζ → HalfOpenLatticeBox 3}
    (R : FixedRunParking M movie (projectedLatticeBox A movie) (Finset.univ : Finset (Fin Z.ports.count))
      Z.ports.orientedParkingClip registry obstacle parkingGap parkingMargin)
    (C : LiteralMovieChronology (-Rcap.window.upper) (-Rcap.window.lower) M)
    (hCount : C.count = (Finset.univ : Finset (Fin Z.ports.count)).card)
    (D : R.UnaryParkingConnectors (P := P) C hCount (-Rcap.window.lower) minWidth) (p : Fin Z.ports.count) :
    let key : ↥(Finset.univ : Finset (Fin Z.ports.count)) := ⟨p, Finset.mem_univ p⟩
    let XR := (D.X key).reflect 0
    Rcap.window.lower ≤ XR.outgoing.start ∧ XR.outgoing.footprint = Z.ports.footprint p ∧
      FiniteRegionTiling P XR.cells ∧ XR.cells ∩ W.wrappedPhysical = ∅ := by
  intro key XR
  have hStart : Rcap.window.lower ≤ XR.outgoing.start := by
    simpa only [neg_neg] using D.reflectedOriginal_start_ge key
  have hFoot : XR.outgoing.footprint = Z.ports.footprint p := D.Xfoot key
  have hPositive : FiniteRegionTiling P XR.cells := by
    rw [show XR.cells = reflectRegion movie 0 (D.X key).cells from (D.X key).reflect_cells 0]
    exact (D.Xpositive key).reflect movie 0
  have hGap : S.finalOutsideCut < A.upper movie - (top : ℤ) := by
    have hw := Rcap.window.width_cast
    rw [Rcap.width, hWindow] at hw
    have hp := Int.natCast_pos.mpr hRec
    omega
  have hEnd : S.finalOutsideCut + ((S.finalOutsideWidth + top : ℕ) : ℤ) = A.upper movie := by
    rw [Nat.cast_add, S.finalOutsideWidth_cast]
    ring
  refine ⟨hStart, hFoot, hPositive, Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h := (XR.mem_cells_iff_interval u).mp hu
  have hLane := h.2.2
  rw [hFoot] at hLane
  have hU : ∀ j, A.lower j ≤ u j ∧ u j < A.upper j := by
    obtain ⟨q, hq, hu⟩ := Finset.mem_biUnion.mp hv
    exact (A.mem_finsetCells_iff u).mp ((W.physicalBox_nested hNest q hq).finsetCells_subset hu)
  have hBase : movie.removeNth u ∈ (projectedLatticeBox A movie).finsetCells :=
    ((projectedLatticeBox A movie).mem_finsetCells_iff _).mpr (fun j => hU (movie.succAbove j))
  have hClip : u ∈ W.wrappedPhysical ∩ extrudedRegion movie S.finalOutsideCut (S.finalOutsideWidth + top)
      (projectedLatticeBox A movie).finsetCells :=
    Finset.mem_inter.mpr ⟨hv, (mem_extrudedRegion _ _ _ _ _).mpr
      ⟨hEarlier.trans (hStart.trans h.1), hEnd.symm ▸ (hU movie).2, hBase⟩⟩
  rw [← W.finalPhysical_reserve_exact hNest hGap] at hClip
  obtain ⟨q, hq, hNative⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hClip).2.2
  obtain ⟨hqI, hNonrun, hTouch⟩ := Finset.mem_filter.mp hq
  have hCap : q ∈ physicalCapInventory I A B movie true :=
    (mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hTouch⟩
  have hW : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells := by
    rwa [W.physicalBox_eq_native q hNonrun]
  exact Finset.disjoint_left.mp ((Z.clear_cap_physical_inventory p q hCap).disjoint_finsetCells hSpace) hLane hW

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapMachineOutput

namespace ContinuousRectangleTilings.ScheduledMovieRealization

open ProjectedArray

theorem bridge_disjoint_wrapped_of_projectedFootprint {ι : Type} [DecidableEq ι]
    {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) (Q : StraightMovieBridge M movie)
    (hFoot : ∀ q ∈ I, Disjoint Q.outgoing.footprint.finsetCells
      (projectedLatticeBox (W.physicalBox q) movie).finsetCells) :
    Disjoint Q.cells W.wrappedPhysical := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
  have hProj : movie.removeNth u ∈ (projectedLatticeBox (W.physicalBox q) movie).finsetCells :=
    ((projectedLatticeBox (W.physicalBox q) movie).mem_finsetCells_iff _).mpr
      (fun j => ((W.physicalBox q).mem_finsetCells_iff u).mp hv (movie.succAbove j))
  exact Finset.disjoint_left.mp (hFoot q hq) ((Q.mem_cells_iff_interval u).mp hu).2.2 hProj

end ContinuousRectangleTilings.ScheduledMovieRealization

namespace ContinuousRectangleTilings

open ProjectedArray

theorem backwardCapEventSource_unoriented {M : ℕ+} {movie : Fin 4} {capFace eventFace : ℤ}
    {cu cb eu eb : ℕ} {U V : Finset (Site 4)}
    (cap : LiteralMoviePorts M movie capFace cu cb false U)
    (event : LiteralMoviePorts M movie eventFace eu eb false V) (p : Fin cap.count ⊕ Fin event.count) :
    reflectRegion movie 0 (backwardCapEventSource cap event p).movieCells =
      Sum.elim (fun q => (cap.box q).finsetCells) (fun q => (event.box q).finsetCells) p := by
  rcases p with p | p
  · exact cap.unorientParkingClip_region p
  · exact event.unorientParkingClip_region p

end ContinuousRectangleTilings
