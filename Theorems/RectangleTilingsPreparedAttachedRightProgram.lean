import Theorems.RectangleTilingsActualAttachedOrdinaryParking
import Theorems.RectangleTilingsActualAttachedArrayState
import Theorems.RectangleTilingsPreparedRightCapBranches

/-! Execute the attached cap and first ordinary event as one prefix of
the original backward schedule. Only the cap outlet placement is selected
by the supplied compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 23500
noncomputable section

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray LiteralCohortTags ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {K B0 : ℕ}
  {solver : ActualDirectionalHeldSolvers P M movie U.scale} {L : ActualDirectionalMoviePlan U solver.requests K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0) U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {clearance size : ℕ}
  (V : L.Prepared W 0 clearance size) (pack : InwardRunPackets (W := W) (L := L))

abbrev firstAttachedIndex (K : ℕ) : Fin (ActualOutsideMovieScalars.eventSlots K) :=
  ⟨0, by unfold ActualOutsideMovieScalars.eventSlots; omega⟩

structure AttachedWideEmission (T : UpperCapRecodingWindow S) (rawMinimum : ℕ) where
  emission : V.CapEmission T (some (firstAttachedIndex K))
  helper : emission.Key → Fin 3
  rod : ∀ p, StationaryUnaryRod (projectedLatticeBox A movie) (emission.source p) rawMinimum U.machine.rawBound rawMinimum
  transverse : ∀ p, 4 * (L.ordinary.mesh : ℤ) ≤ (emission.source p).footprint.lower (helper p) - (projectedLatticeBox A movie).lower (helper p) ∧
    4 * (L.ordinary.mesh : ℤ) ≤ (projectedLatticeBox A movie).upper (helper p) - (emission.source p).footprint.upper (helper p)
  pair : Pairwise fun p q => (emission.source p).footprint.SeparatedBy (emission.source q).footprint (1 + 8 * (L.ordinary.mesh : ℤ))
  macro_clear : ∀ p j, (emission.source p).footprint.SeparatedBy (V.macroBank.box ((), j)) (1 + 4 * (L.ordinary.mesh : ℤ))

def CompilesAttachedWideEmission (rawMinimum : ℕ) : Prop :=
  ∀ (T : UpperCapRecodingWindow S) (c : Finset (PhysicalMovieEvent ι)) (_hc : c ∈ S.clusters),
    S.towardCollector c = false → T.window = S.recodingInterval c → T.window.upper = (S.band c).lower →
    (∀ d ∈ S.clusters, d ≠ c → (S.band d).upper + 2 * (S.recodingHeight : ℤ) < (S.band c).lower) →
    Nonempty (V.AttachedWideEmission T rawMinimum)

include V in
private theorem cap_port_slab_readback (c : Finset (PhysicalMovieEvent ι)) (hc : c ∈ S.clusters)
    (hDir : S.towardCollector c = false) (hLength : 0 < L.ScheduledLength) :
    let band := S.band c
    let base := (projectedLatticeBox A movie).finsetCells
    let slab := extrudedRegion movie band.lower band.width base
    S.protectedRunSourceRegion S.towardCollector pack.source c ⊆ W.wrappedPhysical ∩ slab ∧ slab ⊆ A.finsetCells := by
  intro band base slab
  let run := V.ordinaryRunBatch pack c
  let region := S.protectedRunSourceRegion S.towardCollector pack.source c
  have hReserve (r : PhysicalRunIndex I kind) : (W.packet r).reserve = (pack.source r).packet.reserve := by rw [pack.packet_eq r]
  have hRaw := S.protectedRunBatch_region_subset_wrappedPhysical S.towardCollector pack.source V.runSidePositive
    U.machine.rawBound pack.width (runReserveApart pack) c W hReserve
  have hCover : Finset.univ.biUnion (fun p => (run.orientedParkingClip p).movieCells) = reflectRegion movie 0 region :=
    by simpa only [hDir, Bool.false_eq_true, if_false] using run.orientedParkingClip_cover
  have hReflect : reflectRegion movie 0 slab = extrudedRegion movie (-band.upper) band.width base := by
    dsimp only [slab]
    rw [reflectRegion_movie_extruded]
    congr 1
    have h := band.width_cast
    omega
  have hResult : reflectRegion movie 0 region ⊆ reflectRegion movie 0 slab := by
    rw [← hCover, hReflect]
    intro x hx
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hx
    have hm := (mem_extrudedRegion _ _ _ _ _).mp hp
    have hStart := S.protectedRunBatch_starts_in_oriented_band S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c hLength U.early.bottom_lt (V.top_lt.trans_le U.early.top_le) V.geom
      (V.padding.symm ▸ U.raw_event_pad) p
    have hStart' : -band.upper ≤ (run.orientedParkingClip p).start := by
      simpa only [hDir, EventInterval.movieOriented, Bool.false_eq_true, if_false] using hStart
    have hEnd : (run.orientedParkingClip p).start + ((run.orientedParkingClip p).width : ℤ) = -band.lower := by
      simpa only [hDir, Bool.false_eq_true, if_false] using run.orientedParkingClip_end p
    have hf := (S.protectedRunBatch_emission_readback S.towardCollector pack.source V.runSidePositive U.machine.rawBound
      pack.width (runReserveApart pack) c W hReserve p).2
    have hCast := band.width_cast
    exact (mem_extrudedRegion _ _ _ _ _).mpr ⟨hStart'.trans hm.1, by omega,
      W.eventRunStationary_subset_projected_ambient c (hf hm.2.2)⟩
  have hPlain : region ⊆ slab := by
    simpa only [reflectRegion_involutive] using reflectRegion_subset movie 0 hResult
  refine ⟨fun x hx => Finset.mem_inter.mpr ⟨hRaw hx, hPlain hx⟩, ?_⟩
  · intro x hx
    obtain ⟨hl, hu, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hx
    have hx0 := ((projectedLatticeBox A movie).mem_finsetCells_iff _).mp hp
    apply (A.mem_finsetCells_iff _).mpr
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · have hb := S.band_bounds c hc
      have hw := band.width_cast
      have hh : band = S.band c := rfl
      rw [← hh] at hb
      constructor <;> omega
    · exact hx0 k

theorem attachedCapProgramBuilder_of_wideEmission (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (hRegistry : (exists_actualOrdinaryBirth_of_atlases_four hP movie).choose = U.registryMinimum)
    (hBank : (PriorBankStock.exists_uniform_ordinaryAtlas_from_prior_three hP movie).choose = U.bankMinimum)
    (hCutoff : (exists_rawCapOrdinaryAtlas_four hP movie).choose ≤ (M : ℕ))
    (hHeldSpace : 1 + 4 * L.ordinary.mesh + (max L.capHeldGap L.ordinary.mesh + L.ordinary.mesh) ≤ L.cap.space)
    (make : V.CompilesAttachedWideEmission (exists_rawCapOrdinaryAtlas_four hP movie).choose) :
    V.AttachedCapProgramBuilder pack := by
  intro F T c hc hDir hWindow hEarlier first hTag hFirst hCut hFace
  have hLength : 0 < L.ScheduledLength := by
    change 0 < U.machine.fullMovieLength L.machine.clock.middle
    rw [← L.machine.scheduleClock]
    exact L.machine.schedule.length_pos
  have hLast (d : Finset (PhysicalMovieEvent ι)) (hd : d ∈ S.clusters) (hne : d ≠ c) :
      (S.band d).upper < (S.band c).lower := by
    have h := hEarlier d hd hne
    have hn := Int.natCast_nonneg S.recodingHeight
    omega
  obtain ⟨wide⟩ := make T c hc hDir hWindow hFace hEarlier
  let E := wide.emission
  obtain ⟨boxes, Q, hFine, hCap, hStored, hRun⟩ := E.exists_actual_attached_birth hP hM hRegistry hBank c hc hFace
    wide.helper hCutoff wide.rod wide.transverse wide.pair wide.macro_clear hHeldSpace
  let band := S.band c
  let base := (projectedLatticeBox A movie).finsetCells
  let slab := extrudedRegion movie band.lower band.width base
  let runRegion := S.protectedRunSourceRegion S.towardCollector pack.source c
  let capLanes := E.output.capCrossingLanes
  obtain ⟨hRunInside, hSlab⟩ := V.cap_port_slab_readback pack c hc hDir hLength
  have hPeriod : (M : ℕ) ∣ band.width := by
    apply Int.natCast_dvd_natCast.mp
    rw [band.width_cast]
    have h := S.event_phases c hc
    exact Int.modEq_iff_dvd.mp (h.1.trans h.2.symm)
  have hBandPos : 0 < band.width := by
    apply Int.natCast_pos.mp
    have h := band.width_cast
    have hb : band.lower < band.upper := (S.band_bounds c hc).2.1
    omega
  have hWidth : (M : ℕ) ≤ band.width := Nat.le_of_dvd hBandPos hPeriod
  have hRoom : Pairwise fun a b => (V.grid.room a).SeparatedBy (V.grid.room b) 1 := by
    have h := L.capNativeGuard.trans_le (L.capNativeGap.trans L.cap_placement_gap)
    exact fun _ _ hn => (V.grid.roomPair hn).lower_gap (by exact_mod_cast h)
  have hHeldMachine : E.output.array.footprintSupport ⊆ V.grid.machine.finsetCells := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact (V.grid.roomNested _).finsetCells_subset ((E.held p hp).finsetCells_subset hx)
  obtain ⟨place, hPlace⟩ := Q.exists_birthPlacement hPeriod
  have hBornApart : Disjoint E.output.array.footprintSupport Q.born.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    have hn : upperCapEndpointTag M (ActualOutsideMovieScalars.eventSlots K) top ≠ place.tag q := by
      intro h
      have he := congrArg Prod.fst h
      rw [hPlace q hq] at he
      cases he
    exact Finset.disjoint_left.mp ((V.grid.nested_rooms_separated (E.held p hp) (place.nested q hq) hn).disjoint_finsetCells
      (Int.natCast_nonneg _)) hx hy
  have hCapApart : Disjoint capLanes E.output.array.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((E.sourceHeld p q hq).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hBirthApart (p : Fin Q.sources.count) :
      Disjoint (Q.sources.orientedParkingClip p).footprint.finsetCells E.output.array.footprintSupport := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hStored p ⟨q, hq⟩).disjoint_finsetCells (Int.natCast_nonneg _)) hx hy
  have hReflectSlab : reflectRegion movie 0 slab = extrudedRegion movie (-band.upper) band.width base := by
    dsimp only [slab]
    rw [reflectRegion_movie_extruded]
    congr 1
    have h := band.width_cast
    omega
  have hClear' : Disjoint (reflectRegion movie 0 ((W.wrappedPhysical ∩ slab) ∪
      ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes)))
      (extrudedRegion movie (-band.upper) band.width E.output.array.footprintSupport) := by
    have hAbsorb : (W.wrappedPhysical ∩ slab) ∪ ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes) =
        ((W.wrappedPhysical ∩ slab) ∪ runRegion) ∪ (Q.ports ∪ extrudedRegion movie band.lower band.width capLanes) := by ac_rfl
    rw [hAbsorb, Finset.union_eq_left.mpr hRunInside, reflectRegion_union, reflectRegion_union,
      reflectRegion_movie_extruded, show 0 - (band.lower + (band.width : ℤ)) = -band.upper by have h := band.width_cast; omega]
    refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_union_left.mpr ⟨?_, extruded_disjoint_of_footprints hCapApart⟩⟩
    · exact (W.wrappedPhysical_avoids_projectedRoom V.grid true (-band.upper) band.width hHeldMachine).mono_left
        (reflectRegion_subset movie 0 Finset.inter_subset_left)
    · exact Q.sources.disjoint_emitted_from_projected E.output.array.footprintSupport hBirthApart (-band.upper) band.width
  have hClear := Eq.mp (congrArg (fun X => Disjoint (reflectRegion movie 0 ((W.wrappedPhysical ∩ slab) ∪
    ((Q.ports ∪ runRegion) ∪ extrudedRegion movie band.lower band.width capLanes)))
    (extrudedRegion movie (-band.upper) band.width X)) (E.output.array.waitingDual_footprintSupport M).symm) hClear'
  let start := E.initialState L.ordinary.arrayGap (2 * L.D.ordinary.maxPorts) L.D.ordinary.arrayBound L.ordinary_cap_array_gap
  obtain ⟨eventIn, eventOut, hBirth, hExit, hKeys, ⟨history⟩⟩ := Q.carries_first_cap_array E.output.array start rfl
    U.scale_pos hPeriod hWidth hRoom (hHeldMachine.trans V.grid.nested.finsetCells_subset) hBornApart runRegion hRunInside hClear
  let held := eventIn.waitingDual M
  have hHistory : CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap (2 * K)
      L.D.ordinary.arrayBound E.initialArray 1 held := by
    exact Eq.mp (congrArg (fun count => CausalOrdinaryArrayState V.grid.room true L.ordinary.mesh L.ordinary.arrayGap
      (2 * count) L.D.ordinary.arrayBound E.initialArray 1 held) L.ordinaryCount) history
  obtain ⟨N⟩ := V.exists_attachedNative T
  obtain ⟨ordinary, hBound, Z, hStock, hPair, hCross, hBankAvoid, hNative, hSupport⟩ :=
    E.exists_attached_parking_from_birth pack hM c hc hDir hWindow hFace N Q hFine hCap hStored hRun held hKeys (fun _ _ => Nat.sub_le _ _)
  have hPortInside : Q.ports ⊆ slab := by
    have hCover : Finset.univ.biUnion (fun p => (Q.sources.orientedParkingClip p).movieCells) = reflectRegion movie 0 Q.ports :=
      Q.sources.orientedParkingClip_cover
    have hBirthReserve := Q.positive.reserveSubset
    have hReflect : reflectRegion movie 0 Q.ports ⊆ reflectRegion movie 0 slab := by
      rw [hReflectSlab, ← hCover]
      intro x hx
      have hw : ((S.band c).movieOriented false).width = band.width := EventInterval.movieOriented_width _ _
      have hl : ((S.band c).movieOriented false).lower = -band.upper := rfl
      simpa only [Bool.not_true, hw, hl] using hBirthReserve (Finset.mem_union_right _ hx)
    simpa only [reflectRegion_involutive] using reflectRegion_subset movie 0 hReflect
  have hInside : Q.ports ∪ runRegion ⊆ A.finsetCells :=
    (Finset.union_subset hPortInside (hRunInside.trans Finset.inter_subset_right)).trans hSlab
  have hBirth' : PositiveArrayStage base eventIn eventOut
      ((W.wrappedPhysical ∩ extrudedRegion movie T.window.upper band.width base) ∪
        ((Q.ports ∪ runRegion) ∪ extrudedRegion movie T.window.upper band.width capLanes)) T.window.upper band.width := by
    simpa only [hFace] using hBirth
  let result := Z.rightCapProgram pack F first hLength c hc hDir hWindow hLast rfl hP hM eventIn eventOut rfl hExit hHistory
    hBirth' (AttachedCapParking.sourceStock_of_event (E := E) (ordinary := ordinary) hStock)
    (AttachedCapParking.mixed_source_pair (E := E) (ordinary := ordinary) hPair hCross)
    (AttachedCapParking.mixed_source_avoids_bank (E := E) (ordinary := ordinary) hBankAvoid)
    (AttachedCapParking.mixed_source_time (E := E) (ordinary := ordinary) hInside) hNative hSupport
  exact ⟨Z.Key, inferInstance, ⟨result⟩⟩

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
