import Theorems.RectangleTilingsStationaryMachineColumns
import Theorems.RectangleTilingsWallPhaseMachineExterior
import Theorems.RectangleTilingsSharedMovieEndpointAdditionalObstacles
import Theorems.RectangleTilingsStationaryUnaryRod
import Theorems.RectangleTilingsNativeForeignClearance
import Theorems.RectangleTilingsParkedCollectorSpatialCatalogue
import Theorems.RectangleTilingsPreselectedTransverseLanes
import Theorems.RectangleTilingsActualMovieBank

/-! The wall-phase exterior uses the actual parked clips selected at the outside events. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem PreselectedTransverseLanes.literal_parked_clearance
    {ι κ τ : Type} {mesh M : ℕ+} {movie : Fin 4} {phase : Site 3}
    {base : HalfOpenLatticeBox 3} {keys : Finset ι} {obstacles : Finset κ}
    {box : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase base keys obstacles box side gap margin)
    (V : Finset τ) (clip : τ → PeriodicMovieClip M movie) (key : τ → ι)
    (hKey : ∀ p ∈ V, key p ∈ keys) (hUnique : Set.InjOn key (V : Set τ))
    (hAddress : ∀ p ∈ V, (clip p).footprint.IsNestedIn (bank.box (key p, (clip p).normal))) :
    ((V : Set τ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (gap : ℤ)) ∧
    (∀ p ∈ V, ∀ q ∈ obstacles, (clip p).footprint.SeparatedBy (box q) (gap : ℤ)) := by
  constructor
  · intro p hp q hq hn
    have he : (key p, (clip p).normal) ≠ (key q, (clip q).normal) :=
      fun h => hn (hUnique hp hq (congrArg Prod.fst h))
    have h := bank.separated (Finset.mem_product.mpr ⟨hKey p hp, Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hKey q hq, Finset.mem_univ _⟩) he
    exact ((h.subbox_left (hAddress p hp)).symm.subbox_left (hAddress q hq)).symm
  · intro p hp q hq
    exact (bank.clears_obstacles (key p, (clip p).normal) (hKey p hp) q hq).subbox_left (hAddress p hp)

theorem ScheduledMovieRealization.literal_parked_machine_clearance
    {ι κ τ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M mesh : ℕ+}
    {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
    (W : ScheduledMovieRealization S) {room : HalfOpenLatticeBox 3} {phase : Site 3} {keys : Finset κ}
    {side bankGap margin : ℕ}
    (bank : PreselectedTransverseLanes mesh phase (projectedLatticeBox A movie) keys (bankObstacleKeys I)
      (W.bankObstacle room) side bankGap margin)
    (V : Finset τ) (clip : τ → PeriodicMovieClip M movie) (key : τ → κ)
    (hKey : ∀ p ∈ V, key p ∈ keys) (hUnique : Set.InjOn key (V : Set τ))
    (hAddress : ∀ p ∈ V, (clip p).footprint.IsNestedIn (bank.box (key p, (clip p).normal))) :
    ((V : Set τ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (bankGap : ℤ)) ∧
    (∀ p ∈ V, room.SeparatedBy (clip p).footprint (bankGap : ℤ)) ∧
    (∀ p ∈ S.time.active, ∀ q ∈ V, (projectedLatticeBox (B p) movie).SeparatedBy (clip q).footprint (bankGap : ℤ)) := by
  obtain ⟨hPair, hClear⟩ := bank.literal_parked_clearance V clip key hKey hUnique hAddress
  refine ⟨hPair, fun p hp => (hClear p hp (.inr ()) (Finset.inr_mem_disjSum.mpr (Finset.mem_singleton_self _))).symm, ?_⟩
  intro p hp q hq
  have hc := (hClear q hq (.inl p) (Finset.inl_mem_disjSum.mpr (S.time.active_subset hp))).symm
  change (projectedLatticeBox (W.physicalBox p) movie).SeparatedBy (clip q).footprint (bankGap : ℤ) at hc
  rwa [W.physicalBox_eq_native p (S.time.active_nonrun p hp)] at hc

theorem CollectorSpatialCatalogue.stationaryUnaryRod_of_normal_width
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard rodMinimum rodBound clearance : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (hShort : rodMinimum ≤ max cutoff minimum) (hBound : min rawBound oldBound ≤ rodBound)
    (hTransverse : clearance ≤ guard) (hWall : clearance ≤ max cutoff (pad + (M : ℕ))) (hGuard : 0 < guard)
    (p : ι) (hp : p ∈ I)
    (hNormal : (rodMinimum : ℤ) ≤ (clip p).footprint.upper (clip p).normal -
      (clip p).footprint.lower (clip p).normal) : StationaryUnaryRod A (clip p) rodMinimum rodBound clearance := by
  refine ⟨G.nested p hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = (clip p).normal
    · exact hj.symm ▸ hNormal
    · exact (Int.ofNat_le.mpr hShort).trans (G.short_widths p hp j hj).1
  · exact fun j hj => (G.short_widths p hp j hj).2.trans (Int.ofNat_le.mpr hBound)
  · intro j hj
    obtain ⟨hl, hr⟩ := G.short_walls p hp j hj
    have hc : (clearance : ℤ) ≤ guard := Int.ofNat_le.mpr hTransverse
    exact ⟨by omega, by omega⟩
  · obtain ⟨hl, hr⟩ := G.normal_walls p hp
    exact ⟨hl.imp_right ((Int.ofNat_le.mpr hWall).trans ·), hr.imp_right ((Int.ofNat_le.mpr hWall).trans ·)⟩
  · have hg : 0 < (guard : ℤ) := Int.ofNat_lt.mpr hGuard
    obtain hl | hr := G.far p hp
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem CollectorSpatialCatalogue.stationaryUnaryRod
    {ι κ : Type} {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3}
    {I : Finset ι} {clip : ι → PeriodicMovieClip M movie} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {cutoff minimum pad rawBound oldBound guard rodMinimum rodBound clearance : ℕ}
    (G : CollectorSpatialCatalogue M movie A I clip J obstacle cutoff minimum pad rawBound oldBound guard)
    (hNormal : rodMinimum ≤ (M : ℕ)) (hShort : rodMinimum ≤ max cutoff minimum)
    (hBound : min rawBound oldBound ≤ rodBound)
    (hTransverse : clearance ≤ guard) (hWall : clearance ≤ max cutoff (pad + (M : ℕ))) (hGuard : 0 < guard)
    (p : ι) (hp : p ∈ I) : StationaryUnaryRod A (clip p) rodMinimum rodBound clearance := by
  apply G.stationaryUnaryRod_of_normal_width hShort hBound hTransverse hWall hGuard p hp
  have ht : 0 < ((clip p).normalLength : ℤ) := by
    rw [(clip p).normalLength_cast]
    exact sub_pos.mpr (G.normal_positive p hp)
  have hw := Nat.le_of_dvd (Int.natCast_pos.mp ht) (clip p).normalLength_dvd
  change (rodMinimum : ℤ) ≤ (clip p).footprint.upper (clip p).normal - (clip p).normalStart
  rw [← (clip p).normalLength_cast]
  exact Int.ofNat_le.mpr (hNormal.trans hw)

theorem TwoAxisCondition.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (V : Finset τ) (parkedClip : τ → PeriodicMovieClip M movie) (parkGap parkMargin : ℕ)
      (mesh reach bound : ℕ),
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parked := V.biUnion (fun q => (parkedClip q).footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → V.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ parkGap →
    4 * mesh ≤ parkMargin →
    (∀ p ∈ V, G.machine.SeparatedBy (parkedClip p).footprint (parkGap : ℤ)) →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ S.time.active, ∀ q ∈ V, (old p).SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    ((V : Set τ).Pairwise fun p q => (parkedClip p).footprint.SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    (∀ p ∈ V, StationaryUnaryRod base (parkedClip p) minimum bound minimum) →
    (∀ p ∈ V, ∀ j ≠ (parkedClip p).normal, base.lower j + (parkMargin : ℤ) ≤ (parkedClip p).footprint.lower j ∧
      (parkedClip p).footprint.upper j + (parkMargin : ℤ) ≤ base.upper j) →
    (physical ∪ parked) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) := by
  obtain ⟨D, hD, make⟩ := hP.exists_uniform_wallPhaseMachineExterior_four_periodBound movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, make⟩ := make M hM hDM
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, solve⟩ := make laneCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ τ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 Gclose
    J O events side width depth margin outer guard G V parkedClip parkGap parkMargin mesh reach bound
    base old physical parked grow hLength hOldCount hLaneCount hGeom hSeparated hZero hMin hClear hOldGap
    hMesh hPeriod hReach hF hFatMesh hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth
    hGrow hGuardOld hParkGap hParkMesh hRoomPark hOldGrid hOldPark hLanePair hRods hTransverse
  obtain ⟨hNest, hSize, hWalls, hPair⟩ :=
    ScheduledMovieRealization.stationary_machine_geometry (S := S) hLength hGeom hSeparated
  have hProjected := (W.stationary_machine_columns hLength (fun p hp => (hGeom p hp).nested) hZero).1
  let lane (p : ↥V) := parkedClip p.val
  let laneBox (p : τ) := (parkedClip p).footprint
  have hLaneAway (p : τ) (hp : p ∈ V) : G.machine.SeparatedBy (laneBox p) (guard : ℤ) :=
    (hRoomPark p hp).lower_gap (Int.ofNat_le.mpr hParkGap)
  let X := G.appendObstacles V laneBox hLaneAway
  have hCount : Fintype.card ↥V ≤ laneCount := by simpa only [Fintype.card_coe] using hLaneCount
  have hActive : S.time.active.card ≤ oldCount := (Finset.card_le_card S.time.active_subset).trans hOldCount
  have hLaneReg (p : ↥V) : ∃ q ∈ J.disjSum V, Sum.elim O laneBox q = (lane p).footprint :=
    ⟨.inr p.val, Finset.inr_mem_disjSum.mpr p.property, rfl⟩
  have hOldReg (p : ι) (hp : p ∈ S.time.active) : ∃ q ∈ J.disjSum V, Sum.elim O laneBox q = old p := by
    obtain ⟨q, hq, hRead⟩ := hOldGrid p hp
    exact ⟨.inl q, Finset.inl_mem_disjSum.mpr hq, hRead⟩
  have hLaneWalls (p : ↥V) (j : Fin 3) :=
    (hRods p.val p.property).walls j
  have hHelper (p : ↥V) : ∃ j : Fin 3, j ≠ (lane p).normal ∧
      ((lane p).footprint.lower j = base.lower j ∨ 4 * (mesh : ℤ) ≤ (lane p).footprint.lower j - base.lower j) ∧
      ((lane p).footprint.upper j = base.upper j ∨ 4 * (mesh : ℤ) ≤ base.upper j - (lane p).footprint.upper j) := by
    let j := continuingHelperAxis (lane p).normal (lane p).normal
    have h := (continuingHelperAxis_ne (lane p).normal (lane p).normal).1
    obtain ⟨hl, hu⟩ := hTransverse p.val p.property j h
    have hCast : 4 * (mesh : ℤ) ≤ parkMargin := by exact_mod_cast hParkMesh
    exact ⟨j, h, Or.inr (by change _ ≤ (lane p).footprint.lower j at hl; omega),
      Or.inr (by change (lane p).footprint.upper j + _ ≤ _ at hu; omega)⟩
  have hAll := solve base lane S.time.active old (J.disjSum V) (Sum.elim O laneBox)
    events side width depth margin outer guard X 0 mesh reach bound hCount hActive hMesh hPeriod hReach
    hF hFatMesh hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld
    hLaneReg hOldReg (fun p => (hRods p.val p.property).nested) (fun p => (hRods p.val p.property).minWidth)
    hLaneWalls
    (fun p => (hRods p.val p.property).maxWidth) hHelper
    (fun p q hn => (hLanePair p.property q.property (fun h => hn (Subtype.ext h))).lower_gap
      (by exact_mod_cast hGrow.trans hParkGap)) hNest
    (fun p hp j => ⟨(Int.ofNat_le.mpr hMin).trans (hSize p hp j).1, (hSize p hp j).2⟩)
    (fun p hp j => ⟨(hWalls p hp j).1.imp_right ((Int.ofNat_le.mpr hClear).trans ·),
      (hWalls p hp j).2.imp_right ((Int.ofNat_le.mpr hClear).trans ·)⟩)
    (fun p hp q hq hn => (hPair hp hq hn).lower_gap (by exact_mod_cast hOldGap))
    (fun p hp q => (hOldPark p hp q.val q.property).lower_gap
      (by exact_mod_cast hGuardOld.trans hParkGap)) hProjected
  have hMask : (Finset.univ.biUnion fun p : ↥V => (lane p).footprint.finsetCells) = parked := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨p.val, p.property, hp⟩
    · intro hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, hu⟩
  rw [hMask] at hAll
  exact hAll

theorem TwoAxisCondition.exists_uniform_literalParkedMachineExterior_splitWalls_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (V : Finset τ) (parkedClip : τ → PeriodicMovieClip M movie) (parkGap parkMargin : ℕ)
      (mesh reach bound : ℕ),
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parked := V.biUnion (fun q => (parkedClip q).footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → V.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ parkGap →
    4 * mesh ≤ parkMargin →
    (∀ p ∈ V, G.machine.SeparatedBy (parkedClip p).footprint (parkGap : ℤ)) →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ S.time.active, ∀ q ∈ V, (old p).SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    ((V : Set τ).Pairwise fun p q => (parkedClip p).footprint.SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    (∀ p ∈ V, StationaryUnaryRod base (parkedClip p) minimum bound minimum) →
    (∀ p ∈ V, ∀ j ≠ (parkedClip p).normal, base.lower j + (parkMargin : ℤ) ≤ (parkedClip p).footprint.lower j ∧
      (parkedClip p).footprint.upper j + (parkMargin : ℤ) ≤ base.upper j) →
    (physical ∪ parked) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) :=
  (hP.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound movie).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

theorem TwoAxisCondition.exists_uniform_literalParkedMachineExterior_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (V : Finset τ) (parkedClip : τ → PeriodicMovieClip M movie) (parkGap parkMargin : ℕ)
      (mesh reach bound : ℕ),
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parked := V.biUnion (fun q => (parkedClip q).footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → V.card ≤ laneCount →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 oldBound Gclose (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (Gclose : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ g0 → clearance ≤ Gclose → 8 * mesh + 1 ≤ Gclose →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach → fat ≤ reach →
    2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, (2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ)) ≤ base.upper j - base.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < base.upper j - base.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < base.upper j - base.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outer →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ parkGap →
    4 * mesh ≤ parkMargin → minimum ≤ parkMargin →
    (∀ p ∈ V, G.machine.SeparatedBy (parkedClip p).footprint (parkGap : ℤ)) →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ S.time.active, ∀ q ∈ V, (old p).SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    ((V : Set τ).Pairwise fun p q => (parkedClip p).footprint.SeparatedBy (parkedClip q).footprint (parkGap : ℤ)) →
    (∀ p ∈ V, StationaryUnaryRod base (parkedClip p) minimum bound parkMargin) →
    (physical ∪ parked) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) := by
  obtain ⟨D, hD, begin⟩ := hP.exists_uniform_literalParkedMachineExterior_splitWalls_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, begin⟩ := begin M hM hDM
  refine ⟨minimum, hMinimum, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, solve⟩ := begin laneCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ τ _ A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 Gclose
    J O events side width depth margin outer guard G V parkedClip parkGap parkMargin mesh reach bound
    base old physical parked grow hLength hOldCount hLaneCount hGeom hSeparated hZero hMin hClear hOldGap
    hMesh hPeriod hReach hF hFatMesh hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth
    hGrow hGuardOld hParkGap hParkMesh hParkMin hRoomPark hOldGrid hOldPark hLanePair hRods
  apply solve W g0 Gclose J O events side width depth margin outer guard G V parkedClip parkGap parkMargin mesh reach bound
    hLength hOldCount hLaneCount hGeom hSeparated hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh
    hRoomPark hOldGrid hOldPark hLanePair _ (fun p hp => (hRods p hp).transverse)
  intro p hp
  have h := hRods p hp
  have hm := Int.ofNat_le.mpr hParkMin
  refine ⟨h.nested, h.minWidth, h.maxWidth, ?_, ?_, h.nonspan⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := h.transverse j hj
    change base.lower j + (minimum : ℤ) ≤ (parkedClip p).footprint.lower j ∧
      (parkedClip p).footprint.upper j + (minimum : ℤ) ≤ base.upper j
    exact ⟨by omega, by omega⟩
  · exact ⟨h.normal.1.imp_right (hm.trans ·), h.normal.2.imp_right (hm.trans ·)⟩

end ContinuousRectangleTilings

