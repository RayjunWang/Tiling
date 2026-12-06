import Theorems.RectangleTilingsActualBankedCenterCatalogue
import Theorems.RectangleTilingsLiteralParkedMachineExterior

/-! Solve both projected machine exteriors around the same actual parked
outside channels used by the center. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray StraightMovieBridge
open ScheduledMovieRealization (bankObstacleKeys)
open scoped Classical

theorem TwoAxisCondition.exists_uniform_bankedMachineExteriors_four_periodBound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (EL : Finset α) (YL : α → StraightMovieBridge M movie)
      (ER : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ) (mesh reach bound : ℕ)
      {cutoff sourceMinimum pad rawBound portBound sourceGuard : ℕ},
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parkedL := EL.biUnion (fun p => (YL p).outgoing.footprint.finsetCells)
    let parkedR := ER.biUnion (fun p => (YR p).outgoing.footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → EL.card ≤ laneCount → ER.card ≤ laneCount →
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
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ bankGap → 4 * mesh ≤ bankMargin →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ EL.disjSum ER, key p ∈ keys) →
    (∀ p ∈ EL.disjSum ER, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal))) →
    CollectorSpatialCatalogue M movie base (EL.disjSum ER) (continuingLaneClip YL YR)
      (bankObstacleKeys I) (W.bankObstacle G.machine) cutoff sourceMinimum pad rawBound portBound sourceGuard →
    minimum ≤ max cutoff sourceMinimum → min rawBound portBound ≤ bound →
    minimum ≤ sourceGuard → minimum ≤ max cutoff (pad + (M : ℕ)) →
    (∀ p ∈ EL.disjSum ER, let c := continuingLaneClip YL YR p
      (minimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal) →
    (physical ∪ parkedL) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) ∧
    (physical ∪ parkedR) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) := by
  obtain ⟨D, hD, init⟩ := hP.exists_uniform_literalParkedMachineExterior_splitWalls_four_periodBound movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMinimum, hMinimumPeriod, init⟩ := init M hM hDM
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClearance, solve⟩ := init laneCount oldCount oldBound
  refine ⟨fat, clearance, hFat, hClearance, ?_⟩
  intro ι κ τ α β _ A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 Gclose
    J O events side width depth margin outer guard G EL YL ER YR bankMesh phase keys bankSide bankGap bankMargin
    bank key mesh reach bound cutoff sourceMinimum pad rawBound portBound sourceGuard base old physical parkedL parkedR grow
    hLength hOldCount hCountL hCountR hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh hOldGrid
    hKey hAddress hCatalogue hShort hBound hSourceGuard hWall hNormal
  let lane := continuingLaneClip YL YR
  obtain ⟨hPair, hMachine, hPhysical⟩ :=
    W.literal_parked_machine_clearance bank (EL.disjSum ER) lane key hKey
      (fun _ _ _ _ h => key.injective h) hAddress
  have hRods (p : α ⊕ β) (hp : p ∈ EL.disjSum ER) : StationaryUnaryRod base (lane p) minimum bound minimum :=
    hCatalogue.stationaryUnaryRod_of_normal_width hShort hBound hSourceGuard hWall
      (hMinimum.trans_le hSourceGuard) p hp (hNormal p hp)
  have hMargin (p : α ⊕ β) (hp : p ∈ EL.disjSum ER) (j : Fin 3) (hj : j ≠ (lane p).normal) :
      base.lower j + (bankMargin : ℤ) ≤ (lane p).footprint.lower j ∧
      (lane p).footprint.upper j + (bankMargin : ℤ) ≤ base.upper j := by
    have h := bank.transverse_margin (key p, (lane p).normal) (hKey p hp) j hj
    have hn := hAddress p hp j
    change base.lower j + (bankMargin : ℤ) ≤ (bank.box (key p, (lane p).normal)).lower j ∧
      (bank.box (key p, (lane p).normal)).upper j + (bankMargin : ℤ) ≤ base.upper j at h
    change (bank.box (key p, (lane p).normal)).lower j ≤ (lane p).footprint.lower j ∧
      (lane p).footprint.lower j ≤ (lane p).footprint.upper j ∧
      (lane p).footprint.upper j ≤ (bank.box (key p, (lane p).normal)).upper j at hn
    exact ⟨by omega, by omega⟩
  let common {σ : Type} := solve (τ := σ) W g0 Gclose J O events side width depth margin outer guard G
  have left := common EL (fun p => (YL p).outgoing) bankGap bankMargin mesh reach bound
    hLength hOldCount hCountL hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh
    (fun p hp => hMachine (.inl p) (Finset.inl_mem_disjSum.mpr hp)) hOldGrid
    (fun p hp q hq => hPhysical p hp (.inl q) (Finset.inl_mem_disjSum.mpr hq))
    (fun p hp q hq hne => hPair (Finset.inl_mem_disjSum.mpr hp) (Finset.inl_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inl.inj h)))
    (fun p hp => hRods (.inl p) (Finset.inl_mem_disjSum.mpr hp))
    (fun p hp => hMargin (.inl p) (Finset.inl_mem_disjSum.mpr hp))
  have right := common ER (fun p => (YR p).outgoing) bankGap bankMargin mesh reach bound
    hLength hOldCount hCountR hGeom hSep hZero hMin hClear hOldGap hMesh hPeriod hReach hF hFatMesh
    hExt hOldExt hRoomExt hWidth hDepth hOuter hLat hDpth hGrow hGuardOld hParkGap hParkMesh
    (fun p hp => hMachine (.inr p) (Finset.inr_mem_disjSum.mpr hp)) hOldGrid
    (fun p hp q hq => hPhysical p hp (.inr q) (Finset.inr_mem_disjSum.mpr hq))
    (fun p hp q hq hne => hPair (Finset.inr_mem_disjSum.mpr hp) (Finset.inr_mem_disjSum.mpr hq)
      (fun h => hne (Sum.inr.inj h)))
    (fun p hp => hRods (.inr p) (Finset.inr_mem_disjSum.mpr hp))
    (fun p hp => hMargin (.inr p) (Finset.inr_mem_disjSum.mpr hp))
  exact ⟨left.1, left.2, right.1, right.2⟩

theorem TwoAxisCondition.exists_uniform_bankedMachineExteriors_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {ι κ τ α β : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie}
      {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 Gclose : ℕ)
      (J : Finset κ) (O : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outer guard : ℕ)
      (G : SharedMovieEndpointGrid M events (projectedLatticeBox A movie) J O side width depth margin outer guard)
      (EL : Finset α) (YL : α → StraightMovieBridge M movie)
      (ER : Finset β) (YR : β → StraightMovieBridge M movie)
      {bankMesh : ℕ+} {phase : Site 3} {keys : Finset τ} {bankSide bankGap bankMargin : ℕ}
      (bank : PreselectedTransverseLanes bankMesh phase (projectedLatticeBox A movie) keys
        (bankObstacleKeys I) (W.bankObstacle G.machine) bankSide bankGap bankMargin)
      (key : α ⊕ β ↪ τ) (mesh reach bound : ℕ)
      {cutoff sourceMinimum pad rawBound portBound sourceGuard : ℕ},
    let base := projectedLatticeBox A movie
    let old := fun p => projectedLatticeBox (B p) movie
    let physical := S.time.active.biUnion (fun p => (old p).finsetCells)
    let parkedL := EL.biUnion (fun p => (YL p).outgoing.footprint.finsetCells)
    let parkedR := ER.biUnion (fun p => (YR p).outgoing.footprint.finsetCells)
    let grow := max (4 * mesh) (reach + 2 * mesh)
    0 < length → I.card ≤ oldCount → EL.card ≤ laneCount → ER.card ≤ laneCount →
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
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard → guard ≤ bankGap → 4 * mesh ≤ bankMargin →
    (∀ p ∈ S.time.active, ∃ q ∈ J, O q = old p) →
    (∀ p ∈ EL.disjSum ER, key p ∈ keys) →
    (∀ p ∈ EL.disjSum ER, (continuingLaneClip YL YR p).footprint.IsNestedIn
      (bank.box (key p, (continuingLaneClip YL YR p).normal))) →
    CollectorSpatialCatalogue M movie base (EL.disjSum ER) (continuingLaneClip YL YR)
      (bankObstacleKeys I) (W.bankObstacle G.machine) cutoff sourceMinimum pad rawBound portBound sourceGuard →
    minimum ≤ max cutoff sourceMinimum → min rawBound portBound ≤ bound →
    minimum ≤ sourceGuard → minimum ≤ max cutoff (pad + (M : ℕ)) →
    (∀ p ∈ EL.disjSum ER, let c := continuingLaneClip YL YR p
      (minimum : ℤ) ≤ c.footprint.upper c.normal - c.footprint.lower c.normal) →
    (physical ∪ parkedL) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedL) ∪ G.machine.finsetCells)) ∧
    (physical ∪ parkedR) ⊆ base.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (base.finsetCells \ ((physical ∪ parkedR) ∪ G.machine.finsetCells)) :=
  (hP.exists_uniform_bankedMachineExteriors_four_periodBound movie).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
