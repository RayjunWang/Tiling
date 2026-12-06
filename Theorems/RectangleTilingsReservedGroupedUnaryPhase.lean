import Theorems.RectangleTilingsUniformFourPhaseSpine
import Theorems.RectangleTilingsActualSpineUnaryParking
import Theorems.RectangleTilingsActualSpineRestoreGroupedPhysical
import Theorems.RectangleTilingsReindexedWindowCapReadback
import Theorems.RectangleTilingsUnaryPhaseForeignRegistry

/-! Fill the actual unary phase in its normal-first chart. The original
physical held footprints are restored before applying the parking move. -/

set_option autoImplicit false
set_option maxHeartbeats 8200000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ υ : Type} [Fintype υ] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_reserved_grouped_phase
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth minimum capMinimum oldBound rodBound nativeCount foreignCount : ℕ)
    (guard width height : ℤ)
    (basePhase : Site 3) (physical : Finset (Site 3))
    (boxes : υ → HalfOpenLatticeBox 3) (E : ι → HalfOpenLatticeBox 3) (helper : ι → Fin 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let e := phaseNativeCoordinates movie axis
    let A := ambient.reindex e
    let live := I.erase p.val
    let rawRod := fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let grouped := Finset.univ.biUnion (fun i => (boxes i).finsetCells)
    let ends := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
    let foreign := unaryPhaseForeign e E ends
    let foreignIndex := live.disjSum (Finset.univ : Finset Bool)
    let continuing := live.disjSum (∅ : Finset Bool)
    let normal := unaryPhaseForeignNormal e axis (fun q => (source q).normal)
    let helperAt := Sum.elim (fun q => e.symm (helper q)) (fun _ => 0)
    let grid := fun j => basePhase (e j)
    let Q := deleteAxisPalette P movie
    ProjectedPhaseSpineAt (phaseNativePalette P movie axis) M gridMesh minimum capMinimum oldBound rodBound
      (pad + (M : ℕ)) nativeCount foreignCount (1 + growth) guard width height →
    ProjectedPhaseInputs A (fun i => (boxes i).reindex e) foreignIndex continuing foreign normal helperAt
      window.start window.finish grid M gridMesh minimum oldBound rodBound (1 + growth) guard width height →
    Fintype.card υ ≤ nativeCount → live.card + 2 ≤ foreignCount → capMinimum ≤ pad →
    physical ⊆ grouped → grouped ⊆ ambient.finsetCells →
    Disjoint outside grouped → FiniteRegionTiling Q (grouped \ physical) →
    finiteRegionCharge Q (ambient.finsetCells \ physical) = 0 →
    0 < slot.width → (∀ q ∈ live, (rawRod q).IsNestedIn (E q)) →
    (∀ {μ : Type} (N : Finset μ) (W : μ → HalfOpenLatticeBox 3),
      NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis e A live rawRod raw outside grouped ends foreign foreignIndex continuing normal helperAt grid Q
    solve input hCountRaw hCountRod hPad hSub hIn hAway hPatch hZero hHeight hNest close
  have hE : e 0 = (source p.val).phaseGroup.1 := phaseNativeCoordinates_zero movie axis
  obtain ⟨_, _, _, hCapLo, hCapHi, hCap⟩ := window.reindexedCapReadback e hE
  have hCap' (b : Bool) : phaseCapSideDepth A window.start window.finish b = 0 ∨
      capMinimum ≤ phaseCapSideDepth A window.start window.finish b := (hCap b).imp_right (hPad.trans ·)
  have hRodCount : foreignIndex.card ≤ foreignCount := by
    change (live.disjSum (Finset.univ : Finset Bool)).card ≤ foreignCount
    rwa [Finset.card_disjSum, Finset.card_univ, Fintype.card_bool]
  have hGroupedZero := grouped_physical_complement_charge_zero hSub hIn hZero hPatch
  have hNorm := (finiteRegionCharge_reindex_zero_iff e Q (ambient.finsetCells \ grouped)).mpr hGroupedZero
  rw [reindexRegion_sdiff, ← HalfOpenLatticeBox.reindex_finsetCells, ← unaryPhaseRaw_reindex e boxes] at hNorm
  obtain ⟨H⟩ := solve A (fun i => (boxes i).reindex e) foreignIndex continuing foreign normal helperAt
    window.start window.finish grid hCountRaw hRodCount hCap' hCapLo hCapHi input hNorm
  have hg := unaryPhaseRaw_reindex e boxes
  have hf := unaryPhaseForeign_reserved e live E ends
  rw [hg, hf] at H
  have hpSub : reindexRegion e physical ⊆ reindexRegion e grouped := Finset.map_subset_map.mpr hSub
  have hpAway : Disjoint (reindexRegion e outside) (reindexRegion e grouped) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp hAway ((mem_reindexRegion _ _ _).mp hu) ((mem_reindexRegion _ _ _).mp hv)
  have hpPatch := hPatch.reindex e
  rw [reindexRegion_sdiff] at hpPatch
  have H' := H.restore_physical hpSub hpAway hpPatch
  exact tile_of_actualPositivePhaseSpine hP hM D p window gridMesh growth
    (8 * (nativeCount + 8) + 1 + nativeCount + 32) basePhase physical E foreignIndex foreign
    (fun b => Sum.inr b) (fun q => Sum.inl q) ⟨H'⟩ hZero hHeight
    (fun b => ⟨Finset.inr_mem_disjSum.mpr (Finset.mem_univ b), rfl⟩)
    (fun q hq => ⟨Finset.inl_mem_disjSum.mpr hq, rfl, hNest q hq⟩) close

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

