import Theorems.RectangleTilingsPositiveSelectedMixedSpine
import Theorems.RectangleTilingsOriginalPhaseWrapperTransport
import Theorems.RectangleTilingsReservedUnaryParkingSlot
import Theorems.RectangleTilingsReindexFiniteCharge
import Theorems.RectangleTilingsReservedGroupedUnaryPhase

/-! Apply the normal-first spine certificate to the literal unary slot. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ ν σ : Type} [Fintype ν] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_of_positivePhaseSpine_withStationary
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie)
    (E : ι ⊕ σ → HalfOpenLatticeBox 3) (F : ν → HalfOpenLatticeBox 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (unaryOrder I) (unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let Q := deleteAxisPalette P movie
    PositivePhaseSpine (reindexPalette e Q) A window.start window.finish M gridMesh
      (fun j => basePhase (e j)) (reindexRegion e physical) (reindexRegion e outside) F →
    finiteRegionCharge Q (ambient.finsetCells \ physical) = 0 →
    0 < slot.width →
    (∀ b : Bool, ∀ v, ((if b then (R.parked p.val).footprint else (source p.val).footprint).reindex e).SeparatedBy (F v) 1) →
    (∀ q ∈ live, ∀ v, ((rawRod q).reindex e).SeparatedBy (F v) ((1 + growth : ℕ) : ℤ)) →
    (∀ {μ : Type} (N : Finset μ) (W : μ → HalfOpenLatticeBox 3),
      NativeSlotGeometry D p window gridMesh growth basePhase physical N W →
      (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis eMovie f e A moving live activeClip rawRod raw outside Q H hZero hHeight hSource hContinue close
  let W := fun q => (F q).reindex e.symm
  have hE : e 0 = axis := phaseNativeFirstEquiv_zero axis f
  obtain ⟨hRaw, hTile⟩ := originalPhaseWrapper_of_reindexed (P := Q) ambient axis e hE
    window.start window.finish Finset.univ F physical outside
  have hPhys := hRaw.mp H.physicalInWrapper
  have hPos := hTile.mp H.positive
  have hAmbient : physical ⊆ ambient.finsetCells := by
    have he : A.finsetCells = reindexRegion e ambient.finsetCells :=
      HalfOpenLatticeBox.reindex_finsetCells ambient e
    have h := H.physicalInAmbient
    rw [he] at h
    exact Finset.map_subset_map.mp h
  have hCuts (k : ℕ) (hk : k < window.n) :
      window.start ≤ window.start + ((k * (M : ℕ) : ℕ) : ℤ) ∧
        window.start + ((k * (M : ℕ) : ℕ) : ℤ) < window.finish := by
    refine ⟨by omega, ?_⟩
    unfold SelectedLiteralPhaseWindow.finish
    have hm := Nat.mul_lt_mul_of_pos_right hk M.pos
    exact Int.add_lt_add_left (Int.ofNat_lt.mpr hm) _
  have hSlot : NativeSlotGeometry D p window gridMesh growth basePhase physical Finset.univ W :=
    NativeSlotGeometry.of_nativeFirst_planar_family hP hM D p window gridMesh growth basePhase physical Finset.univ F
      (fun i _ => H.normal i) hPhys hAmbient hZero (fun i _ => H.fineCuts i)
      (fun b i _ => hSource b i)
      (fun q hq i _ => hContinue (.inl q) (Finset.inl_mem_disjSum.mpr hq) i) hHeight
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).1)
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).2)
  have hFixed (q : σ) (hq : q ∈ fixed) (v : ν) (_ : v ∈ (Finset.univ : Finset ν)) :
      (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ) := by
    have h := hContinue (.inr q) (Finset.inr_mem_disjSum.mpr hq) v
    obtain ⟨j, hj⟩ := h
    refine ⟨e j, ?_⟩
    simpa only [W, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.symm_apply_apply] using hj
  exact close Finset.univ W hSlot hFixed hPos

end FixedRunParking.UnaryParkingConnectors

namespace FixedRunParking.UnaryParkingConnectors

open scoped Classical

variable {ι κ υ σ : Type} [Fintype υ] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_reserved_grouped_phase_withStationary
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth minimum capMinimum oldBound rodBound nativeCount foreignCount : ℕ)
    (guard width height : ℤ)
    (basePhase : Site 3) (physical : Finset (Site 3))
    (fixed : Finset σ) (fixedClip : σ → PeriodicMovieClip M movie)
    (boxes : υ → HalfOpenLatticeBox 3) (E : ι ⊕ σ → HalfOpenLatticeBox 3) (helper : ι ⊕ σ → Fin 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let e := phaseNativeCoordinates movie axis
    let A := ambient.reindex e
    let moving := I.erase p.val
    let live := moving.disjSum fixed
    let activeClip := Sum.elim (R.state (unaryOrder I) (unaryOrder I p.val)) fixedClip
    let rawRod := fun q => (activeClip q).footprint
    let raw := live.biUnion (fun q => (rawRod q).finsetCells)
    let outside := live.biUnion (fun q => (E q).finsetCells)
    let grouped := Finset.univ.biUnion (fun i => (boxes i).finsetCells)
    let ends := fun b : Bool => if b then (R.parked p.val).footprint else (source p.val).footprint
    let foreign := unaryPhaseForeign e E ends
    let foreignIndex := live.disjSum (Finset.univ : Finset Bool)
    let continuing := live.disjSum (∅ : Finset Bool)
    let normal := unaryPhaseForeignNormal e axis (fun q => (activeClip q).normal)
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
      (∀ q ∈ fixed, ∀ v ∈ N, (fixedClip q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)) →
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis e A moving live activeClip rawRod raw outside grouped ends foreign foreignIndex continuing normal helperAt grid Q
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
  letI : Fintype H'.key := H'.finite
  apply tile_of_positivePhaseSpine_withStationary hP hM D p window gridMesh growth basePhase physical fixed fixedClip
    E H'.W H'.positive hZero hHeight _ _ close
  · intro b i
    have h := (H'.clearance (Sum.inr b) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ b)) i).symm
    exact h.weaken_gap (by have hn := Int.natCast_nonneg growth; push_cast at *; omega)
  · intro q hq i
    have h := (H'.clearance (Sum.inl q) (Finset.inl_mem_disjSum.mpr hq) i).symm
    exact h.mono_endpoints (fun j => ⟨(((hNest q hq).reindex e) j).1, (((hNest q hq).reindex e) j).2.2⟩)


end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
