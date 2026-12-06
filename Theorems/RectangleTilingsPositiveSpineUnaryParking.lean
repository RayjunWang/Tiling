import Theorems.RectangleTilingsPositiveSelectedMixedSpine
import Theorems.RectangleTilingsOriginalPhaseWrapperTransport
import Theorems.RectangleTilingsReservedUnaryParkingSlot
import Theorems.RectangleTilingsReindexFiniteCharge

/-! Apply the normal-first spine certificate to the literal unary slot. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ ν : Type} [Fintype ν] {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem tile_of_positivePhaseSpine
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (E : ι → HalfOpenLatticeBox 3) (F : ν → HalfOpenLatticeBox 3) :
    let slot := C.cell (unaryOrder I p.val)
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let live := I.erase p.val
    let rawRod := fun q => (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint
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
      FiniteRegionTiling Q (((phaseCapCells ambient axis window.start window.finish ∪
        N.biUnion (fun i => (W i).finsetCells)) \ physical) \ outside) →
      FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
        ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells))) →
    FiniteRegionTiling P (extrudedRegion movie slot.lower slot.width (ambient.finsetCells \ (physical ∪ raw)) \
      ((D.X p).incoming.movieCells ∪ (D.Y p).outgoing.movieCells)) := by
  intro slot axis eMovie f e A live rawRod raw outside Q H hZero hHeight hSource hContinue close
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
      (fun b i _ => hSource b i) (fun q hq i _ => hContinue q hq i) hHeight
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).1)
      (fun k hk => (H.slice _ (hCuts k hk).1 (hCuts k hk).2).2)
  exact close Finset.univ W hSlot hPos

end FixedRunParking.UnaryParkingConnectors

end ContinuousRectangleTilings

