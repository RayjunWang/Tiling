import Theorems.RectangleTilingsConstructedUnaryParkingSlot
import Theorems.RectangleTilingsNativePhaseSliceReadback
import Theorems.RectangleTilingsPhaseAlignedNativeCharge
import Theorems.RectangleTilingsPhaseAxisRotation

/-! Assemble the exact unary slot certificate from actual normal-first
producer boxes and their derived planar exterior. Charge and movie-product
paths are proved here, rather than supplied as slot premises. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes
open scoped Classical

private theorem box_reindex_inverse (B : HalfOpenLatticeBox 3) (e : Fin 3 ≃ Fin 3) :
    (B.reindex e).reindex e.symm = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [HalfOpenLatticeBox.reindex, reindexSite_apply]

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ ν : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}

theorem NativeSlotGeometry.of_nativeFirst_planar_family
    (hP : TwoAxisCondition P) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (N : Finset ν) (F : ν → HalfOpenLatticeBox 3) :
    let axis := (source p.val).normal
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let A := ambient.reindex e
    let W := fun q => (F q).reindex e.symm
    (∀ q ∈ N, (F q).IsNestedIn (A.axisSlab 0 window.start window.finish) ∧
      (F q).lower 0 ≡ window.start [ZMOD (M : ℤ)] ∧ (F q).upper 0 ≡ window.start [ZMOD (M : ℤ)]) →
    physical ⊆ phaseCapCells ambient axis window.start window.finish ∪ N.biUnion (fun q => (W q).finsetCells) →
    physical ⊆ ambient.finsetCells →
    finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ physical) = 0 →
    (∀ q ∈ N, ∀ j ≠ (0 : Fin 3),
      (F q).lower j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase (e j)) gridMesh ∧
      (F q).upper j ∈ wallTrimmedGridCuts (A.lower j) (A.upper j) (basePhase (e j)) gridMesh) →
    (∀ b : Bool, ∀ q ∈ N,
      ((if b then (R.parked p.val).footprint else (source p.val).footprint).reindex e).SeparatedBy (F q) 1) →
    (∀ q ∈ I.erase p.val, ∀ v ∈ N,
      ((R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.reindex e).SeparatedBy (F v) ((1 + growth : ℕ) : ℤ)) →
    0 < (C.cell (unaryOrder I p.val)).width →
    (∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      RegionPathConnected LatticeUnitAdjacent
        ((tailLatticeBox A).cells \ {u | liftSite z u ∈ N.biUnion (fun q => (F q).finsetCells)})) →
    (∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      ((tailLatticeBox A).cells \ {u | liftSite z u ∈ N.biUnion (fun q => (F q).finsetCells)}).Nonempty) →
    NativeSlotGeometry D p window gridMesh growth basePhase physical N W := by
  intro axis eMovie f e A W hNative hPhysical hInside hRaw hGrid hSources hContinuing hHeight hConn hNE
  have hAxis : e 0 = axis := phaseNativeFirstEquiv_zero axis f
  have hInvAxis : e.symm axis = 0 := by rw [← hAxis, Equiv.symm_apply_apply]
  have hPhase (q : ν) (hq : q ∈ N) :
      (W q).lower axis ≡ window.start [ZMOD (M : ℤ)] ∧
      (W q).upper axis ≡ window.start [ZMOD (M : ℤ)] := by
    simpa only [W, HalfOpenLatticeBox.reindex, reindexSite_apply, hInvAxis] using (hNative q hq).2
  have hNativeNest (q : ν) (hq : q ∈ N) :
      (W q).IsNestedIn (ambient.axisSlab axis window.start window.finish) := by
    have hn := (hNative q hq).1.reindex e.symm
    have heq : (A.axisSlab 0 window.start window.finish).reindex e.symm =
        ambient.axisSlab axis window.start window.finish := by
      rw [HalfOpenLatticeBox.reindex_axisSlab]
      change ((ambient.reindex e).reindex e.symm).axisSlab (e 0) _ _ = _
      rw [box_reindex_inverse, hAxis]
    rw [heq] at hn
    exact hn
  have hQPeriod (T : Box 3) (hT : T ∈ deleteAxisPalette P movie) (j : Fin 3) : (T j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact hM S hS (movie.succAbove j)
  have paths (k : ℕ) (hk : k < window.n) := by
    let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    have hZ : z ≡ window.start [ZMOD (M : ℤ)] := by
      have hd : (M : ℕ) ∣ k * (M : ℕ) := dvd_mul_left _ _
      simpa only [z, add_zero] using (Int.ModEq.refl window.start).add
        (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hd))
    exact nativeFirst_phaseSlice_to_moviePrisms ambient axis f N F M z
      (C.cell (unaryOrder I p.val)).lower (C.cell (unaryOrder I p.val)).width hHeight
      (fun q hq => (hNative q hq).2.2.trans hZ.symm) (hConn k hk) (hNE k hk)
  refine ⟨fun q hq => ⟨hNativeNest q hq, hPhase q hq⟩,
    (hP.deleteAxisPalette movie).phaseAlignedBoxUnion_charge_zero_three M hQPeriod N W axis window.start hPhase,
    hPhysical, hInside, hRaw, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq j hj
    have hk : e.symm j ≠ 0 := by intro he; apply hj; rw [← e.apply_symm_apply j, he, hAxis]
    simpa only [W, A, HalfOpenLatticeBox.reindex, reindexSite_apply, Equiv.apply_symm_apply] using
      hGrid q hq (e.symm j) hk
  · intro b q hq
    simpa only [box_reindex_inverse] using (hSources b q hq).reindex e.symm
  · dsimp only
    intro k hk
    exact (paths k hk).1
  · dsimp only
    intro k hk
    exact (paths k hk).2
  · intro q hq v hv
    simpa only [box_reindex_inverse] using (hContinuing q hq v hv).reindex e.symm

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings
