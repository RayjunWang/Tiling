import Theorems.RectangleTilingsActualOrdinaryMixedSourceGeometry
import Theorems.RectangleTilingsCausalOutsideCollectorCatalogue

/-! Retiming a parked clip preserves its normal interval, while its
actual selected bank box certifies the new transverse clearances. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
noncomputable section

namespace ContinuousRectangleTilings

structure OutsidePortGeometry {M : ℕ+} {movie : Fin 4}
    (A : HalfOpenLatticeBox 3) (clip : PeriodicMovieClip M movie)
    (cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ) : Prop where
  collector : CollectorOriginalGeometry A clip cutoff minimum pad rawBound rawBound sourceGuard
  rod : StationaryUnaryRod A clip rodMinimum rawBound rodClearance
  normal_width : (exteriorMinimum : ℤ) ≤ clip.footprint.upper clip.normal - clip.footprint.lower clip.normal
  normal_contact : clip.footprint.NormalContactWidth A clip.normal (pad + (M : ℕ))

theorem OutsidePortGeometry.transport {M : ℕ+} {movie : Fin 4}
    {A : HalfOpenLatticeBox 3} {clip parked : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (G : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (shift : Site 3) (hFix : shift clip.normal = 0) (hNormal : parked.normal = clip.normal)
    (hShape : parked.footprint = (clip.translateFootprint shift).footprint)
    (hNest : parked.footprint.IsNestedIn A)
    (hTransverse : ∀ j ≠ parked.normal, A.lower j + (rodClearance : ℤ) ≤ parked.footprint.lower j ∧
      parked.footprint.upper j + (rodClearance : ℤ) ≤ A.upper j) :
    OutsidePortGeometry A parked cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hLow : parked.footprint.lower parked.normal = clip.footprint.lower clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.lower clip.normal = _
    rw [hFix, zero_add]
  have hUp : parked.footprint.upper parked.normal = clip.footprint.upper clip.normal := by
    rw [hNormal, hShape]
    change shift clip.normal + clip.footprint.upper clip.normal = _
    rw [hFix, zero_add]
  have hWidth (j : Fin 3) :
      parked.footprint.upper j - parked.footprint.lower j = clip.footprint.upper j - clip.footprint.lower j := by
    rw [hShape]
    change shift j + clip.footprint.upper j - (shift j + clip.footprint.lower j) = _
    omega
  refine ⟨G.collector.of_transverse_translate shift hFix hNormal hShape, ?_, ?_, ?_⟩
  · refine ⟨hNest, fun j => hWidth j ▸ G.rod.minWidth j, ?_, hTransverse, ?_, ?_⟩
    · intro j hj
      rw [hWidth]
      exact G.rod.maxWidth j (hNormal ▸ hj)
    · rw [hLow, hUp, hNormal]
      exact G.rod.normal
    · rw [hLow, hUp, hNormal]
      exact G.rod.nonspan
  · rw [hLow, hUp]
    exact G.normal_width
  · exact PeriodicMovieClip.normal_contact_of_transverse_translate
      ((pad + (M : ℕ) : ℕ) : ℤ) shift hFix hNormal hShape G.normal_contact

namespace ProjectedArray

theorem StationaryUnaryBatchGeometry.outsidePortGeometry
    {M : ℕ+} {movie : Fin 4} {ν : Type} {A : HalfOpenLatticeBox 3}
    {source : ν → PeriodicMovieClip M movie}
    {rodMinimum rawBound rodClearance pad minimumPort separation sourceGuard cutoff minimum exteriorMinimum : ℕ}
    (G : StationaryUnaryBatchGeometry A source rodMinimum rawBound rodClearance pad minimumPort separation sourceGuard)
    (hPositive : 0 < rodMinimum)
    (hShort : max cutoff minimum ≤ minimumPort)
    (hWall : max cutoff (pad + (M : ℕ)) ≤ rodClearance)
    (hNormal : ∀ p, (exteriorMinimum : ℤ) ≤
      (source p).footprint.upper (source p).normal - (source p).footprint.lower (source p).normal)
    (p : ν) :
    OutsidePortGeometry A (source p) cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  refine ⟨⟨?_, ?_, ?_, G.farEnd p⟩, G.rod p, hNormal p, G.contact p⟩
  · exact sub_pos.mp ((Int.natCast_pos.mpr hPositive).trans_le ((G.rod p).minWidth _))
  · intro j hj
    exact ⟨(Int.ofNat_le.mpr hShort).trans (G.width p j hj), by
      simpa only [min_self] using (G.rod p).maxWidth j hj⟩
  · exact ⟨(G.rod p).normal.1.imp id ((Int.ofNat_le.mpr hWall).trans ·),
      (G.rod p).normal.2.imp id ((Int.ofNat_le.mpr hWall).trans ·)⟩

namespace OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {A : HalfOpenLatticeBox 3}
  {τ κ : Type} {mesh : ℕ+} {phase : Site 3}
  {I : Finset τ} {J : Finset κ} {O : κ → HalfOpenLatticeBox 3}
  {side gap margin ports : ℕ} {P : Finset (Box 4)}
  {L : PreselectedTransverseLanes mesh phase A I J O side gap margin}
  {address : Fin C.count × Fin ports ↪ τ}
  {D : ∀ k : Fin C.count, OutsideCellBatch C movie A.finsetCells k}
  (F : ∀ k : Fin C.count, FixedBankCertificate (P := P) L address (D k))

include F in
theorem FixedBankCertificate.collector_retimedGeometry
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (hMargin : rodClearance ≤ margin)
    (G : ∀ p : Key D, OutsidePortGeometry A (originalAt D p).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (Y : Key D → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (parkedAt D p).outgoing)
    (forward : Bool) (p : Key D) :
    let clip := if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing
    clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) ∧
      OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  intro clip
  have hFoot : clip.footprint = (parkedAt D p).outgoing.footprint := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).footprint =
      (parkedAt D p).outgoing.footprint
    have h := congrArg PeriodicMovieClip.footprint (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hNormal : clip.normal = (parkedAt D p).outgoing.normal := by
    change (if forward then (Y p).outgoing else ((Y p).reflect 0).outgoing).normal =
      (parkedAt D p).outgoing.normal
    have h := congrArg PeriodicMovieClip.normal (hOut p)
    cases forward
    · simpa only [Bool.false_eq_true, if_false] using h
    · simpa only [if_true] using h
  have hLane : clip.footprint.IsNestedIn (L.box (FixedBankCertificate.familyKey F p, clip.normal)) := by
    rw [hFoot, hNormal]
    exact (F p.1).parked_in_bank p.2
  have hKey : FixedBankCertificate.familyKey F p ∈ I := (F p.1).key_mem p.2
  obtain ⟨shift, hFix, hAxis, hShape⟩ := (F p.1).parked_shape p.2
  refine ⟨hLane, (G p).transport shift hFix (hNormal.trans hAxis) (hFoot.trans hShape) ?_ ?_⟩
  · intro j
    have h := hLane j
    have hBase := L.nested (FixedBankCertificate.familyKey F p, clip.normal) hKey j
    exact ⟨hBase.1.trans h.1, h.2.1, h.2.2.trans hBase.2.2⟩
  · intro j hj
    have h := hLane j
    have hWalls := L.transverse_margin (FixedBankCertificate.familyKey F p, clip.normal) hKey j hj
    have hC := Int.ofNat_le.mpr hMargin
    exact ⟨by have hLo := h.1; have hWall := hWalls.1; omega,
      by have hHi := h.2.2; have hWall := hWalls.2; omega⟩

end OutsideCellBatch

namespace LiteralMoviePorts.OrientedUnaryParkingPlan

theorem sourceGeometry_toOutsideCellBatch
    {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
    {T : LiteralMoviePorts M movie face upper countBound forward U}
    {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
    (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
    {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
    (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
    (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
    (hArrival : hi ≤ arrival)
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (G : ∀ p, OutsidePortGeometry A (T.orientedParkingClip p) cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    ∀ p, OutsidePortGeometry A (batch.original p).outgoing cutoff minimum pad rawBound sourceGuard
      rodMinimum rodClearance exteriorMinimum := by
  intro batch p
  rw [Q.toOutsideCellBatch_source k hSource hStart hEnd hArrival p]
  exact G p

end LiteralMoviePorts.OrientedUnaryParkingPlan
end ProjectedArray
end ContinuousRectangleTilings
