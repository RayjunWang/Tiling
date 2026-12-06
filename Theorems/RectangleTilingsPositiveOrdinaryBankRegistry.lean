import Theorems.RectangleTilingsPositiveAppendedOrdinaryRecoding
import Theorems.RectangleTilingsActualCapStartupContracts
import Theorems.RectangleTilingsHeldArrayRegistryGeometry

/-! Invoke the stationary-aware unary collar on the active native, array,
and previously parked footprints of an ordinary event. -/
set_option autoImplicit false
set_option maxHeartbeats 10500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open LiteralMoviePorts
open scoped Classical

structure OrdinaryRecodingActiveGeometry {ι : Type} {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}
    (A : HalfOpenLatticeBox 3) (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
    (store : ArrayBoundary P movie scale) (minimumPhysical physicalBound nativeGuard : ℕ) : Prop where
  nativeNest : ∀ i ∈ nativeKeys, (native i).IsNestedIn A
  nativeWidth : ∀ i ∈ nativeKeys, ∀ j,
    (minimumPhysical : ℤ) ≤ (native i).upper j - (native i).lower j ∧
      (native i).upper j - (native i).lower j ≤ (physicalBound : ℤ)
  nativeWalls : ∀ i ∈ nativeKeys, ∀ j,
    ((native i).lower j = A.lower j ∨ (nativeGuard : ℤ) ≤ (native i).lower j - A.lower j) ∧
      ((native i).upper j = A.upper j ∨ (nativeGuard : ℤ) ≤ A.upper j - (native i).upper j)
  nativePair : (nativeKeys : Set ι).Pairwise fun p q => (native p).SeparatedBy (native q) (nativeGuard : ℤ)
  heldNest : ∀ p ∈ store.carriers, (arrayFootprint movie (store.atom p) scale).IsNestedIn A
  heldWidth : ∀ p ∈ store.carriers, ∀ j,
    (minimumPhysical : ℤ) ≤ (arrayFootprint movie (store.atom p) scale).upper j -
      (arrayFootprint movie (store.atom p) scale).lower j ∧
      (arrayFootprint movie (store.atom p) scale).upper j - (arrayFootprint movie (store.atom p) scale).lower j ≤
        (physicalBound : ℤ)
  heldWalls : ∀ p ∈ store.carriers, ∀ j,
    A.lower j + (nativeGuard : ℤ) ≤ (arrayFootprint movie (store.atom p) scale).lower j ∧
      (arrayFootprint movie (store.atom p) scale).upper j + (nativeGuard : ℤ) ≤ A.upper j
  heldPair : (store.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
    (arrayFootprint movie (store.atom p) scale).SeparatedBy (arrayFootprint movie (store.atom q) scale) (nativeGuard : ℤ)
  cross : ∀ i ∈ nativeKeys, ∀ p ∈ store.carriers,
    (native i).SeparatedBy (arrayFootprint movie (store.atom p) scale) (nativeGuard : ℤ)

namespace LiteralMoviePorts.OrientedUnaryParkingPlan

variable {τ κ ι σ : Type} {P : Finset (Box 4)} {M mesh : ℕ+} {movie : Fin 4}
  {phase : Site 3} {B : HalfOpenLatticeBox 3} {keys : Finset τ}
  {J : Finset κ} {O : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  (L : PreselectedTransverseLanes mesh phase B keys J O side gap margin)
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {W : EventInterval} {minWidth slotNeed scale : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T B J O W W.upper gap margin minWidth slotNeed)
  (key : Fin T.count → τ) (hKey : ∀ p, key p ∈ keys)
  (hDest : ∀ p, (Q.parking.parked p).footprint.IsNestedIn (L.box (key p, (T.orientedParkingClip p).normal)))
  (nativeKeys : Finset ι) (native : ι → HalfOpenLatticeBox 3)
  (held : ArrayBoundary P movie scale) (fixed : Finset σ) (clip : σ → PeriodicMovieClip M movie)
  (before : σ → τ)
  (hNative : ∀ q ∈ nativeKeys, ∃ j ∈ J, (native q).IsNestedIn (O j))
  (hHeld : ∀ q ∈ held.carriers, ∃ j ∈ J, (arrayFootprint movie (held.atom q) scale).IsNestedIn (O j))
  (hFixed : ∀ q ∈ fixed, before q ∈ keys ∧
    (clip q).footprint.IsNestedIn (L.box (before q, (clip q).normal)))
  (hCausal : ∀ p q, q ∈ fixed → before q ≠ key p)

include L key hKey hDest before hNative hHeld hFixed hCausal in
 theorem positive_withBankRecodingRegistry
    {minimumPort minimumPhysical rodMinimum rawBound pad clearance separation physicalBound nativeCount sourceCount
      nativeGuard sourceGap room : ℕ}
    (fill : ActualCapPositiveParkingCompilerWithFixed P M movie minimumPort minimumPhysical rodMinimum rawBound
      minWidth pad clearance separation slotNeed physicalBound nativeCount sourceCount nativeGuard sourceGap room)
    (residue : Site 3) (hMargin : clearance ≤ margin) (hGap : sourceGap ≤ gap)
    (hCount : T.count + fixed.card ≤ sourceCount) (hNativeCount : nativeKeys.card + held.carriers.card ≤ nativeCount)
    (hRod : ∀ p, StationaryUnaryRod B (T.orientedParkingClip p) rodMinimum rawBound clearance)
    (hContact : ∀ p, let X := T.orientedParkingClip p
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hWidth : ∀ p j, j ≠ (T.orientedParkingClip p).normal →
      (minimumPort : ℤ) ≤ (T.orientedParkingClip p).footprint.upper j - (T.orientedParkingClip p).footprint.lower j)
    (hSourcePair : Pairwise fun p q => (T.orientedParkingClip p).footprint.SeparatedBy
      (T.orientedParkingClip q).footprint (separation : ℤ))
    (hSourceNative : ∀ p q, q ∈ nativeKeys →
      (T.orientedParkingClip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hSourceHeld : ∀ p q, q ∈ held.carriers →
      (T.orientedParkingClip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hSourceFixed : ∀ p q, q ∈ fixed →
      (T.orientedParkingClip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedRod : ∀ q ∈ fixed, StationaryUnaryRod B (clip q) rodMinimum rawBound clearance)
    (hFixedContact : ∀ q ∈ fixed, let X := clip q
      (X.footprint.lower X.normal = B.lower X.normal ∨ X.footprint.upper X.normal = B.upper X.normal) →
        ((pad + (M : ℕ) : ℕ) : ℤ) ≤ X.footprint.upper X.normal - X.footprint.lower X.normal)
    (hFixedPair : (fixed : Set σ).Pairwise fun p q => (clip p).footprint.SeparatedBy (clip q).footprint (sourceGap : ℤ))
    (hFixedNative : ∀ p ∈ fixed, ∀ q ∈ nativeKeys, (clip p).footprint.SeparatedBy (native q) (sourceGap : ℤ))
    (hFixedHeld : ∀ p ∈ fixed, ∀ q ∈ held.carriers,
      (clip p).footprint.SeparatedBy (arrayFootprint movie (held.atom q) scale) (sourceGap : ℤ))
    (hHeight : (M : ℕ) ≤ Q.chronology.height) (hHeldHeight : ∀ p ∈ held.carriers, held.height p ≤ (M : ℕ))
    (hRoom : ∀ j, (room : ℤ) ≤ B.upper j - B.lower j)
    (activeGeom : OrdinaryRecodingActiveGeometry B nativeKeys native held minimumPhysical physicalBound nativeGuard) :
    let physical := nativeKeys.biUnion (fun q => (native q).finsetCells)
    let prior := fixed.biUnion (fun q => (clip q).footprint.finsetCells)
    finiteRegionCharge (deleteAxisPalette P movie) (B.finsetCells \ ((physical ∪ prior) ∪ held.footprintSupport)) = 0 →
      PositiveArrayStage B.finsetCells held held
        (extrudedRegion movie W.lower Q.chronology.height (physical ∪ prior) ∪
          Q.steps.literalBridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper))
        W.lower Q.chronology.height := by
  intro physical prior hZero
  let R := Q.withBankRecodingRegistry L key hKey hDest nativeKeys native held fixed clip before
    hNative hHeld hFixed hCausal
  let active := OrdinaryRecodingRegistry.active nativeKeys held σ
  let box := OrdinaryRecodingRegistry.box native held clip
  have hCount' : (Finset.univ : Finset (Fin T.count)).card + fixed.card ≤ sourceCount := by simpa using hCount
  have hActiveCount : active.card ≤ nativeCount := by rwa [OrdinaryRecodingRegistry.active_card]
  have hSource (p : Fin T.count) (q : ι ⊕ (ArrayCarrier P ⊕ σ))
      (hq : q ∈ OrdinaryRecodingRegistry.keys nativeKeys held fixed) :
      (T.orientedParkingClip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | (q | q)
    · exact hSourceNative p q (Finset.inl_mem_disjSum.mp hq)
    · exact hSourceHeld p q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact hSourceFixed p q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
  have hFixedActive (p : σ) (hp : p ∈ fixed) (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) :
      (clip p).footprint.SeparatedBy (box q) (sourceGap : ℤ) := by
    rcases q with q | (q | q)
    · exact hFixedNative p hp q (Finset.inl_mem_disjSum.mp hq)
    · exact hFixedHeld p hp q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hNest (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) : (box q).IsNestedIn B := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeNest q (Finset.inl_mem_disjSum.mp hq)
    · exact activeGeom.heldNest q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hSize (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) (j : Fin 3) :
      (minimumPhysical : ℤ) ≤ (box q).upper j - (box q).lower j ∧
        (box q).upper j - (box q).lower j ≤ (physicalBound : ℤ) := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeWidth q (Finset.inl_mem_disjSum.mp hq) j
    · exact activeGeom.heldWidth q (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)) j
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hWall (q : ι ⊕ (ArrayCarrier P ⊕ σ)) (hq : q ∈ active) (j : Fin 3) :
      ((box q).lower j = B.lower j ∨ (nativeGuard : ℤ) ≤ (box q).lower j - B.lower j) ∧
        ((box q).upper j = B.upper j ∨ (nativeGuard : ℤ) ≤ B.upper j - (box q).upper j) := by
    rcases q with q | (q | q)
    · exact activeGeom.nativeWalls q (Finset.inl_mem_disjSum.mp hq) j
    · obtain ⟨hLo, hHi⟩ := activeGeom.heldWalls q
        (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq)) j
      have hl : (box (.inr (.inl q))).lower j = (arrayFootprint movie (held.atom q) scale).lower j := rfl
      have hu : (box (.inr (.inl q))).upper j = (arrayFootprint movie (held.atom q) scale).upper j := rfl
      rw [hl, hu]
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · exact (Finset.notMem_empty q (Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hq))).elim
  have hRead : active.biUnion (fun q => (box q).finsetCells) = physical ∪ held.footprintSupport :=
    OrdinaryRecodingRegistry.active_read nativeKeys native held clip
  have hDis : Disjoint physical held.footprintSupport := by
    apply Finset.disjoint_left.mpr
    intro u hu hh
    obtain ⟨q, hq, hqu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨p, hp, hpu⟩ := Finset.mem_biUnion.mp hh
    exact Finset.disjoint_left.mp ((activeGeom.cross q hq p hp).disjoint_finsetCells
      (Int.natCast_nonneg nativeGuard)) hqu hpu
  exact fill R.parking R.chronology R.count R.steps residue active physical held fixed clip
    (fun p => .inr (.inr p)) hMargin hGap hCount' hActiveCount
    (OrdinaryRecodingRegistry.active_subset nativeKeys held fixed)
    (fun p _ => hRod p) (fun p _ => hContact p) (fun p _ => hWidth p)
    (fun p _ q _ hn => hSourcePair hn) (fun p _ => hSource p)
    hFixedRod hFixedContact (fun p hp => OrdinaryRecodingRegistry.fixed_registered nativeKeys native held fixed clip p hp)
    hFixedPair hFixedActive R.slot_width hHeight hHeldHeight hRoom hNest hSize hWall
    (OrdinaryRecodingRegistry.active_pairwise nativeKeys native held clip _ activeGeom.nativePair activeGeom.heldPair activeGeom.cross)
    hRead hDis hZero

end LiteralMoviePorts.OrientedUnaryParkingPlan
end ContinuousRectangleTilings.ProjectedArray
