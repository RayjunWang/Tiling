import Theorems.RectangleTilingsActualPriorOrdinaryAtlas

/-! One original stock certificate suffices for ordinary recoding, the
positive bank atlas, and the final machine collector. -/
set_option autoImplicit false
set_option maxHeartbeats 7400000
noncomputable section

namespace ContinuousRectangleTilings

theorem StationaryUnaryRod.weaken_thresholds
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {minimum rawBound clearance minimum' rawBound' clearance' : ℕ}
    (X : StationaryUnaryRod A clip minimum rawBound clearance)
    (hm : minimum' ≤ minimum) (hb : rawBound ≤ rawBound') (hc : clearance' ≤ clearance) :
    StationaryUnaryRod A clip minimum' rawBound' clearance' := by
  have hClear : (clearance' : ℤ) ≤ clearance := Int.ofNat_le.mpr hc
  refine ⟨X.nested, fun j => (Int.ofNat_le.mpr hm).trans (X.minWidth j),
    fun j hj => (X.maxWidth j hj).trans (Int.ofNat_le.mpr hb), ?_, ?_, X.nonspan⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := X.transverse j hj
    exact ⟨by omega, by omega⟩
  · exact ⟨X.normal.1.imp id hClear.trans, X.normal.2.imp id hClear.trans⟩

theorem OutsidePortGeometry.weaken_thresholds
    {M : ℕ+} {movie : Fin 4} {A : HalfOpenLatticeBox 3} {clip : PeriodicMovieClip M movie}
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum
      minimum' pad' rawBound' sourceGuard' rodMinimum' rodClearance' exteriorMinimum' : ℕ}
    (X : OutsidePortGeometry A clip cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hMin : minimum' ≤ minimum) (hPad : pad' ≤ pad) (hRaw : rawBound ≤ rawBound')
    (hGuard : sourceGuard' ≤ sourceGuard) (hRod : rodMinimum' ≤ rodMinimum)
    (hRodC : rodClearance' ≤ rodClearance) (hExterior : exteriorMinimum' ≤ exteriorMinimum) :
    OutsidePortGeometry A clip cutoff minimum' pad' rawBound' sourceGuard' rodMinimum' rodClearance' exteriorMinimum' := by
  have hWall : ((max cutoff (pad' + (M : ℕ)) : ℕ) : ℤ) ≤ ((max cutoff (pad + (M : ℕ)) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (max_le_max_left _ (Nat.add_le_add_right hPad _))
  refine ⟨⟨X.collector.normal_positive, ?_,
    ⟨X.collector.normal_walls.1.imp id hWall.trans, X.collector.normal_walls.2.imp id hWall.trans⟩,
    X.collector.far.imp ((Int.ofNat_le.mpr hGuard).trans) ((Int.ofNat_le.mpr hGuard).trans)⟩,
    X.rod.weaken_thresholds hRod hRaw hRodC, (Int.ofNat_le.mpr hExterior).trans X.normal_width, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := X.collector.short_widths j hj
    exact ⟨(Int.ofNat_le.mpr (max_le_max_left _ hMin)).trans hl,
      hu.trans (Int.ofNat_le.mpr (min_le_min hRaw hRaw))⟩
  · intro h
    exact (Int.ofNat_le.mpr (Nat.add_le_add_right hPad _)).trans (X.normal_contact h)

namespace ProjectedArray.PriorBankStock

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {τ κ : Type} {mesh : ℕ+}
  {phase : Site 3} {A : HalfOpenLatticeBox 3} {I : Finset τ} {J : Finset κ}
  {obs : κ → HalfOpenLatticeBox 3} {side gap margin : ℕ}
  {L : PreselectedTransverseLanes mesh phase A I J obs side gap margin}
  {slack cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
  {physical : Finset (Site 3)}
  (X : PriorBankStock L slack (fun (c : PeriodicMovieClip M movie) => OutsidePortGeometry A c cutoff minimum pad rawBound sourceGuard
    rodMinimum rodClearance exteriorMinimum) physical)

theorem parked_geometry (hMargin : rodClearance ≤ margin) (p : X.Key) :
    OutsidePortGeometry A (X.parked p) cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  obtain ⟨shift, hFixed, hNormal, hFoot⟩ := X.literalShape p
  have hSlot := L.nested (X.address p, (X.parked p).normal) (X.key_mem p)
  have hPS := X.nested p
  have hNest : (X.parked p).footprint.IsNestedIn A := fun j =>
    ⟨(hSlot j).1.trans (hPS j).1, (hPS j).2.1, (hPS j).2.2.trans (hSlot j).2.2⟩
  refine (X.source p).transport shift hFixed hNormal hFoot hNest ?_
  intro j hj
  have h := L.transverse_margin (X.address p, (X.parked p).normal) (X.key_mem p) j hj
  have hp := hPS j
  have hc := Int.ofNat_le.mpr hMargin
  exact ⟨by have h' := h.1; have hp' := hp.1; omega, by have h' := h.2; have hp' := hp.2.2; omega⟩

theorem parked_pairwise :
    Pairwise fun p q : X.Key => (X.parked p).footprint.SeparatedBy (X.parked q).footprint (gap : ℤ) := by
  intro p q hne
  exact L.source_boxes_separated (X.key_mem p) (X.key_mem q)
    (fun h => hne (X.address.injective (congrArg Prod.fst h))) (X.nested p) (X.nested q)

end ProjectedArray.PriorBankStock
end ContinuousRectangleTilings
