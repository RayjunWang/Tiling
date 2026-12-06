import Theorems.RectangleTilingsBackwardUnaryParkingCharge
import Theorems.RectangleTilingsUnaryParkingCollectorMasks

/-! The actual cap batch and its retimed parked clips retain their
original charge and their collector-facing time bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000

namespace ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors

open ProjectedArray
open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {base : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {F : FixedRunParking M movie base I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) F C hCount finish minWidth)

theorem timedCapCollector_readback
    (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing)
    (hWidth : ∀ p, (Y p).arrivalWidth = D.finalWidth p)
    (lo hi : ℤ) (hStart : lo ≤ start) (hFinish : finish ≤ hi)
    (hArrive : ∀ p, hi ≤ (Y p).arrival)
    (hPhase : start ≡ hi [ZMOD (M : ℤ)])
    (hSourceTime : ∀ p ∈ I, lo ≤ (source p).start)
    (hSourceBase : ∀ p ∈ I, (source p).footprint.IsNestedIn base)
    (hP : TwoAxisCondition P) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (p : ↥I) :
    let XR := (D.X p).reflect 0
    let YR := (Y p).reflect 0
    (lo ≤ (D.X p).outgoing.start ∧ (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ hi) ∧
    (lo ≤ (Y p).outgoing.start ∧ (Y p).cut ≤ hi ∧ hi ≤ (Y p).arrival ∧ (Y p).cut ≡ hi [ZMOD (M : ℤ)]) ∧
    ((D.X p).outgoing.footprint.finsetCells ⊆ base.finsetCells ∧
      (Y p).outgoing.footprint.finsetCells ⊆ base.finsetCells) ∧
    finiteRegionCharge P (Y p).outgoing.movieCells = finiteRegionCharge P (source p.val).movieCells ∧
    (-hi ≤ XR.outgoing.start ∧ -hi ≤ YR.arrival ∧ minWidth ≤ YR.outgoing.width ∧
      YR.outgoing.width < minWidth + (M : ℕ) ∧ YR.outgoing.footprint = (F.parked p.val).footprint) ∧
    finiteRegionCharge P (reflectRegion movie 0 (source p.val).movieCells) +
      finiteRegionCharge P YR.outgoing.movieCells = 0 := by
  intro XR YR
  let k := unaryOrder I p.val
  have hk : k < C.count := hCount.symm ▸ unaryOrder_lt p.property
  have hW := (C.cell k).width_cast
  have hBounds := C.cell_bounds hk
  have hxStart : lo ≤ (D.X p).outgoing.start := by
    rw [D.sourceExact]
    exact hSourceTime p.val p.property
  have hxEnd : (D.X p).arrival + ((D.X p).arrivalWidth : ℤ) ≤ finish := by
    have h0 := congrArg PeriodicMovieClip.start (D.arrivalExact p)
    have hw := congrArg PeriodicMovieClip.width (D.arrivalExact p)
    change (D.X p).arrival = (C.cell k).lower at h0
    change (D.X p).arrivalWidth = D.before p at hw
    rw [h0, hw]
    have hBefore : (D.before p : ℤ) ≤ (C.cell k).width :=
      Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (D.slotWidth p))
    omega
  have hyStart : lo ≤ (Y p).outgoing.start := by
    rw [hOut p, D.departingExact p]
    change lo ≤ (C.cell k).lower + ((C.cell k).width : ℤ) - (D.after p : ℤ)
    have hAfter : (D.after p : ℤ) ≤ (C.cell k).width :=
      Int.ofNat_le.mpr ((Nat.le_add_left _ _).trans (D.slotWidth p))
    omega
  have hCut : (Y p).cut = (C.cell k).upper := by
    rw [show (Y p).cut = (D.Y p).cut by simp only [StraightMovieBridge.cut, hOut p]]
    exact D.afterCut p
  have hyEnd : (Y p).cut ≤ hi := hCut.trans_le (hBounds.2.trans hFinish)
  have hyPhase : (Y p).cut ≡ hi [ZMOD (M : ℤ)] := by
    rw [hCut, C.cell_upper hk]
    exact (C.phase _ (Nat.succ_le_of_lt hk)).trans hPhase
  have hYFoot : (Y p).outgoing.footprint = (F.parked p.val).footprint := by rw [hOut p, D.Yfoot p]
  have hOriginal : finiteRegionCharge P (Y p).outgoing.movieCells = finiteRegionCharge P (source p.val).movieCells := by
    rw [hOut p]
    exact (D.exact_parked_charges hP hM p).1
  refine ⟨⟨hxStart, hxEnd.trans hFinish⟩, ⟨hyStart, hyEnd, hArrive p, hyPhase⟩, ?_, hOriginal, ?_, ?_⟩
  · rw [D.Xfoot p, hYFoot]
    exact ⟨(hSourceBase p.val p.property).finsetCells_subset, (F.nested p.val p.property).finsetCells_subset⟩
  · change -hi ≤ 0 - ((D.X p).arrival + ((D.X p).arrivalWidth : ℤ)) ∧
      -hi ≤ 0 - (Y p).cut ∧ minWidth ≤ (Y p).arrivalWidth ∧
      (Y p).arrivalWidth < minWidth + (M : ℕ) ∧
      (Y p).outgoing.footprint = (F.parked p.val).footprint
    exact ⟨by omega, by omega, hWidth p ▸ (D.widths p).2.2.2.2.1,
      hWidth p ▸ (D.widths p).2.2.2.2.2, hYFoot⟩
  · have h := (Y p).endpoint_charges_zero hP hM
    rw [hOriginal] at h
    rw [show YR.outgoing.movieCells = reflectRegion movie 0 (Y p).incoming.movieCells
      from (Y p).reflect_outgoing_movieCells 0]
    exact finiteRegionCharge_reflect_sum_zero P movie 0 _ _ h

theorem timedCapCollector_reflectedRows
    (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing)
    (hOld : ((Finset.univ.biUnion fun p => (Y p).cells).filter fun u => u movie < finish) =
      ((Finset.univ.biUnion fun p => (D.Y p).cells).filter fun u => u movie < finish)) :
    let Q (p : ↥I) := (Y p).reflect 0
    let world := Finset.univ.biUnion fun p => (D.X p).cells ∪ (Y p).cells
    (∀ p, -finish ≤ (Q p).arrival ∧ (Q p).outgoing.footprint = (F.parked p.val).footprint) ∧
    ((Finset.univ.biUnion fun p => (Q p).cells).filter fun u => -finish ≤ u movie) =
      (reflectRegion movie 0 (Finset.univ.biUnion fun p => (D.Y p).cells)).filter
        (fun u => -finish ≤ u movie) ∧
    reflectRegion movie 0 world =
      (Finset.univ.biUnion fun p => ((D.X p).reflect 0).cells) ∪
      (Finset.univ.biUnion fun p => (Q p).cells) := by
  intro Q world
  have hNew : (Finset.univ.biUnion fun p => (Q p).cells) =
      reflectRegion movie 0 (Finset.univ.biUnion fun p => (Y p).cells) := by
    rw [reflectRegion_biUnion]
    exact Finset.biUnion_congr rfl (fun p _ => (Y p).reflect_cells 0)
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hk : unaryOrder I p.val < C.count := hCount.symm ▸ unaryOrder_lt p.property
    have he : (Y p).cut = (D.Y p).cut := by simp only [StraightMovieBridge.cut, hOut p]
    have hCut : (Y p).cut ≤ finish := he.trans_le ((D.afterCut p).trans_le (C.cell_bounds hk).2)
    refine ⟨by change -finish ≤ 0 - (Y p).cut; omega, ?_⟩
    change (Y p).outgoing.footprint = _
    rw [hOut p, D.Yfoot p]
  · rw [hNew]
    simpa only [zero_sub, ← reflectRegion_filter_before] using congrArg (reflectRegion movie 0) hOld
  · rw [hNew, reflectRegion_biUnion, reflectRegion_biUnion]
    ext u
    simp only [world, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and, reflectRegion_union,
      StraightMovieBridge.reflect_cells]
    exact exists_or

end ContinuousRectangleTilings.FixedRunParking.UnaryParkingConnectors
