import Theorems.RectangleTilingsOutsideCellFromParkingPlan
import Theorems.RectangleTilingsCausalOutsideConstruction
import Theorems.RectangleTilingsOrdinaryEventParkingChronology

/-! The grouped collar fills the exact window of the causal batch.
The previous lanes are constant on that window and the moving lanes retain
their original clip and arrival data. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}

theorem cellWorld_subband_mask (physical : Finset (Site 4)) (prior : Finset (Site 3))
    {k : Fin C.count} (B : OutsideCellBatch C movie base k) (V : EventInterval)
    (hTime : (C.cell k.val).lower ≤ V.lower ∧ V.upper ≤ (C.cell k.val).upper)
    (hPrior : prior ⊆ base) :
    let slab := extrudedRegion movie V.lower V.width base
    cellWorld physical prior B ∩ slab =
      ((physical ∩ slab) ∪ extrudedRegion movie V.lower V.width prior) ∪
        (Finset.univ.biUnion (fun p => (B.original p).cells ∪ (B.parked p).cells)) ∩ slab := by
  intro slab
  have hOld : extrudedRegion movie (C.cell k.val).lower (C.cell k.val).width prior ∩ slab =
      extrudedRegion movie V.lower V.width prior := by
    have hC := (C.cell k.val).width_cast
    have hV := V.width_cast
    ext u
    simp only [slab, Finset.mem_inter, mem_extrudedRegion]
    constructor
    · rintro ⟨⟨_, _, hp⟩, hl, hh, _⟩
      exact ⟨hl, hh, hp⟩
    · rintro ⟨hl, hh, hp⟩
      have hcL := hTime.1
      have hcU := hTime.2
      exact ⟨⟨hcL.trans hl, by omega, hp⟩, hl, hh, hPrior hp⟩
  unfold cellWorld
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hOld, Finset.union_assoc]

end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan

open FixedRunParking OutsideCellBatch
open scoped Classical

variable {κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {face : ℤ} {upper countBound : ℕ} {forward : Bool} {U : Finset (Site 4)}
  {T : LiteralMoviePorts M movie face upper countBound forward U}
  {A : HalfOpenLatticeBox 3} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
  {W : EventInterval} {arrival : ℤ} {gap margin minWidth slotNeed : ℕ}
  (Q : OrientedUnaryParkingPlan (P := P) T A J obstacle W arrival gap margin minWidth slotNeed)
  {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} (k : Fin C.count)
  (hSource : ∀ p, (C.cell k.val).lower ≤ (T.orientedParkingClip p).start)
  (hStart : (C.cell k.val).lower ≤ W.lower) (hEnd : W.upper ≤ (C.cell k.val).upper)
  (hArrival : hi ≤ arrival)

theorem chronology_height_eq : Q.chronology.height = W.width := by
  apply Int.ofNat_inj.mp
  rw [Q.chronology.height_cast, W.width_cast]

def bridgeCells : Finset (Site 4) :=
  (Finset.univ.biUnion fun p : ↥(Finset.univ : Finset (Fin T.count)) => (Q.steps.X p).cells) ∪
    (Finset.univ.biUnion fun p : ↥(Finset.univ : Finset (Fin T.count)) => (Q.steps.Y p).cells)

theorem cellWorld_parkingMask (physical : Finset (Site 4)) (prior native : Finset (Site 3))
    (hPrior : prior ⊆ A.finsetCells)
    (hSourceInside : ∀ p, (T.orientedParkingClip p).footprint.finsetCells ⊆ A.finsetCells)
    (hPhysical : physical ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width native) :
    let batch := Q.toOutsideCellBatch k hSource hStart hEnd hArrival
    cellWorld physical prior batch ∩ extrudedRegion movie W.lower W.width A.finsetCells =
      extrudedRegion movie W.lower W.width (native ∪ prior) ∪
        Q.bridgeCells.filter (fun u => W.lower ≤ u movie ∧ u movie < W.upper) := by
  intro batch
  rw [cellWorld_subband_mask physical prior batch W ⟨hStart, hEnd⟩ hPrior, hPhysical]
  have hNative : extrudedRegion movie W.lower W.width native ∪ extrudedRegion movie W.lower W.width prior =
      extrudedRegion movie W.lower W.width (native ∪ prior) := by
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rw [hNative]
  have hBridge : Finset.univ.biUnion (fun p => (batch.original p).cells ∪ (batch.parked p).cells) =
      Q.bridgeCells := by
    ext u
    simp only [bridgeCells, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_union, batch, toOutsideCellBatch]
    exact ⟨fun ⟨p, hp⟩ => hp.elim (fun h => Or.inl ⟨⟨p, Finset.mem_univ _⟩, h⟩)
        (fun h => Or.inr ⟨⟨p, Finset.mem_univ _⟩, h⟩),
      fun h => h.elim (fun ⟨p, hp⟩ => ⟨p.val, Or.inl hp⟩) (fun ⟨p, hp⟩ => ⟨p.val, Or.inr hp⟩)⟩
  rw [hBridge]
  congr 1
  ext u
  have hW := W.width_cast
  simp only [Finset.mem_inter, Finset.mem_filter, mem_extrudedRegion]
  constructor
  · rintro ⟨hb, hl, hh, _⟩
    exact ⟨hb, hl, by omega⟩
  · rintro ⟨hb, hl, hh⟩
    refine ⟨hb, hl, by omega, ?_⟩
    simp only [bridgeCells, Finset.mem_union, Finset.mem_biUnion] at hb
    rcases hb with ⟨p, _, hx⟩ | ⟨p, _, hy⟩
    · rw [(Q.steps.X p).exactCells, Q.steps.Xfoot p] at hx
      exact hSourceInside p.val ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
    · rw [(Q.steps.Y p).exactCells, Q.steps.Yfoot p] at hy
      exact ((Q.parking.nested p.val p.property).finsetCells_subset)
        ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2

end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts.OrientedUnaryParkingPlan
