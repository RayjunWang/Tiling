import Theorems.RectangleTilingsPreparedRightCapProgram
import Theorems.RectangleTilingsActualInwardOrdinaryCellShape

/-! Transport the canonical stationary-cap rows to the actual stable cap
world. Fresh event destinations clear all previously parked cap lanes. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

theorem InwardOrdinaryCellShape.with_actual_static
    {M : ℕ+} {movie : Fin 4} {lo hi : ℤ} {C : LiteralMovieChronology lo hi M} {k : Fin C.count}
    {base static native released : Finset (Site 3)} {birth park : EventInterval} {raw extra : Finset (Site 4)}
    (X : InwardOrdinaryCellShape (movie := movie) C k base birth park
      (raw ∪ extrudedRegion movie lo C.height static) native released)
    (hStatic : static ⊆ base)
    (hExtra : ∀ (start : ℤ) (height : ℕ), lo ≤ start → start + (height : ℤ) ≤ hi →
      maskedMovieSlice movie (start - 1) extra base = static ∧
      extra ∩ extrudedRegion movie start height base = extrudedRegion movie start height static) :
    InwardOrdinaryCellShape (movie := movie) C k base birth park (raw ∪ extra) native released ∧
    (raw ∪ extra) ∩ extrudedRegion movie birth.lower birth.width base =
      (raw ∩ extrudedRegion movie birth.lower birth.width base) ∪ extrudedRegion movie birth.lower birth.width static := by
  obtain ⟨hCovers, _, hPark⟩ := inward_event_stationary_extrusion C k birth park X.birth_start X.birth_end X.park_end
    (M.pos.trans_le X.birth_large) base static hStatic
  change maskedMovieSlice movie (park.lower - 1) (extrudedRegion movie lo C.height static) base = static at hCovers
  change extrudedRegion movie lo C.height static ∩ extrudedRegion movie park.lower park.width base =
    extrudedRegion movie park.lower park.width static at hPark
  have hCell := (C.cell_bounds k.isLt).1
  have hBefore := X.park_before_finish
  have hBirthWidth := birth.width_cast
  have hParkWidth := park.width_cast
  have hBirth := birth.ordered
  have hParkOrder := park.ordered
  have hStart := X.birth_start
  have hJoin := X.birth_end
  obtain ⟨hNewEdge, hNewPark⟩ := hExtra park.lower park.width (by omega) (by omega)
  obtain ⟨_, hNewBirth⟩ := hExtra birth.lower birth.width (by omega) (by omega)
  refine ⟨{ X with emission := ?_, stationary := ?_ }, ?_⟩
  · rw [maskedMovieSlice_union, hNewEdge]
    simpa only [maskedMovieSlice_union, hCovers] using X.emission
  · rw [Finset.union_inter_distrib_right, hNewPark]
    simpa only [Finset.union_inter_distrib_right, hPark] using X.stationary
  · exact (Finset.union_inter_distrib_right _ _ _).trans (congrArg _ hNewBirth)

end ContinuousRectangleTilings.ProjectedArray

namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray OutsideCellBatch
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests} {K B0 : ℕ}
  {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  {V : L.Prepared W phase clearance size} {pack : InwardRunPackets (W := W) (L := L)}
  {F : S.BackwardEventChronology} {n : ℕ} {hn : n ≤ F.timeline.count} {α : Type} [Fintype α]
  (Z : V.RightCapProgram pack F n hn α)

theorem RightCapProgram.freshBank_avoids_physical
    (q : Fin (F.timeline.drop n hn).count × Fin (backwardPorts (L := L))) (j : Fin 3)
    (X : StraightMovieBridge M movie)
    (hX : X.outgoing.footprint.IsNestedIn (V.localBank.box (backwardTailAddress F n hn q, j))) :
    Disjoint X.cells (reflectRegion movie 0 W.wrappedPhysical ∪ Z.world) := by
  let key := backwardTailAddress F n hn q
  have hRaw := W.bankBridge_avoids_actualPhysical V.localBank (Finset.mem_univ key) X hX true
  refine Finset.disjoint_union_right.mpr ⟨hRaw, ?_⟩
  refine Finset.disjoint_left.mpr (fun u hu hWorld => ?_)
  obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hWorld
  rcases Finset.mem_union.mp hp with hx | hy
  · exact Finset.disjoint_left.mp (X.disjoint_of_lane_disjoint (Z.ledger.original p)
      ((Z.ledger.away p key (Finset.mem_univ key) j).mono_left hX.finsetCells_subset)) hu hx
  · have hApart := V.bank.source_boxes_separated (Finset.mem_univ key) (Z.ledger.key_mem p)
      (fun he => Z.keys_apart p q (congrArg Prod.fst he).symm) hX (Z.ledger.nest p)
    exact Finset.disjoint_left.mp (X.disjoint_of_lane_disjoint (Z.ledger.parked p)
      (hApart.disjoint_finsetCells (Int.natCast_nonneg _))) hu hy

end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
