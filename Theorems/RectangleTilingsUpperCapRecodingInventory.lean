import Theorems.RectangleTilingsProtectedUpperCapHandoff
import Theorems.RectangleTilingsRecodingSourceClearance

/-! The actual upper-cap recoding window has a stationary raw inventory.
Each such owner is already active at the cap or is one of the protected
owners encountered by the literal crossing of the last event. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings.UpperCapRecodingWindow

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
    {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
    {kind : ι → DirectionalHoleKind movie}
    {bottom top length gap countBound maxWidth expansion a K : ℕ}
    {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}

theorem window_clear (R : UpperCapRecodingWindow S) :
    ∀ D ∈ S.clusters, (S.band D).upper ≤ R.window.lower ∨ R.window.upper ≤ (S.band D).lower := by
  rcases R.location with ⟨_, hClear⟩ | ⟨C, hC, _, _, hWindow, _⟩
  · exact fun D hD => Or.inl (hClear D hD)
  · rw [hWindow]
    exact S.recodingInterval_clear C hC

theorem exists_stationaryInventory (R : UpperCapRecodingWindow S) (hHeight : 0 < S.recodingHeight)
    (minimum bound clearance : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (clearance : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    Nonempty (ScheduledWaitingInventory P A I B movie minimum bound clearance kind
      R.window.lower S.recodingHeight) := by
  have hEnd : R.window.lower + (S.recodingHeight : ℤ) = R.window.upper := by
    have h := R.window.width_cast
    rw [R.width] at h
    omega
  refine S.stationaryInventory_of_clearInterval R.window.lower S.recodingHeight hHeight
    ⟨R.inside.1, hEnd ▸ R.inside.2⟩ ?_ minimum bound clearance hGeom hSep hZero
  intro D hD
  simpa only [hEnd] using R.window_clear D hD

theorem stationary_owner_cap_or_crossing (R : UpperCapRecodingWindow S)
    (hHeight : 0 < S.recodingHeight) {minimum bound clearance : ℕ}
    (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind R.window.lower S.recodingHeight)
    (q : ι) (hq : q ∈ V.active) :
    q ∈ physicalCapInventory I A B movie true ∨ q ∈ physicalMovieBandInventory I B movie R.crossing := by
  have hqI := V.subset hq
  have hW := R.window.width_cast
  rw [R.width] at hW
  have hH : (0 : ℤ) < S.recodingHeight := Int.natCast_pos.mpr hHeight
  have hAt := (V.active_iff q hqI (R.window.upper - 1) (by omega) (by omega)).mpr hq
  rcases R.location with ⟨hFinish, _⟩ | ⟨C, hC, _, hDir, hWindow, _⟩
  · have hCapTime : A.upper movie - ((top + 1 : ℕ) : ℤ) ≤ R.window.upper - 1 ∧
        R.window.upper - 1 < A.upper movie := by rw [hFinish]; push_cast; omega
    have hTouch := ((hGeom q hqI).cap_active_iff true (top + 1) hCap (R.window.upper - 1) hCapTime).mp hAt
    exact Or.inl ((mem_physicalCapInventory I A B movie true q).mpr ⟨hqI, hTouch⟩)
  · have hUpper : R.window.upper = (S.band C).lower := by
      rw [hWindow]
      simp only [ScheduledDirectionalMovie.recodingInterval, hDir, EventInterval.recodingWindow,
        Bool.false_eq_true, if_false]
    have hFace : S.recodingEmitFace C = R.window.upper := by
      rw [hUpper]
      simp only [ScheduledDirectionalMovie.recodingEmitFace, hDir, Bool.false_eq_true, if_false]
    have hNe := S.regular_endpoint_ne_recodingEmitFace C hC hHeight q hqI (V.nonrun q hq) true
    change (B q).upper movie ≠ S.recodingEmitFace C at hNe
    rw [hFace] at hNe
    have hPhysical : (B q).lower movie ≤ R.window.upper ∧ R.window.upper < (B q).upper movie := by omega
    have hBand := S.band_bounds C hC
    refine Or.inr ((mem_physicalMovieBandInventory I B movie R.crossing q).mpr
      ⟨hqI, R.window.upper, ?_, hPhysical⟩)
    change R.window.upper ≤ R.window.upper ∧ R.window.upper < A.upper movie - (top : ℤ)
    rw [hUpper]
    exact ⟨le_rfl, hBand.2.1.trans_le hBand.2.2.1⟩

theorem cap_inputRegion_disjoint_stationary (R : UpperCapRecodingWindow S)
    (hHeight : 0 < S.recodingHeight) {minimum bound clearance : ℕ}
    (hCap : top + 1 < minimum)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (V : ScheduledWaitingInventory P A I B movie minimum bound clearance kind R.window.lower S.recodingHeight)
    {upper portBound localMinimum central laneGap margin : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper portBound false U)
    {base : HalfOpenLatticeBox 3} {κ : Type} {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3}
    (L : T.RecodingLayout R.window base J obstacle localMinimum central laneGap margin)
    (guard : ι → HalfOpenLatticeBox 3) (portClearance : ℕ)
    (hContains : ∀ q ∈ V.active, (projectedLatticeBox (B q) movie).IsNestedIn (guard q))
    (hActive : ∀ q ∈ physicalCapInventory I A B movie true, ∀ p,
      (T.footprint p).SeparatedBy (guard q) (portClearance : ℤ))
    (hCrossing : ∀ q ∈ physicalMovieBandInventory I B movie R.crossing, ∀ p,
      (T.footprint p).SeparatedBy (guard q) (portClearance : ℤ)) :
    Disjoint L.inputRegion
      (extrudedRegion movie R.window.lower S.recodingHeight
        (V.active.biUnion fun q => (projectedLatticeBox (B q) movie).finsetCells)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hp : movie.removeNth x ∈ (T.footprint p).finsetCells := ((mem_extrudedRegion _ _ _ _ _).mp hx).2.2
  obtain ⟨q, hq, hRaw⟩ := Finset.mem_biUnion.mp ((mem_extrudedRegion _ _ _ _ _).mp hy).2.2
  have hGuard := (hContains q hq).finsetCells_subset hRaw
  have hClear : (T.footprint p).SeparatedBy (guard q) (portClearance : ℤ) := by
    rcases R.stationary_owner_cap_or_crossing hHeight hCap hGeom V q hq with h | h
    · exact hActive q h p
    · exact hCrossing q h p
  exact Finset.disjoint_left.mp (hClear.disjoint_finsetCells (Int.natCast_nonneg portClearance)) hp hGuard

end ContinuousRectangleTilings.UpperCapRecodingWindow
