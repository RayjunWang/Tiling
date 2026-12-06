import Theorems.RectangleTilingsRealizedBottomCap
import Theorems.RectangleTilingsMixedCapActualMachine

/-! The cap chart uses the original scheduled run wrappers. Its native
inventory reads back exactly to the actual clipped physical reserve. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)}
  {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
  {movie : Fin 4} {M : ℕ+} {kind : ι → DirectionalHoleKind movie}
  {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  (W : ScheduledMovieRealization S)

theorem actualCap_reserve_readback (g0 B0 G : ℕ)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (upper : Bool) (height : ℕ) (hHeight : height < g0)
    (hHeightBound : if upper then height ≤ top else height ≤ bottom) :
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let base := projectedLatticeBox A movie
    W.wrappedPhysical ∩ extrudedRegion movie start height base.finsetCells =
      extrudedRegion movie start height (J.biUnion fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
  intro start J base
  have hBands (p : PhysicalRunIndex I kind) :
      A.lower movie + (bottom : ℤ) ≤ (S.band (S.assign p)).lower ∧
        (S.band (S.assign p)).upper ≤ A.upper movie - (top : ℤ) := by
    have hp : S.assign p ∈ S.clusters := by
      rw [← S.order_cover, List.mem_toFinset]
      exact S.assigned p
    have h := S.band_bounds (S.assign p) hp
    exact ⟨h.1, h.2.2.1⟩
  rw [W.wrappedPhysical_eq_footprintBox]
  have hRead := scheduledMovieFootprintBox_cap_readback I A B movie kind S.assign S.band M g0 B0 G bottom top W.expansion
    W.runFootprint hGeom hBands upper height hHeight hHeightBound
  have hProj : (J.biUnion fun p => (projectedLatticeBox (scheduledMovieFootprintBox W.runFootprint p) movie).finsetCells) =
      J.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
    apply Finset.biUnion_congr rfl
    intro p _
    have hBox : scheduledMovieFootprintBox W.runFootprint p = W.physicalBox p := by
      unfold scheduledMovieFootprintBox ScheduledMovieRealization.physicalBox
      split_ifs <;> rfl
    exact congrArg (fun H => (projectedLatticeBox H movie).finsetCells) hBox
  change _ = extrudedRegion movie start height
    (J.biUnion fun p => (projectedLatticeBox (scheduledMovieFootprintBox W.runFootprint p) movie).finsetCells) at hRead
  exact hRead.trans (congrArg (extrudedRegion movie start height) hProj)

end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedMixedUpperCapCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι} {B : ι → HalfOpenLatticeBox 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) (g0 B0 G width coarse : ℕ) (space : ℤ),
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ W.rawPhysical) = 0 →
    minimum ≤ top → top < g0 → (top : ℤ) ≤ A.upper movie - A.lower movie →
    max minimum (max pad coarse) ≤ width → (M : ℕ) ∣ width → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (width : ℤ) →
    (6 * coarse + 1) + 2 * (width + 4 * coarse) + 2 * W.expansion ≤ G →
    width + 4 * coarse + W.expansion ≤ G → width + max (4 * coarse) pad ≤ G →
    (∀ j ≠ movie, ((max B0 W.expansion + 2 * (width + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
    let start := A.upper movie - (top : ℤ)
    let base := projectedLatticeBox A movie
    let J := physicalCapInventory I A B movie true
    let regular := J.filter (fun p => (kind p).isBaseRun = false)
    let runs := J.filter (fun p => (kind p).isBaseRun = true)
    let owners := regular.disjSum runs
    ∃ Q : ι → HalfOpenLatticeBox 3,
      let masks := (owners.biUnion fun p => ((Sum.elim Q Q) p).finsetCells)
      owners.card ≤ I.card ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (base.finsetCells \ masks) = 0 ∧
      extrudedRegion movie start top masks = (W.wrappedPhysical ∩ extrudedRegion movie start top base.finsetCells) ∧
      (∀ p ∈ owners, (Sum.elim Q Q) p = projectedLatticeBox (W.physicalBox ((Sum.elim id id) p)) movie) ∧
      ∃ X : MixedCapCollars P M movie base owners (Sum.elim Q Q) start top pad coarse radius space,
        (∀ p ∈ owners, ∀ j,
          (projectedLatticeBox (B ((Sum.elim id id) p)) movie).lower j - (X.outer p).lower j ≤
            ((width + 4 * coarse + W.expansion : ℕ) : ℤ) ∧
          (X.outer p).upper j - (projectedLatticeBox (B ((Sum.elim id id) p)) movie).upper j ≤
            ((width + 4 * coarse + W.expansion : ℕ) : ℤ)) ∧
        ∀ p (hp : p ∈ runs), (X.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by
  obtain ⟨minimum, hMin, build⟩ := hP.exists_mixedCapCollars_of_footprints_four M hM movie radius hRadius pad
  refine ⟨minimum, hMin, ?_⟩
  intro ι inst A I B kind bottom top length gap countBound maxWidth expansion a K S W g0 B0 G width coarse space
    hGeom hSep hZero hTop hUpper hWithin hW hPeriod hSpace hWide hSepG hShortG hBoundG hRoom start base J regular runs owners
  have hTopPos := Int.natCast_pos.mpr (hMin.trans_le hTop)
  have hz : A.lower movie ≤ A.upper movie - 1 ∧ A.upper movie - 1 < A.upper movie := by omega
  have hzCap : A.upper movie - (top : ℤ) ≤ A.upper movie - 1 ∧ A.upper movie - 1 < A.upper movie := by omega
  obtain ⟨Q, hRegular, hRun, hCard, hCharge, X, hGrow, hBlank⟩ :=
    build I A B kind S.assign S.band g0 B0 G bottom top W.expansion W.runFootprint (hTop.trans hUpper.le)
      hGeom hSep hZero true top width coarse space (A.upper movie - 1) hTop hUpper hW hPeriod hSpace hWide
      hz hzCap hSepG hShortG hBoundG hRoom
  have same (p : ι ⊕ ι) (hp : p ∈ owners) :
      (Sum.elim Q Q) p = projectedLatticeBox (W.physicalBox ((Sum.elim id id) p)) movie := by
    cases p with
    | inl p =>
      change Q p = projectedLatticeBox (W.physicalBox p) movie
      have h := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)
      rw [show W.physicalBox p = B p by simp [ScheduledMovieRealization.physicalBox, h.2]]
      exact hRegular p (Finset.inl_mem_disjSum.mp hp)
    | inr p =>
      change Q p = projectedLatticeBox (W.physicalBox p) movie
      have h := Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)
      have hi := ((mem_physicalCapInventory I A B movie true p).mp h.1).1
      rw [show W.physicalBox p = (W.packet ⟨p, hi, h.2⟩).reserve from dif_pos ⟨hi, h.2⟩]
      exact hRun p (Finset.inr_mem_disjSum.mp hp)
  have hInventory : (owners.biUnion fun p => ((Sum.elim Q Q) p).finsetCells) =
      J.biUnion (fun p => (projectedLatticeBox (W.physicalBox p) movie).finsetCells) := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hx⟩
      rw [same p hp] at hx
      cases p with
      | inl p => exact ⟨p, (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hp)).1, hx⟩
      | inr p => exact ⟨p, (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hp)).1, hx⟩
    · rintro ⟨p, hp, hx⟩
      cases h : (kind p).isBaseRun
      · have hp' : Sum.inl p ∈ owners := Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact ⟨Sum.inl p, hp', (same _ hp').symm ▸ hx⟩
      · have hp' : Sum.inr p ∈ owners := Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨hp, h⟩)
        exact ⟨Sum.inr p, hp', (same _ hp').symm ▸ hx⟩
  refine ⟨Q, hCard, hCharge, ?_, same, X, hGrow, hBlank⟩
  rw [hInventory]
  exact (W.actualCap_reserve_readback g0 B0 G hGeom true top hUpper le_rfl).symm

end ContinuousRectangleTilings
