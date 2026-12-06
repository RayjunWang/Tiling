import Theorems.RectangleTilingsUniformRealizedUpperCap
import Theorems.RectangleTilingsUpperCapRecodingWindow
import Theorems.RectangleTilingsProtectedCapEventPorts

/-! Add literal periodic lookahead reserves to the actual upper cap.
The neighboring regular guard is kept complete, and a run uses its
actual orientation-independent reserve. The physical omitted set stays
exactly the realized cap omission; the added collars have zero ports.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}

structure UpperCapLookahead (X : UpperCapCollars W pad coarse capWidth radius space)
    (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3)
    (width reach : ℕ) where
  guard : ι → HalfOpenLatticeBox 3
  outer : ι → HalfOpenLatticeBox 3
  added : ι → HalfOpenLatticeBox 3
  regular_exact : ∀ p ∈ capLookaheadInventory I A B movie R.crossing true,
    (kind p).isBaseRun = false → guard p = regularGuard p
  run_exact : ∀ p ∈ capLookaheadInventory I A B movie R.crossing true,
    ∀ (hp : p ∈ I) (hr : (kind p).isBaseRun = true),
      guard p = projectedLatticeBox (W.runFootprint ⟨p, hp, hr⟩).reserve movie
  contains_physical : ∀ p ∈ capLookaheadInventory I A B movie R.crossing true,
    (projectedLatticeBox (W.physicalBox p) movie).IsNestedIn (guard p)
  extent : ∀ p ∈ capLookaheadInventory I A B movie R.crossing true,
    CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B p) movie)
      (guard p) (outer p) width (4 * coarse) reach
  chart : MixedCapCollars P M movie (projectedLatticeBox A movie)
    (W.upperCapOwners.disjSum (capLookaheadInventory I A B movie R.crossing true))
    (Sum.elim X.footprint added) (A.upper movie - (top : ℤ)) top pad coarse radius space
  physical_exact :
    ((W.upperCapOwners.disjSum (capLookaheadInventory I A B movie R.crossing true)).biUnion
      fun p => ((Sum.elim X.footprint added) p).finsetCells) =
    W.upperCapOwners.biUnion (fun p => (X.footprint p).finsetCells)
  active_outer : ∀ p, chart.outer (.inl p) = X.chart.outer p
  lookahead_outer : ∀ p, chart.outer (.inr p) = outer p
  no_outlets : ∀ p (hp : p ∈ capLookaheadInventory I A B movie R.crossing true),
    (chart.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0
  active_count : ∀ p : ↥W.upperCapOwners,
    (chart.collars ⟨.inl p.val, Finset.inl_mem_disjSum.mpr p.property⟩).count = (X.chart.collars p).count

namespace UpperCapLookahead

variable {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {width reach : ℕ}
  (Y : UpperCapLookahead X R regularGuard width reach)

def owners (_Y : UpperCapLookahead X R regularGuard width reach) :=
  W.upperCapOwners.disjSum (capLookaheadInventory I A B movie R.crossing true)

def footprint := Sum.elim X.footprint Y.added

theorem card_le : Y.owners.card ≤ 2 * I.card := by
  rw [owners, Finset.card_disjSum]
  have hc := X.card_le
  have hl := capLookaheadInventory_card_le I A B movie R.crossing true
  omega

theorem neutral : finiteRegionCharge (deleteAxisPalette P movie)
    ((projectedLatticeBox A movie).finsetCells \ Y.owners.biUnion (fun p => (Y.footprint p).finsetCells)) = 0 := by
  dsimp only [owners, footprint]
  rw [Y.physical_exact]
  exact X.neutral

theorem exact_clip :
    extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) =
    W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (projectedLatticeBox A movie).finsetCells := by
  rw [show (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) = _ from Y.physical_exact]
  exact X.exact_clip

theorem stage_readback {scale : ℕ} (input output : ArrayBoundary P movie scale)
    (ports : Finset (Site 4))
    (hStage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      (extrudedRegion movie (A.upper movie - (top : ℤ)) top
        (Y.owners.biUnion fun p => (Y.footprint p).finsetCells) ∪ ports)
      (A.upper movie - (top : ℤ)) top) :
    PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      ((W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
        (projectedLatticeBox A movie).finsetCells) ∪ ports) (A.upper movie - (top : ℤ)) top := by
  rw [Y.exact_clip] at hStage
  exact hStage

theorem ports_clear_guard {scale upper bound : ℕ} {U : Finset (Site 4)}
    (T : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) upper bound false U)
    {input output : ArrayBoundary P movie scale} {physical : Finset (Site 4)}
    (hStage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells input output
      (physical ∪ U) (A.upper movie - (top : ℤ)) top)
    (hAvoid : ∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
      (T.footprint p).SeparatedBy (Y.chart.outer q.val) 0) :
    ∀ p, ∀ q ∈ capLookaheadInventory I A B movie R.crossing true,
      (T.footprint p).SeparatedBy (Y.guard q) (width : ℤ) := by
  intro p q hq
  apply T.clear_capLookahead_of_stage hStage (Y.extent q hq)
  intro t
  have h := hAvoid t ⟨.inr q, Finset.inr_mem_disjSum.mpr hq⟩ (Y.no_outlets q hq)
  rw [Y.lookahead_outer q] at h
  exact h

end UpperCapLookahead
end ScheduledMovieRealization

theorem TwoAxisCondition.exists_realizedUpperCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4}
      {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4}
      {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S) {pad coarse capWidth : ℕ} {radius space : ℤ}
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (g0 B0 G width regularReach : ℕ)
      (regularGuard : ι → HalfOpenLatticeBox 3),
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → 0 ≤ space →
    (M : ℕ) ∣ width → max cutoff (max pad coarse) ≤ width → 2 * space ≤ (width : ℤ) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    regularReach + width + (M : ℕ) + 4 * coarse ≤ G → width + 4 * coarse + W.expansion ≤ G →
    (∀ j ≠ movie, ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j) →
    (∀ j ≠ movie, ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j) →
    maxWidth + S.recodingHeight + bottom + top ≤ G →
    let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse)
    (6 * (coarse : ℤ) + 1) + max (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) (reach : ℤ) + (reach : ℤ) ≤ (G : ℤ) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width reach) := by
  classical
  obtain ⟨cutoff, append⟩ := hP.exists_appendScheduledCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι inst A I B movie kind bottom top length gap countBound maxWidth expansion a K S W pad coarse capWidth radius space X R
    g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace hPeriod hWidth hSpaceWidth hGeom hSep hRegular
    hRegularG hRunG hRegularRoom hRunRoom hMovieG reach hGuardG
  classical
  letI : DecidableEq ι := inst
  obtain ⟨guard, E, hReg, hRun, hExtent⟩ := exists_scheduled_capLookaheadExtents_of_footprints I A B movie kind S.assign S.band
    R.crossing true M g0 B0 G bottom top W.expansion width (4 * coarse) regularReach W.runFootprint hGeom regularGuard
    (fun p hp hr => ⟨(hRegular p hp hr).1, (hRegular p hp hr).2.2⟩) hPeriod hRegularG hRunG hRegularRoom hRunRoom
  have hPositive (p : ι) (hp : p ∈ I) : (B p).lower movie < (B p).upper movie := by
    have h := (hGeom p hp).minimum_width movie
    have hg := Int.ofNat_lt.mpr hg0
    omega
  have hBand : ((R.crossing.width + bottom + top : ℕ) : ℤ) ≤ (G : ℤ) :=
    Int.ofNat_le.mpr ((Nat.add_le_add_right (Nat.add_le_add_right R.crossing_width_le bottom) top).trans hMovieG)
  obtain ⟨F₀, Y, hMask, hActive, hLook, hNone, hActiveCount⟩ := append I A B movie bottom top R.crossing true hBottom hTop rfl hPositive
    (A.upper movie - (top : ℤ)) top pad coarse width reach radius space (G : ℤ)
    (((capWidth + 4 * coarse + W.expansion : ℕ)) : ℤ) hHeight hSpace hWidth hSpaceWidth hBand hGuardG hSep
    W.upperCapOwners (Sum.elim id id) X.footprint X.chart (fun p hp => W.upperCapOwners_mem p hp) X.growth guard E hExtent
  refine ⟨⟨guard, E, F₀, hReg, hRun, ?_, hExtent, Y, hMask, hActive, hLook, hNone, hActiveCount⟩⟩
  intro p hp
  have hI : p ∈ I := by
    classical
    letI : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
    exact Finset.mem_of_mem_filter p (Finset.mem_sdiff.mp hp).1
  cases hr : (kind p).isBaseRun
  · rw [hReg p hp hr, show W.physicalBox p = B p by simp [ScheduledMovieRealization.physicalBox, hr]]
    exact (hRegular p hp hr).2.1
  · rw [hRun p hp hI hr]
    have hBox : W.physicalBox p = (W.runFootprint ⟨p, hI, hr⟩).reserve := dif_pos ⟨hI, hr⟩
    rw [hBox]
    exact fun j => ⟨le_rfl, ((W.runFootprint ⟨p, hI, hr⟩).geometry.projected_nested j).2.1, le_rfl⟩

theorem TwoAxisCondition.exists_uniformRealizedUpperCapLookahead_beforeTop_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ 2 * space ≤ (width : ℤ) ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {top length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top → top ≤ topBound →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse))) := by
  obtain ⟨cutoff, build⟩ := hP.exists_realizedUpperCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom topBound radius space hSpace
  let demand := max cutoff (max pad coarse) + (2 * space).toNat + 1
  let width := demand * (M : ℕ)
  let reach := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + width + 4 * coarse)
  let guardNeed := (6 * coarse + 1) + max (capWidth + 4 * coarse + reserveWidth) reach + reach
  let G := max g0 (max (regularReach + width + (M : ℕ) + 4 * coarse)
    (max (width + 4 * coarse + reserveWidth) (max (maxWidth + recodingHeight + bottom + topBound) guardNeed)))
  let L := max (B0 + 2 * (regularReach + width) + (M : ℕ)) (reserveWidth + 2 * (width + 4 * coarse)) + 1
  have hd : demand ≤ width := Nat.le_mul_of_pos_right _ M.pos
  have hWidth : max cutoff (max pad coarse) ≤ width := by dsimp only [demand] at hd; omega
  have hSpaceN : ((2 * space).toNat : ℤ) = 2 * space := Int.toNat_of_nonneg (by positivity)
  have hSpaceW : 2 * space ≤ (width : ℤ) := by
    have hn : (2 * space).toNat ≤ width := by dsimp only [demand] at hd; omega
    rw [← hSpaceN]
    exact Int.ofNat_le.mpr hn
  have hRegularG : regularReach + width + (M : ℕ) + 4 * coarse ≤ G :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hRunG : width + 4 * coarse + reserveWidth ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMovieG : maxWidth + recodingHeight + bottom + topBound ≤ G :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hGuardG : guardNeed ≤ G :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨width, G, L, dvd_mul_left _ _, hSpaceW, le_max_left _ _, by dsimp only [L]; omega, ?_⟩
  intro ι inst A I B movie kind top length gap countBound expansion a K S W X R regularGuard hExp hRecoding
    hBottom hTop hg0 hHeight hTopBound hLarge hGeom hSep hRegular
  have hRegularRoom (j : Fin 4) (_ : j ≠ movie) :
      ((B0 + 2 * (regularReach + width) + (M : ℕ) : ℕ) : ℤ) < A.upper j - A.lower j :=
    (Int.ofNat_lt.mpr ((le_max_left _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  have hRunRoom (j : Fin 4) (_ : j ≠ movie) :
      ((W.expansion + 2 * (width + 4 * coarse) : ℕ) : ℤ) < A.upper j - A.lower j := by
    rw [hExp]
    exact (Int.ofNat_lt.mpr ((le_max_right _ _).trans_lt (Nat.lt_succ_self _))).trans_le (hLarge j)
  apply build W X R g0 B0 G width regularReach regularGuard hBottom hTop hg0 hHeight hSpace
    (dvd_mul_left _ _) hWidth hSpaceW hGeom hSep hRegular hRegularG (by rw [hExp]; exact hRunG)
    hRegularRoom hRunRoom (by rw [hRecoding]; exact (Nat.add_le_add_left hTopBound _).trans hMovieG)
  rw [hExp]
  exact_mod_cast hGuardG

theorem TwoAxisCondition.exists_uniformRealizedUpperCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top : ℕ,
    ∀ radius space : ℤ, 0 ≤ space →
    ∃ width G L : ℕ, (M : ℕ) ∣ width ∧ g0 ≤ G ∧ 0 < L ∧
    ∀ {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
      {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {kind : ι → DirectionalHoleKind movie}
      {length gap countBound expansion a K : ℕ}
      {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
      (W : ScheduledMovieRealization S)
      (X : ScheduledMovieRealization.UpperCapCollars W pad coarse capWidth radius space)
      (R : UpperCapRecodingWindow S) (regularGuard : ι → HalfOpenLatticeBox 3),
    W.expansion = reserveWidth → S.recodingHeight = recodingHeight →
    0 < bottom → 0 < top → 0 < g0 → cutoff ≤ top →
    (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    (I : Set ι).Pairwise (fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    (∀ p ∈ capLookaheadInventory I A B movie R.crossing true, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
      (projectedLatticeBox (B p) movie).IsNestedIn (regularGuard p) ∧
      ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (regularReach : ℤ) ∧
        (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (regularReach : ℤ)) →
    Nonempty (ScheduledMovieRealization.UpperCapLookahead X R regularGuard width
      (max (B0 + 2 * (regularReach + width) + (M : ℕ)) (W.expansion + width + 4 * coarse))) := by
  obtain ⟨cutoff, select⟩ := hP.exists_uniformRealizedUpperCapLookahead_beforeTop_four M hM
  refine ⟨cutoff, ?_⟩
  intro g0 B0 pad coarse capWidth regularReach reserveWidth maxWidth recodingHeight bottom top radius space hSpace
  obtain ⟨width, G, L, hPeriod, _, hG, hL, select⟩ := select g0 B0 pad coarse capWidth regularReach reserveWidth
    maxWidth recodingHeight bottom top radius space hSpace
  refine ⟨width, G, L, hPeriod, hG, hL, ?_⟩
  intro ι inst A I B movie kind _ _ _ _ _ _ S W X R regularGuard hExp hRecoding hBottom hTop hg0 hHeight
    hLarge hGeom hSep hRegular
  exact select W X R regularGuard hExp hRecoding hBottom hTop hg0 hHeight le_rfl hLarge hGeom hSep hRegular

end ContinuousRectangleTilings
