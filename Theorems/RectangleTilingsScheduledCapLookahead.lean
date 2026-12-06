import Theorems.RectangleTilingsCapLookaheadExtent
import Theorems.RectangleTilingsActualCapLookaheadGeometry
import Theorems.RectangleTilingsAppendCapLookahead
import Theorems.RectangleTilingsScheduledRunFootprint

/-! Appending native lookahead around every physical box absent in a
cap but present in the adjacent scheduled band. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000

noncomputable section

namespace ContinuousRectangleTilings

theorem exists_scheduled_capLookaheadExtents_of_footprints
    {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (eventBand : β → EventInterval) (band : EventInterval) (upper : Bool)
    (M : ℕ+) (g0 B0 G bottom top expansion width margin reach : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (eventBand (assign p)))
    (hAdmissible : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (regularGuard : ι → HalfOpenLatticeBox 3)
    (hRegular : ∀ p ∈ capLookaheadInventory I A B movie band upper, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
        ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (reach : ℤ) ∧
          (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (reach : ℤ))
    (hWidth : (M : ℕ) ∣ width)
    (hRegularG : reach + width + (M : ℕ) + margin ≤ G)
    (hRunG : width + margin + expansion ≤ G)
    (hRegularRoom : ∀ j ≠ movie, ((B0 + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) <
      A.upper j - A.lower j)
    (hRunRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    let J := capLookaheadInventory I A B movie band upper
    let size := max (B0 + 2 * (reach + width) + (M : ℕ)) (expansion + width + margin)
    ∃ (guard E : ι → HalfOpenLatticeBox 3),
      (∀ p ∈ J, (kind p).isBaseRun = false → guard p = regularGuard p) ∧
      (∀ p ∈ J, ∀ (hp : p ∈ I) (hr : (kind p).isBaseRun = true),
        guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie) ∧
      ∀ p ∈ J, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B p) movie)
        (guard p) (E p) width margin size := by
  classical
  intro J size
  let guard (p : ι) := if h : p ∈ I ∧ (kind p).isBaseRun = true then
    projectedLatticeBox (pack ⟨p, h⟩).reserve movie else regularGuard p
  have hRun (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) :
      guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie := dif_pos ⟨hp, hr⟩
  have hReg (p : ι) (h : (kind p).isBaseRun = false) : guard p = regularGuard p := by
    simp [guard, h]
  have each (p : ↥J) : ∃ E, CapLookaheadExtent M (projectedLatticeBox A movie)
      (projectedLatticeBox (B p.val) movie) (guard p.val) E width margin size := by
    obtain ⟨hp, _⟩ := Finset.mem_sdiff.mp p.property
    have hI := ((mem_physicalMovieBandInventory I B movie band p.val).mp hp).1
    have h := hAdmissible p.val hI
    cases hr : (kind p.val).isBaseRun
    · obtain ⟨hg, hGrow⟩ := hRegular p.val p.property hr
      have hWall (j : Fin 3) := h.boundary_gaps (movie.succAbove j)
      have hGap {j : Fin 3} := (kind p.val).base_gap_of_not_run hr g0 G j
      have hB (j : Fin 3) :
          ((projectedLatticeBox (B p.val) movie).lower j = (projectedLatticeBox A movie).lower j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox (B p.val) movie).lower j - (projectedLatticeBox A movie).lower j) ∧
            ((projectedLatticeBox (B p.val) movie).upper j = (projectedLatticeBox A movie).upper j ∨
              ((reach + width + (M : ℕ) + margin : ℕ) : ℤ) ≤
                (projectedLatticeBox A movie).upper j - (projectedLatticeBox (B p.val) movie).upper j) := by
        have hh := hWall j
        rw [hGap] at hh
        exact ⟨hh.1.imp_right ((Int.ofNat_le.mpr hRegularG).trans),
          hh.2.imp_right ((Int.ofNat_le.mpr hRegularG).trans)⟩
      obtain ⟨E, hE⟩ := exists_regular_capLookaheadExtent M (projectedLatticeBox A movie)
        (projectedLatticeBox (B p.val) movie) (regularGuard p.val) width margin reach B0
        (fun j => h.nested (movie.succAbove j)) hg hGrow (h.projected_width_bound hr)
        (fun j => hRegularRoom (movie.succAbove j) (Fin.succAbove_ne _ _)) hB
      rw [hReg p.val hr]
      exact ⟨E, hE.enlargeReach (le_max_left _ _)⟩
    · let run : PhysicalRunIndex I kind := ⟨p.val, hI, hr⟩
      have hk := physicalRunAxis_kind run
      change kind p.val = _ at hk
      rw [hk] at h
      obtain ⟨E, hE⟩ := exists_run_capLookaheadExtent (pack run).geometry
        (physicalRunAxis run).property M width margin g0 B0 G hWidth (pack run).periodic_base h hRunG hRunRoom
      rw [hRun p.val hI hr]
      exact ⟨E, hE.enlargeReach (le_max_right _ _)⟩
  choose room data using each
  let E (p : ι) := if hp : p ∈ J then room ⟨p, hp⟩ else guard p
  refine ⟨guard, E, fun p _ => hReg p, fun p _ => hRun p, ?_⟩
  intro p hp
  rw [show E p = room ⟨p, hp⟩ from dif_pos hp]
  exact data ⟨p, hp⟩

theorem exists_scheduled_capLookaheadExtents
    {P : Finset (Box 4)} {ι β : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (eventBand : β → EventInterval) (band : EventInterval) (upper : Bool)
    (M : ℕ+) (g0 B0 G bottom top expansion a K width margin reach : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (eventBand (assign p)))
    (hAdmissible : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (regularGuard : ι → HalfOpenLatticeBox 3)
    (hRegular : ∀ p ∈ capLookaheadInventory I A B movie band upper, (kind p).isBaseRun = false →
      (regularGuard p).IsNestedIn (projectedLatticeBox A movie) ∧
        ∀ j, (projectedLatticeBox (B p) movie).lower j - (regularGuard p).lower j ≤ (reach : ℤ) ∧
          (regularGuard p).upper j - (projectedLatticeBox (B p) movie).upper j ≤ (reach : ℤ))
    (hWidth : (M : ℕ) ∣ width)
    (hRegularG : reach + width + (M : ℕ) + margin ≤ G)
    (hRunG : width + margin + expansion ≤ G)
    (hRegularRoom : ∀ j ≠ movie, ((B0 + 2 * (reach + width) + (M : ℕ) : ℕ) : ℤ) <
      A.upper j - A.lower j)
    (hRunRoom : ∀ j ≠ movie, ((expansion + 2 * (width + margin) : ℕ) : ℤ) < A.upper j - A.lower j) :
    let J := capLookaheadInventory I A B movie band upper
    let size := max (B0 + 2 * (reach + width) + (M : ℕ)) (expansion + width + margin)
    ∃ (guard E : ι → HalfOpenLatticeBox 3),
      (∀ p ∈ J, (kind p).isBaseRun = false → guard p = regularGuard p) ∧
      (∀ p ∈ J, ∀ (hp : p ∈ I) (hr : (kind p).isBaseRun = true),
        guard p = projectedLatticeBox (pack ⟨p, hp, hr⟩).reserve movie) ∧
      ∀ p ∈ J, CapLookaheadExtent M (projectedLatticeBox A movie) (projectedLatticeBox (B p) movie)
        (guard p) (E p) width margin size := by
  exact exists_scheduled_capLookaheadExtents_of_footprints I A B movie kind assign eventBand band upper M
    g0 B0 G bottom top expansion width margin reach (fun p => (pack p).toRunFootprint)
    hAdmissible regularGuard hRegular hWidth hRegularG hRunG hRegularRoom hRunRoom

/-- Add the actual temporary enclosures without modifying the original
projected physical omission. Every appended collar has zero outlets. -/
theorem TwoAxisCondition.exists_appendScheduledCapLookahead_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ {ι κ : Type}
    (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (bottom top : ℕ) (band : EventInterval) (upper : Bool)
    (hBottom : 0 < bottom) (hTop : 0 < top)
    (hAt : if upper then band.upper = A.upper movie - (top : ℤ)
      else band.lower = A.lower movie + (bottom : ℤ))
    (hPos : ∀ p ∈ I, (B p).lower movie < (B p).upper movie)
    (start : ℤ) (height pad coarse width reach : ℕ) (radius space : ℤ)
    (G activeReach : ℤ)
    (hHeight : cutoff ≤ height) (hSpace : 0 ≤ space)
    (hWidth : max cutoff (max pad coarse) ≤ width) (hSpaceWidth : 2 * space ≤ (width : ℤ))
    (hBand : ((band.width + bottom + top : ℕ) : ℤ) ≤ G)
    (hGap : (6 * (coarse : ℤ) + 1) + (max activeReach (reach : ℤ)) + (reach : ℤ) ≤ G)
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) G)
    (K : Finset κ) (owner : κ → ι) (F : κ → HalfOpenLatticeBox 3)
    (X : MixedCapCollars P M movie (projectedLatticeBox A movie) K F start height pad coarse radius space)
    (hActive : ∀ p ∈ K, owner p ∈ physicalCapInventory I A B movie upper)
    (hX : ∀ p ∈ K, ∀ j,
      (projectedLatticeBox (B (owner p)) movie).lower j - (X.outer p).lower j ≤ activeReach ∧
      (X.outer p).upper j - (projectedLatticeBox (B (owner p)) movie).upper j ≤ activeReach)
    (guard E : ι → HalfOpenLatticeBox 3),
    let J := capLookaheadInventory I A B movie band upper
    let base := projectedLatticeBox A movie
    (∀ p ∈ J, CapLookaheadExtent M base (projectedLatticeBox (B p) movie)
      (guard p) (E p) width (4 * coarse) reach) →
    ∃ F₀ : ι → HalfOpenLatticeBox 3,
    ∃ Y : MixedCapCollars P M movie base (K.disjSum J) (Sum.elim F F₀) start height pad coarse radius space,
      (K.disjSum J).biUnion (fun p => ((Sum.elim F F₀) p).finsetCells) = K.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, Y.outer (.inl p) = X.outer p) ∧
      (∀ p, Y.outer (.inr p) = E p) ∧
      (∀ p (hp : p ∈ J), (Y.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0) ∧
      ∀ q : ↥K, (Y.collars ⟨.inl q.val, Finset.inl_mem_disjSum.mpr q.property⟩).count = (X.collars q).count := by
  obtain ⟨cutoff, build⟩ := hP.exists_appendCapLookahead_four M hM
  refine ⟨cutoff, ?_⟩
  intro ι κ I A B movie bottom top band upper hBottom hTop hAt hPos start height pad coarse width reach
    radius space G activeReach hHeight hSpace hWidth hSpaceWidth hBand hGap hSep K owner F X hActive hX
    guard E J base hExtent
  obtain ⟨hEsep, hXsep⟩ := physicalCapLookahead_separation I A B movie bottom top band upper hBottom hTop
    hAt hPos G activeReach reach (6 * (coarse : ℤ) + 1) hBand hGap hSep K owner X.outer E hActive hX
    (fun p hp => (hExtent p hp).growth)
  have hWidth' (p : ι) (hp : p ∈ J) (j : Fin 3) :
      (cutoff : ℤ) ≤ (E p).upper j - (E p).lower j ∧
        2 * space ≤ (E p).upper j - (E p).lower j ∧
        ((max pad coarse : ℕ) : ℤ) ≤ (E p).upper j - (E p).lower j :=
    ⟨(Int.ofNat_le.mpr ((le_max_left _ _).trans hWidth)).trans ((hExtent p hp).wide j),
      hSpaceWidth.trans ((hExtent p hp).wide j),
      (Int.ofNat_le.mpr ((le_max_right _ _).trans hWidth)).trans ((hExtent p hp).wide j)⟩
  have hWall (p : ι) (hp : p ∈ J) (j : Fin 3) :
      ((E p).lower j = base.lower j ∨ 4 * (coarse : ℤ) ≤ (E p).lower j - base.lower j) ∧
        ((E p).upper j = base.upper j ∨ 4 * (coarse : ℤ) ≤ base.upper j - (E p).upper j) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hExtent p hp).wall j
  obtain ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount, _⟩ := build X J E hHeight hSpace (fun p hp => (hExtent p hp).nested) hWidth'
    (fun p hp => (hExtent p hp).period) (fun p hp => (hExtent p hp).nonspanning)
    (fun p hp j => (hWall p hp j).1) (fun p hp j => (hWall p hp j).2) hEsep hXsep
  exact ⟨F₀, Y, hRead, hOld, hNew, hCount, hActiveCount⟩

end ContinuousRectangleTilings
