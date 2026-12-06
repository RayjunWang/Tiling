import Theorems.RectangleTilingsScheduledCapWrapReadback
import Theorems.RectangleTilingsPeriodicRawParkedWaitingStage

/-! Fill the fixed periodic bottom cap around the actual scheduled
reserves, including every base run reaching the outer face. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem TwoAxisCondition.exists_uniform_scheduledBottomCap_of_footprints_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 expansion : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
      (band : β → EventInterval) (top scale : ℕ)
      (pack : ∀ p : PhysicalRunIndex I kind,
        ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p))),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    (∀ p : PhysicalRunIndex I kind, A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
      (band (assign p)).upper ≤ A.upper movie - (top : ℤ)) →
    let base := projectedLatticeBox A movie
    PositiveArrayStage base.finsetCells (ArrayBoundary.empty P movie scale)
      (ArrayBoundary.empty P movie scale)
      ((I.biUnion fun p => (scheduledMovieFootprintBox pack p).finsetCells) ∩
        extrudedRegion movie (A.lower movie) bottom base.finsetCells)
      (A.lower movie) bottom := by
  classical
  obtain ⟨D, hD, waiting⟩ := exists_uniform_periodic_rawParkedWaiting_four hP movie
  refine ⟨D, hD, fun M hM hDM bottom hBottom hPeriod => ?_⟩
  obtain ⟨native, lane, hNative, _, build⟩ := waiting M hM hDM
  let g0 := max (bottom + 1) (max native lane)
  have hGt : bottom < g0 := (Nat.lt_succ_self bottom).trans_le (le_max_left _ _)
  have hNat : native ≤ g0 := (le_max_left _ _).trans (le_max_right _ _)
  have hLn : lane ≤ g0 := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨g0, (Nat.zero_le _).trans_lt hGt, hGt, ?_⟩
  intro countBound B0 expansion
  let laneBound := max 1 expansion
  have hLaneBound : 0 < laneBound := Nat.zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, fill⟩ := build countBound countBound B0 laneBound hLaneBound
  let pad := waitingLanePad M lane C
  let reach := waitingLaneReach M lane C laneBound
  let sep := 6 * C + 1 + 2 * reach
  let shortGap := lane + (M : ℕ) + pad + 4 * C
  let regularSize := B0 + 6 * C + 1
  let runSize := laneBound + 2 * lane + (M : ℕ) + 2 * (pad + 4 * C) + 1
  let G := max g0 (max (sep + 2 * expansion) (shortGap + expansion))
  let L := max bottom (max regularSize runSize)
  have hG : g0 ≤ G := le_max_left _ _
  have hSepG : sep + 2 * expansion ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hShortG : shortGap + expansion ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  have hCL : regularSize ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hRL : runSize ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hBL : bottom ≤ L := le_max_left _ _
  refine ⟨G, L, hG, hBottom.trans_le hBL, ?_⟩
  intro ι β I A B kind assign band top scale pack hCount hLarge hGeom hSep hZero hBands base
  have hSpan : A.lower movie + (bottom : ℤ) ≤ A.upper movie := by
    have hb : (bottom : ℤ) ≤ L := Int.ofNat_le.mpr hBL
    have h := hLarge movie
    omega
  have hBottom' : (0 : ℤ) < bottom := by exact_mod_cast hBottom
  let J := physicalCapInventory I A B movie false
  let regular := J.filter (fun p => (kind p).isBaseRun = false)
  let runs := J.filter (fun p => (kind p).isBaseRun = true)
  let empty := ArrayBoundary.empty P movie scale
  obtain ⟨Q, normal, hQ, hMin, hQSep, hQZero, hRegular, hRun⟩ := exists_scheduledCapInputFootprints_of_geometry_four
    hP M hM I A B movie kind assign band g0 B0 G bottom top expansion sep shortGap pack hGeom hSep
    hZero hSepG hShortG false bottom hGt (A.lower movie)
    ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
  have hJ : J ⊆ I := fun p hp => (mem_physicalCapInventory I A B movie false p).mp hp |>.1
  have hF (p : ι) (hp : p ∈ regular) := (Finset.mem_filter.mp hp : p ∈ J ∧ _)
  have hR (p : ι) (hp : p ∈ runs) := (Finset.mem_filter.mp hp : p ∈ J ∧ _)
  have rightPacket (p : ι) (hp : p ∈ runs) := hRun p (hR p hp).1 (hR p hp).2
  let clips (p : ι) : PeriodicMovieClip M movie := if hp : p ∈ runs then
    ⟨Q p, normal p, fun j => (hQ p (hR p hp).1 j).2.1, (rightPacket p hp).2.2.1 (normal p),
      A.lower movie, bottom⟩
    else ⟨⟨(Q p).lower, (Q p).lower⟩, normal p, fun _ => le_rfl,
      by simp, A.lower movie, bottom⟩
  have hClip (p : ι) (hp : p ∈ runs) :
      (clips p).footprint = Q p ∧ (clips p).normal = normal p := by simp [clips, hp]
  have hRegGeom (p : ι) (hp : p ∈ regular) : DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p) :=
    hGeom p (hJ (hF p hp).1)
  have hRegWall (p : ι) (hp : p ∈ regular) (j : Fin 3) :
      ((Q p).lower j = base.lower j ∨ (C : ℤ) ≤ (Q p).lower j - base.lower j) ∧
        ((Q p).upper j = base.upper j ∨ (C : ℤ) ≤ base.upper j - (Q p).upper j) := by
    have h := (hRegGeom p hp).boundary_gaps (movie.succAbove j)
    rw [(kind p).base_gap_of_not_run (hF p hp).2 g0 G j] at h
    rw [hRegular p (hF p hp).1 (hF p hp).2]
    have hCG : C ≤ G := by
      have h := hSepG
      dsimp [sep] at h
      omega
    exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hCG).trans), h.2.imp_right ((Int.ofNat_le.mpr hCG).trans)⟩
  have hUn : regular.biUnion (fun p => (Q p).finsetCells) ∪
      runs.biUnion (fun p => (clips p).footprint.finsetCells) = J.biUnion (fun p => (Q p).finsetCells) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (⟨p, hp, hu⟩ | ⟨p, hp, hu⟩)
      · exact ⟨p, (hF p hp).1, hu⟩
      · exact ⟨p, (hR p hp).1, (hClip p hp).1 ▸ hu⟩
    · rintro ⟨p, hp, hu⟩
      cases hr : (kind p).isBaseRun
      · exact Or.inl ⟨p, Finset.mem_filter.mpr ⟨hp, hr⟩, hu⟩
      · have h : p ∈ runs := Finset.mem_filter.mpr ⟨hp, hr⟩
        exact Or.inr ⟨p, h, (hClip p h).1.symm ▸ hu⟩
  have hQW (p : ι) (hp : p ∈ J) : Q p = projectedLatticeBox (scheduledMovieFootprintBox pack p) movie := by
    cases hr : (kind p).isBaseRun
    · rw [hRegular p hp hr]
      simp [scheduledMovieFootprintBox, hr]
    · have h := hRun p hp hr
      simpa only [scheduledMovieFootprintBox, dif_pos (And.intro (hJ hp) hr)] using h.1
  have hRead := scheduledMovieFootprintBox_cap_readback I A B movie kind assign band M g0 B0 G bottom top expansion
    pack hGeom hBands false bottom hGt (le_refl bottom)
  change (I.biUnion fun p => (scheduledMovieFootprintBox pack p).finsetCells) ∩
      extrudedRegion movie (A.lower movie) bottom base.finsetCells = _ at hRead
  rw [hRead, ← Finset.biUnion_congr rfl (fun p hp => congrArg HalfOpenLatticeBox.finsetCells (hQW p hp)), ← hUn]
  apply fill base regular Q runs clips scale empty
  · simpa [empty, ArrayBoundary.empty] using (Finset.card_le_card (fun p hp => hJ (hF p hp).1)).trans hCount
  · exact (Finset.card_le_card (fun p hp => hJ (hR p hp).1)).trans hCount
  · exact fun j => (Int.ofNat_le.mpr hCL).trans (hLarge (movie.succAbove j))
  · exact fun j => (Int.ofNat_le.mpr hRL).trans (hLarge (movie.succAbove j))
  · rintro (p | p) hp
    · exact hQ p (hF p (Finset.inl_mem_disjSum.mp hp)).1
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · have hp := Finset.inl_mem_disjSum.mp hp
      refine ⟨(Int.ofNat_le.mpr hNat).trans (hMin p (hF p hp).1 j), ?_⟩
      change (Q p).upper j - (Q p).lower j ≤ (B0 : ℤ)
      rw [hRegular p (hF p hp).1 (hF p hp).2]
      exact (hRegGeom p hp).projected_width_bound (hF p hp).2 j
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · exact (hRegWall p (Finset.inl_mem_disjSum.mp hp) j).1
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp j
    · exact (hRegWall p (Finset.inl_mem_disjSum.mp hp) j).2
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · rintro (p | p) hp (q | q) hq hn
    · exact (hQSep (hF p (Finset.inl_mem_disjSum.mp hp)).1 (hF q (Finset.inl_mem_disjSum.mp hq)).1
        (fun h => hn (congrArg Sum.inl h))).lower_gap (by dsimp [sep]; push_cast; omega)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hq)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hp)
  · intro p hp
    rw [(hClip p hp).1]
    exact hQ p (hR p hp).1
  · intro p hp j
    rw [(hClip p hp).1]
    exact (Int.ofNat_le.mpr hLn).trans (hMin p (hR p hp).1 j)
  · intro p hp j hn
    rw [(hClip p hp).1]
    exact ((rightPacket p hp).2.2.2.1 j (by simpa only [(hClip p hp).2] using hn)).trans
      (Int.ofNat_le.mpr (le_max_right _ _))
  · intro p hp j
    rw [(hClip p hp).1, (hClip p hp).2]
    have h := (rightPacket p hp).2.2.2.2 j
    by_cases he : j = normal p
    · simp only [he, if_true] at h ⊢
      exact ⟨h.1.imp_right ((Int.ofNat_le.mpr hLn).trans), h.2.imp_right ((Int.ofNat_le.mpr hLn).trans)⟩
    · simpa only [he, if_false] using h
  · intro p hp q hq hn
    rw [(hClip p hp).1, (hClip q hq).1]
    exact hQSep (hR p hp).1 (hR q hq).1 hn
  · rintro p hp (q | q) hq
    · rw [(hClip p hp).1]
      have hq := Finset.inl_mem_disjSum.mp hq
      have hn : p ≠ q := by
        rintro rfl
        have h := (hR p hp).2
        rw [(hF p hq).2] at h
        contradiction
      exact (hQSep (hR p hp).1 (hF q hq).1 hn).lower_gap (by dsimp [sep]; push_cast; omega)
    · exact False.elim (by simpa [empty, ArrayBoundary.empty] using Finset.inr_mem_disjSum.mp hq)
  · rw [hUn]
    exact hQZero
  · exact hPeriod
  · simp [empty, ArrayBoundary.empty]

theorem TwoAxisCondition.exists_uniform_scheduledBottomCap_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∀ bottom : ℕ, 0 < bottom → (M : ℕ) ∣ bottom →
    ∃ g0 : ℕ, 0 < g0 ∧ bottom < g0 ∧ ∀ countBound B0 expansion : ℕ,
    ∃ G L : ℕ, g0 ≤ G ∧ 0 < L ∧
    ∀ {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
      (band : β → EventInterval) (top a K scale : ℕ)
      (pack : ∀ p : PhysicalRunIndex I kind,
        ScheduledRunPacket P A (B p.val) movie (physicalRunAxis p).val M bottom top expansion a K (band (assign p))),
    I.card ≤ countBound → (∀ j, (L : ℤ) ≤ A.upper j - A.lower j) →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    (∀ p : PhysicalRunIndex I kind, A.lower movie + (bottom : ℤ) ≤ (band (assign p)).lower ∧
      (band (assign p)).upper ≤ A.upper movie - (top : ℤ)) →
    let base := projectedLatticeBox A movie
    PositiveArrayStage base.finsetCells (ArrayBoundary.empty P movie scale)
      (ArrayBoundary.empty P movie scale)
      ((I.biUnion fun p => (scheduledMoviePhysicalBox pack p).finsetCells) ∩
        extrudedRegion movie (A.lower movie) bottom base.finsetCells)
      (A.lower movie) bottom := by
  obtain ⟨D, hD, build⟩ := hP.exists_uniform_scheduledBottomCap_of_footprints_four movie
  refine ⟨D, hD, ?_⟩
  intro M hM hDM bottom hBottom hPeriod
  obtain ⟨g0, hg0, hCap, build⟩ := build M hM hDM bottom hBottom hPeriod
  refine ⟨g0, hg0, hCap, ?_⟩
  intro countBound B0 expansion
  obtain ⟨G, L, hG, hL, build⟩ := build countBound B0 expansion
  refine ⟨G, L, hG, hL, ?_⟩
  intro ι β I A B kind assign band top a K scale pack
  exact build I A B kind assign band top scale (fun p => (pack p).toRunFootprint)

end ContinuousRectangleTilings
