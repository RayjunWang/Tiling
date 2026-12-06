import Theorems.RectangleTilingsNativeLeadGuards
import Theorems.RectangleTilingsNativeWideLeadGap

/-! Allocate late native lead endpoints around all literal stationary obstacles. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The two early transverse exclusions for a wide native lead. Use
coordinate one unless a stationary rod is long in that coordinate. -/
def stationaryLeadBans {ρ : Type} (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (T : ℕ) (j : Fin 3) : Finset ℤ :=
  if j = 0 then blockedCohortMeshLabels (S.filter fun r => long r = 1) R T 0
  else if j = 1 then blockedCohortMeshLabels (S.filter fun r => long r ≠ 1) R T 1 else ∅

theorem stationaryLeadBans_card {ρ : Type} (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (long : ρ → Fin 3) (T bound : ℕ)
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (bound : ℤ)) (j : Fin 3) :
    (stationaryLeadBans S R long T j).card ≤ S.card * bound := by
  classical
  by_cases hj : j = 0
  · simp only [stationaryLeadBans, if_pos hj]
    apply (blockedCohortMeshLabels_card_le _ R T bound 0 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
    exact hShort r hr 0 (by rw [hl]; decide)
  · by_cases hj' : j = 1
    · simp only [stationaryLeadBans, if_neg hj, if_pos hj']
      apply (blockedCohortMeshLabels_card_le _ R T bound 1 ?_).trans
        (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
      intro r hr
      obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
      exact hShort r hr 1 (Ne.symm hl)
    · simp [stationaryLeadBans, hj, hj']

/-- Finish the lead placement after all the raw guards are frozen.
The late normal search excludes their bounded old-two intervals and
the corresponding short intervals of the stationary rods. It keeps
the early wide tangent labels and the entire physical lead. -/
theorem exists_protectedNativeLeadSites_withRayReadback {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hNest : ∀ v, (raw v).IsNestedIn B)
    (hWidth : ∀ v, (raw v).upper 2 - (raw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S R long T j)
    (hOld : Function.Injective fun i => old i 1) :
    let rayBudget := minimum + ((Fintype.card V * rawWidth + S.card * stationaryWidth) + Fintype.card I + 1) *
      (4 * T) + 3 * T
    (∀ i, if side i then (rayBudget : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (rayBudget : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2) →
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) raw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) R T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn B ∧ (outer i).IsNestedIn B ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i, let G := nativeWideLeadGuard (raw (owner i)) (side i) rayBudget
        (placedGridRoom T (q i)).IsNestedIn G ∧ (outer i).IsNestedIn G) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (R r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by
  classical
  intro rayBudget hDepth
  let rawBan := blockedCohortMeshLabels (Finset.univ : Finset V) raw T 2
  let S' := S.filter fun r => long r = 1
  let rodBan := blockedCohortMeshLabels S' R T 2
  let used := rawBan ∪ rodBan
  have hRaw : rawBan.card ≤ Fintype.card V * rawWidth := by
    simpa only [Finset.card_univ] using blockedCohortMeshLabels_card_le (Finset.univ : Finset V) raw T rawWidth 2
      (fun v _ => hWidth v)
  have hRod : rodBan.card ≤ S.card * stationaryWidth := by
    apply (blockedCohortMeshLabels_card_le S' R T stationaryWidth 2 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hr
    exact hShort r hr 2 (by rw [hl]; decide)
  have hCount : used.card ≤ Fintype.card V * rawWidth + S.card * stationaryWidth :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hRaw hRod)
  have hReach : minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T ≤ rayBudget :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
  have hGrow (i : I) :
      let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
      if side i then (reach : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2 else
        (reach : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2 := by
    have h := hDepth i
    cases hs : side i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
      exact (Int.ofNat_le.mpr hReach).trans h
  obtain ⟨hGuard, q, hZ, hEach⟩ := exists_nativeWideLeadRoomFamily_in_ambient B (raw ∘ owner)
    T minimum old side used hT (fun i => hNest (owner i)) hTangent hGrow
  have hSame (i : I) (j : Fin 3) (hj : j ≠ 2) : q i j = old i j := (hEach i).2.1 j hj
  have hX : Function.Injective fun i => q i 1 := by
    intro i k h
    change q i 1 = q k 1 at h
    rw [hSame i 1 (by decide), hSame k 1 (by decide)] at h
    exact hOld h
  refine ⟨q, hX, hZ, hSame, fun i => ⟨fun h => (hEach i).1 (Finset.mem_union_left _ h),
    fun h => (hEach i).1 (Finset.mem_union_right _ h)⟩, ?_⟩
  intro outer
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hh := hEach i
    have step : ∀ W : HalfOpenLatticeBox 3,
        W.IsNestedIn (nativeWideLeadGuard (raw (owner i)) (side i)
          (minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T)) → W.IsNestedIn B := by
      intro W hW j
      exact ⟨(hGuard i j).1.trans (hW j).1, (hW j).2.1, (hW j).2.2.trans (hGuard i j).2.2⟩
    exact ⟨step _ hh.2.2.1, step _ hh.2.2.2.1,
      by simpa only [outer, nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_self] using hh.2.2.2.2⟩
  · intro i G
    let reach := minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T
    let localGuard := nativeWideLeadGuard (raw (owner i)) (side i) reach
    have hLocal : localGuard.IsNestedIn G := by
      intro j
      have h := Int.ofNat_le.mpr hReach
      have hj' := (hGuard i j).2.1
      change localGuard.lower j ≤ localGuard.upper j at hj'
      refine ⟨?_, hj', ?_⟩
      all_goals
        by_cases hj : j = 2
        · subst j
          cases hs : side i <;> simp [localGuard, G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, hs] <;> omega
        · simp [localGuard, G, nativeWideLeadGuard, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
    have nested {W : HalfOpenLatticeBox 3} (hW : W.IsNestedIn localGuard) : W.IsNestedIn G :=
      fun j => ⟨(hLocal j).1.trans (hW j).1, (hW j).2.1, (hW j).2.2.trans (hLocal j).2.2⟩
    exact ⟨nested (hEach i).2.2.1, nested (hEach i).2.2.2.1⟩
  · intro i r hr
    by_cases hl : long r = 1
    · apply disjoint_of_meshCoordinate_not_blocked (S := S.filter fun p => long p = 1) R T 0 (q i 0)
        (nativeWideLeadRoom_tangent_label (raw (owner i)) T hT (q i) (side i) 0 (by decide)) _ r
        (Finset.mem_filter.mpr ⟨hr, hl⟩)
      simpa only [hSame i 0 (by decide), stationaryLeadBans, if_true] using hBan i 0 (by decide)
    · apply disjoint_of_meshCoordinate_not_blocked (S := S.filter fun p => long p ≠ 1) R T 1 (q i 1)
        (nativeWideLeadRoom_tangent_label (raw (owner i)) T hT (q i) (side i) 1 (by decide)) _ r
        (Finset.mem_filter.mpr ⟨hr, hl⟩)
      simpa only [hSame i 1 (by decide), stationaryLeadBans, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true]
        using hBan i 1 (by decide)
  · intro i k hne
    exact nativeWideLeadTube_separated_of_distinct_label (raw (owner i)) (raw (owner k)) T (q i) (q k)
      (side i) (side k) 1 (by decide) (fun h => hne (hX h))

/-- Late native lead placement with only the original ambient readback. -/
theorem exists_protectedNativeLeadSites {V I ρ : Type} [Fintype V] [Fintype I]
    (B : HalfOpenLatticeBox 3) (raw : V → HalfOpenLatticeBox 3) (owner : I → V)
    (T minimum rawWidth stationaryWidth : ℕ) (old : I → Site 3) (side : I → Bool)
    (S : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hT : 0 < T) (hNest : ∀ v, (raw v).IsNestedIn B)
    (hWidth : ∀ v, (raw v).upper 2 - (raw v).lower 2 ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ S, ∀ j ≠ long r, (R r).upper j - (R r).lower j ≤ (stationaryWidth : ℤ))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) → (raw (owner i)).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (raw (owner i)).upper j)
    (hBan : ∀ i j, j ≠ (2 : Fin 3) → old i j ∉ stationaryLeadBans S R long T j)
    (hOld : Function.Injective fun i => old i 1) :
    let rayBudget := minimum + ((Fintype.card V * rawWidth + S.card * stationaryWidth) + Fintype.card I + 1) *
      (4 * T) + 3 * T
    (∀ i, if side i then (rayBudget : ℤ) ≤ (raw (owner i)).lower 2 - B.lower 2
      else (rayBudget : ℤ) ≤ B.upper 2 - (raw (owner i)).upper 2) →
    ∃ q : I → Site 3,
      (Function.Injective fun i => q i 1) ∧ (Function.Injective fun i => q i 2) ∧
      (∀ i j, j ≠ (2 : Fin 3) → q i j = old i j) ∧
      (∀ i, q i 2 ∉ blockedCohortMeshLabels (Finset.univ : Finset V) raw T 2 ∧
        q i 2 ∉ blockedCohortMeshLabels (S.filter fun r => long r = 1) R T 2) ∧
      let outer (i : I) := nativeWideLeadTube (raw (owner i)) T (q i) (side i) false
      (∀ i, (placedGridRoom T (q i)).IsNestedIn B ∧ (outer i).IsNestedIn B ∧
        (minimum : ℤ) ≤ (outer i).upper 2 - (outer i).lower 2) ∧
      (∀ i r, r ∈ S → Disjoint ((placedGridRoom T (q i)).cells ∪ (outer i).cells) (R r).cells) ∧
      Pairwise fun i k => (outer i).SeparatedBy (outer k) (T : ℤ) := by
  intro rayBudget hDepth
  obtain ⟨q, hX, hZ, hPhase, hClear, hNested, _, hAvoid, hApart⟩ :=
    exists_protectedNativeLeadSites_withRayReadback B raw owner T minimum rawWidth stationaryWidth old side S R long
      hT hNest hWidth hShort hTangent hBan hOld hDepth
  exact ⟨q, hX, hZ, hPhase, hClear, hNested, hAvoid, hApart⟩

end ContinuousRectangleTilings
