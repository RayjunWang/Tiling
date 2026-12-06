import Theorems.RectangleTilingsCohortPhysicalPlacement
import Theorems.RectangleTilingsCohortUpperInputChart

/-! Private terminal columns for bounded vertically stacked F/G neighborhoods. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton
open ProjectedArray

/-- The mesh labels whose cells meet a physical box in the specified
coordinate. We enumerate the literal interval, including negative sites. -/
def blockedCohortMeshLabels {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T : ℕ) (axis : Fin 3) : Finset ℤ :=
  S.biUnion fun t => (Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)

theorem blockedCohortMeshLabels_card_le {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (T width : ℕ) (axis : Fin 3) (hWidth : ∀ t ∈ S, (B t).upper axis - (B t).lower axis ≤ (width : ℤ)) :
    (blockedCohortMeshLabels S B T axis).card ≤ S.card * width := by
  calc
    _ ≤ ∑ t ∈ S, ((Finset.Ico ((B t).lower axis) ((B t).upper axis)).image (· / gridPitch T)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, width := by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans ?_
      rw [Int.card_Ico]
      exact Int.toNat_le.mpr (hWidth t ht)
    _ = _ := by simp

theorem mem_blockedCohortMeshLabels_of_interval {ι : Type*} {S : Finset ι}
    {B : ι → HalfOpenLatticeBox 3} {T : ℕ} {axis : Fin 3} {t : ι} (ht : t ∈ S)
    {x : ℤ} (hx : (B t).lower axis ≤ x ∧ x < (B t).upper axis) :
    x / gridPitch T ∈ blockedCohortMeshLabels S B T axis :=
  Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, Finset.mem_Ico.mpr hx, rfl⟩⟩

theorem gridRoom_interval_ediv (T : ℕ) (hT : 0 < T) (p : Site 3) (j : Fin 3) (x : ℤ)
    (hx : (placedGridRoom T p).lower j ≤ x ∧ x < (placedGridRoom T p).upper j) :
    x / gridPitch T = p j := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  have hlo : p j ≤ x / gridPitch T := (Int.le_ediv_iff_mul_le hp).mpr hx.1
  have hhi : x / gridPitch T < p j + 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by
    rw [add_mul, one_mul]
    have hh := hx.2
    change x < p j * gridPitch T + 3 * (T : ℤ) at hh
    dsimp only [gridPitch] at *
    omega)
  omega

/-- Each horizontal normal may avoid a much longer finite list than the
transverse aperture must accommodate. Both horizontal room coordinates
are injective, while the normal coordinate also escapes its blocked list. -/
theorem exists_stackedCohortExitFamily {ι : Type*} (S : Finset ι)
    (blocked : Fin 3 → Finset ℤ) (a : ι → Site 3) (s : ι → Fin 3 → Bool) (axis : ι → Fin 3)
    (cut : ι → ℤ) (f : ι → Fin 3 → ℕ) (T clearance minSpan : ℕ) (hT : 0 < T)
    (hAxis : ∀ t ∈ S, axis t ≠ 2)
    (hFit : ∀ t ∈ S, ∀ j ≠ axis t,
      3 * T + (S.card + 1) * (4 * T) + clearance ≤ f t j) :
    ∃ (q : ι → Fin 3 → ℕ) (p : ι → Site 3) (span : ι → ℕ),
      (∀ j ≠ 2, (S : Set ι).InjOn (fun t => p t j)) ∧
      ∀ t ∈ S, p t (axis t) ∉ blocked (axis t) ∧ minSpan ≤ span t ∧
        span t < minSpan + ((blocked (axis t)).card + S.card + 1) * (4 * T) ∧
        (∀ j ≠ axis t, clearance ≤ q t j ∧ q t j + 3 * T ≤ f t j) ∧
        CorridorRoomProfile (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (q t) (3 * T) (span t))
          (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (openCornerExitOffset (q t) T) T (span t))
          (placedGridRoom T (p t)) (placedGridCore T (p t)) (axis t) (s t (axis t)) := by
  classical
  let Spec (t : ι) (q : Fin 3 → ℕ) (p : Site 3) (span : ℕ) :=
    p (axis t) ∉ blocked (axis t) ∧ minSpan ≤ span ∧
      span < minSpan + ((blocked (axis t)).card + S.card + 1) * (4 * T) ∧
      (∀ j ≠ axis t, clearance ≤ q j ∧ q j + 3 * T ≤ f t j) ∧
      CorridorRoomProfile (openCornerGridExitLink (a t) (s t) (axis t) (cut t) q (3 * T) span)
        (openCornerGridExitLink (a t) (s t) (axis t) (cut t) (openCornerExitOffset q T) T span)
        (placedGridRoom T p) (placedGridCore T p) (axis t) (s t (axis t))
  have build (J : Finset ι) (hJS : J ⊆ S) : ∃ (q : ι → Fin 3 → ℕ) (p : ι → Site 3) (span : ι → ℕ),
      (∀ j ≠ 2, (J : Set ι).InjOn (fun t => p t j)) ∧ ∀ t ∈ J, Spec t (q t) (p t) (span t) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, by simp, by simp⟩
    | @insert t J ht ih =>
      have htS := hJS (Finset.mem_insert_self t J)
      have hJ : J ⊆ S := fun _ hu => hJS (Finset.mem_insert_of_mem hu)
      obtain ⟨q, p, span, hInj, hSpec⟩ := ih hJ
      let used (j : Fin 3) := (if j = axis t then blocked j else ∅) ∪
        (if j = 2 then ∅ else J.image (fun u => p u j))
      have hCard (j : Fin 3) : (J.image (fun u => p u j)).card ≤ S.card :=
        Finset.card_image_le.trans (Finset.card_le_card hJ)
      have hCardTrans (j : Fin 3) (hj : j ≠ axis t) : (used j).card ≤ S.card := by
        by_cases hv : j = 2
        · simp only [used, if_neg hj, if_pos hv, Finset.empty_union, Finset.card_empty, Nat.zero_le]
        · simpa only [used, if_neg hj, if_neg hv, Finset.empty_union] using hCard j
      have hCardNormal : (used (axis t)).card ≤ (blocked (axis t)).card + S.card := by
        simp [used, hAxis t htS]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hCard _) _)
      obtain ⟨q', p', span', hlo, hhi, hRange, hUnused, hProf⟩ :=
        exists_openCornerGridExitRoom_avoiding (a t) (s t) (axis t) (cut t) T clearance minSpan hT
          (f t) used (fun j hj => by
            have hh := Nat.mul_le_mul_right (4 * T) (Nat.add_le_add_right (hCardTrans j hj) 1)
            have h := hFit t htS j hj
            omega)
      have hu (j : Fin 3) (hj : j ≠ 2) : p' j ∉ J.image (fun u => p u j) := by
        intro h
        apply hUnused j
        exact Finset.mem_union_right _ (by simpa [hj] using h)
      have hNew : Spec t q' p' span' := by
        refine ⟨?_, hlo, ?_, hRange, hProf⟩
        · intro h
          apply hUnused (axis t)
          exact Finset.mem_union_left _ (by simpa using h)
        · exact hhi.trans_le (Nat.add_le_add_left
            (Nat.mul_le_mul_right (4 * T) (Nat.add_le_add_right hCardNormal 1)) _)
      refine ⟨Function.update q t q', Function.update p t p', Function.update span t span', ?_, ?_⟩
      · intro j hj x hx y hy he
        rw [Finset.mem_coe] at hx hy
        rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
        · exact hx.trans hy.symm
        · subst x
          have hn : y ≠ t := fun e => ht (e ▸ hy)
          simp only [Function.update_self, Function.update_of_ne hn] at he
          exact (hu j hj (Finset.mem_image.mpr ⟨y, hy, he.symm⟩)).elim
        · subst y
          have hn : x ≠ t := fun e => ht (e ▸ hx)
          simp only [Function.update_self, Function.update_of_ne hn] at he
          exact (hu j hj (Finset.mem_image.mpr ⟨x, hx, he⟩)).elim
        · have hnx : x ≠ t := fun e => ht (e ▸ hx)
          have hny : y ≠ t := fun e => ht (e ▸ hy)
          exact hInj j hj hx hy (by simpa only [Function.update_of_ne hnx, Function.update_of_ne hny] using he)
      · intro u hu
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          simpa only [Function.update_self] using hNew
        · have hn : u ≠ t := fun e => ht (e ▸ hu)
          simpa only [Function.update_of_ne hn] using hSpec u hu
  exact build S (Finset.Subset.refl _)

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

/-- Vertically overlapping projections are allowed. A foreign column
misses a native link by distinct tangent labels or by its globally
unblocked normal label. Nodes and exit links need only be disjoint as
three-dimensional regions. -/
def protectedChart_of_stackedGuards (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    (branch : Fin (n + 1) → CohortTerminalBranch (W.physicalWithEntrances T hT axis side))
    (banned : Fin 3 → Finset ℤ)
    (hTerm : ∀ j, (branch j).room = terminal j)
    (hAxis : ∀ j, (branch j).axis = axis j)
    (hHorizontal : ∀ j, axis j ≠ 2)
    (hDistinct : ∀ t ≠ (2 : Fin 3), Function.Injective (fun j => W.roomSite (terminal j) t))
    (hSafe : ∀ j, W.roomSite (terminal j) (axis j) ∉ banned (axis j))
    (hNodeBelow : ∀ j u, u ∈ (branch j).outerNode → u 2 < W.level * gridPitch T)
    (hLinkBelow : ∀ j u, u ∈ (branch j).outerLink.finsetCells → u 2 < W.level * gridPitch T)
    (hNodeLabels : ∀ j u, u ∈ (branch j).outerNode → ∀ t ≠ (2 : Fin 3), u t / gridPitch T ∈ banned t)
    (hLinkLabels : ∀ j u, u ∈ (branch j).outerLink.finsetCells →
      ∀ t ≠ (2 : Fin 3), t ≠ axis j → u t / gridPitch T ∈ banned t)
    (hApart : Pairwise fun j k => Disjoint ((branch j).outerNode ∪ (branch j).outerLink.finsetCells)
      ((branch k).outerNode ∪ (branch k).outerLink.finsetCells))
    (hOwn : ∀ j, Disjoint (branch j).outerNode (branch j).outerLink.finsetCells) :
    ProtectedCohortExterior (W.physicalWithEntrances T hT axis side) branch := by
  have column (j : Fin (n + 1)) (u : Site 3) (hu : W.TerminalColumn T j u) (t : Fin 3) (ht : t ≠ 2) :
      u t / gridPitch T = W.roomSite (terminal j) t := gridRoom_interval_ediv T hT _ t _ (hu t ht)
  refine W.protectedChart_of_terminalClearances T hT axis side branch hTerm
    (fun j => hAxis j ▸ hHorizontal j) hNodeBelow hLinkBelow ?_ ?_ ?_ ?_ ?_
  · intro j k u hu hCol
    apply hSafe k
    rw [← column k u hCol (axis k) (hHorizontal k)]
    exact hNodeLabels j u hu (axis k) (hHorizontal k)
  · intro j k hne u hu hCol
    by_cases he : axis k = axis j
    · let t : Fin 3 := if axis j = 0 then 1 else 0
      have ht : t ≠ 2 := by dsimp [t]; split <;> decide
      have ht' : t ≠ axis j := by
        dsimp [t]
        split
        · rename_i h
          rw [h]
          decide
        · rename_i h
          exact Ne.symm h
      have hProf := (branch j).roomAttach
      rw [hTerm j, hAxis j] at hProf
      obtain ⟨hl, hh, _, _⟩ := hProf.transverse t ht'
      have hU := ((branch j).outerLink.mem_finsetCells_iff u).mp hu t
      have hm : (placedGridRoom T (W.roomSite (terminal j))).lower t ≤ u t ∧
          u t < (placedGridRoom T (W.roomSite (terminal j))).upper t := by
        change ((W.physicalWithEntrances T hT axis side).room (terminal j)).lower t ≤ u t ∧
          u t < ((W.physicalWithEntrances T hT axis side).room (terminal j)).upper t
        rw [hl, hh]
        exact hU
      exact hne (hDistinct t ht ((gridRoom_interval_ediv T hT _ t _ hm).symm.trans (column k u hCol t ht)))
    · apply hSafe k
      rw [← column k u hCol (axis k) (hHorizontal k)]
      exact hLinkLabels j u hu (axis k) (hHorizontal k) he
  · exact fun _ _ he => (hApart he).mono Finset.subset_union_left Finset.subset_union_left
  · exact fun _ _ he => (hApart he).mono Finset.subset_union_right Finset.subset_union_right
  · intro j k
    by_cases he : j = k
    · subst k
      exact hOwn j
    · exact (hApart he).mono Finset.subset_union_left Finset.subset_union_right

end PrivateCohortComb

/-- Every transverse site of an actual exit lies in the literal projected
window of its originating footprint, including reflected apertures. -/
theorem openCornerGridExitLink_transverse_mem_blocked {ι : Type*} (S : Finset ι)
    (B : ι → HalfOpenLatticeBox 3) (t : ι) (ht : t ∈ S) (reverse : Fin 3 → Bool)
    (f q : Fin 3 → ℕ) (hF : ∀ j, (B t).upper j - (B t).lower j = (f j : ℤ))
    (T span : ℕ) (axis : Fin 3) (cut : ℤ)
    (hFit : ∀ j ≠ axis, q j + 3 * T ≤ f j)
    {u : Site 3}
    (hu : u ∈ (openCornerGridExitLink (openCornerAnchor (B t) reverse) reverse axis cut q
      (3 * T) span).finsetCells) (j : Fin 3) (hj : j ≠ axis) :
    u j / gridPitch T ∈ blockedCohortMeshLabels S B T j := by
  rw [openCornerGridExitLink, mem_openCornerBox] at hu
  have h := hu j
  have hSize := hF j
  have hFit' : (q j : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast hFit j hj
  have hq : (0 : ℤ) ≤ q j := Int.natCast_nonneg _
  apply mem_blockedCohortMeshLabels_of_interval ht
  cases hs : reverse j <;> simp [hj, hs, openCornerCoordinate, openCornerAnchor, Nat.cast_mul] at h <;> omega

/-- Uniform extra reach is fixed before the actual footprint positions.
The first entrance and its aligned room both lie within this budget. -/
def stackedEscapeExtra (T minSpan count nodeWidth : ℕ) : ℕ :=
  minSpan + (count * nodeWidth + count + 1) * (4 * T) + 3 * T

/-- The numerical certificate for a selected native F or G exit. -/
structure StackedPhysicalExit (T minSpan extra : ℕ) (physical : HalfOpenLatticeBox 3)
    (f L : Fin 3 → ℕ) (reverse : Fin 3 → Bool) (axis : Fin 3) where
  offset : Fin 3 → ℕ
  site : Site 3
  span : ℕ
  span_min : minSpan ≤ span
  span_max : span + 3 * T ≤ extra
  transverse : ∀ j ≠ axis, offset j + 3 * T ≤ f j
  profile : CorridorRoomProfile
    (openCornerGridExitLink (openCornerAnchor physical reverse) reverse axis (openCornerReach f L axis)
      offset (3 * T) span)
    (openCornerGridExitLink (openCornerAnchor physical reverse) reverse axis (openCornerReach f L axis)
      (openCornerExitOffset offset T) T span)
    (placedGridRoom T site) (placedGridCore T site) axis (reverse axis)

/-- Actual bounded F/G exits for an entire family are fitted in the original
ambient. Their room labels avoid all native node projections in the normal
direction and are pairwise distinct in both horizontal coordinates. -/
theorem exists_stackedPhysicalExits_in_ambient {ι : Type} [Fintype ι]
    (M : ℕ+) (ambient : HalfOpenLatticeBox 3) (F : ι → HalfOpenLatticeBox 3)
    (f : ι → Fin 3 → ℕ) (axis : ι → Fin 3) (T clearance minSpan width count : ℕ)
    (hT : 0 < T) (hAxis : ∀ t, axis t ≠ 2) (hCount : Fintype.card ι ≤ count)
    (hNested : ∀ t, (F t).IsNestedIn ambient)
    (hSize : ∀ t j, (F t).upper j - (F t).lower j = (f t j : ℤ))
    (hWidth : ∀ t j, f t j ≤ width)
    (hAperture : ∀ t j, j ≠ axis t → 3 * T + (count + 1) * (4 * T) + clearance ≤ f t j)
    (hRoom : ∀ j, (2 * (2 * width + T + M + stackedEscapeExtra T minSpan count
      (2 * width + T + M)) : ℕ) ≤ ambient.upper j - ambient.lower j) :
    ∃ (L : ι → Fin 3 → ℕ) (reverse : ι → Fin 3 → Bool),
      let nodeWidth := 2 * width + T + (M : ℕ)
      let extra := stackedEscapeExtra T minSpan count nodeWidth
      let node (t : ι) := openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t)
        (openCornerReach (f t) (L t))
      let guard (t : ι) := openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t)
        (openCornerPaddedReach (f t) (L t) extra)
      (∀ t j, (M : ℕ) ∣ L t j ∧ f t j + T ≤ L t j ∧ L t j < f t j + T + M) ∧
      (∀ t, (guard t).IsNestedIn ambient) ∧
      (∀ t j, (F t).lower j = ambient.lower j → reverse t j = false) ∧
      (∀ t j, (F t).upper j = ambient.upper j → reverse t j = true) ∧
      ∃ E : ∀ t, StackedPhysicalExit T minSpan extra (F t) (f t) (L t) (reverse t) (axis t),
        (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (E t).site j) ∧
        (∀ t, (E t).site (axis t) ∉ blockedCohortMeshLabels Finset.univ node T (axis t)) ∧
        ∀ t, (openCornerGridExitLink (openCornerAnchor (F t) (reverse t)) (reverse t)
          (axis t) (openCornerReach (f t) (L t) (axis t)) (E t).offset (3 * T) (E t).span).finsetCells ∪
            (placedGridRoom T (E t).site).finsetCells ⊆ (guard t).finsetCells := by
  classical
  let nodeWidth := 2 * width + T + (M : ℕ)
  let extra := stackedEscapeExtra T minSpan count nodeWidth
  let maxSpan := minSpan + (count * nodeWidth + count + 1) * (4 * T)
  have hExtra : extra = maxSpan + 3 * T := rfl
  choose L hL using fun t => exists_openCorner_periodicLengths M (f t) T
  have hNative (t) (j : Fin 3) : openCornerReach (f t) (L t) j ≤ nodeWidth := by
    dsimp only [nodeWidth]
    fin_cases j
    · have hw := hWidth t 0
      have hl := (hL t 0).2.2
      simp [openCornerReach]
      omega
    · have hw := hWidth t 1
      have hl := (hL t 1).2.2
      simp [openCornerReach]
      omega
    · have hw := hWidth t 2
      have hl := (hL t 2).2.2
      simp [openCornerReach]
      omega
  have hGrow (t) (j : Fin 3) : f t j < openCornerReach (f t) (L t) j := by
    fin_cases j
    · have hl := (hL t 0).2.1
      simpa [openCornerReach] using (show f t 0 < L t 0 by omega)
    · have hl := (hL t 1).2.1
      simp [openCornerReach]
      omega
    · have hl := (hL t 2).2.1
      simpa [openCornerReach] using (show f t 2 < L t 2 by omega)
  have hPad (t) (j : Fin 3) : openCornerReach (f t) (L t) j ≤ openCornerPaddedReach (f t) (L t) extra j :=
    Nat.le_add_right _ _
  have hMax (t) (j : Fin 3) : openCornerPaddedReach (f t) (L t) extra j ≤ nodeWidth + extra := by
    unfold openCornerPaddedReach
    have h := hNative t j
    split <;> omega
  have hGeom (t) (j : Fin 3) : 2 * (openCornerPaddedReach (f t) (L t) extra j : ℤ) -
      (f t j : ℤ) ≤ ambient.upper j - ambient.lower j := by
    have hh := (Int.ofNat_le.mpr (hMax t j))
    have hw := hRoom j
    change ((2 * (nodeWidth + extra) : ℕ) : ℤ) ≤ _ at hw
    push_cast at hw hh
    have hsize : (0 : ℤ) ≤ f t j := Int.natCast_nonneg _
    omega
  choose reverse hGuard hLow hHigh using fun t =>
    exists_openCorner_inward_hull ambient (F t) (f t) (openCornerPaddedReach (f t) (L t) extra)
      (hNested t) (hSize t) (fun j => (hGrow t j).trans_le (hPad t j)) (hGeom t)
  let anchor (t : ι) := openCornerAnchor (F t) (reverse t)
  let node (t : ι) := openCornerHull (anchor t) (reverse t) (openCornerReach (f t) (L t))
  let guard (t : ι) := openCornerHull (anchor t) (reverse t) (openCornerPaddedReach (f t) (L t) extra)
  let J : Finset ι := Finset.univ
  let blocked := blockedCohortMeshLabels J node T
  have hCount' : J.card ≤ count := by simpa [J] using hCount
  have hBlocked (j : Fin 3) : (blocked j).card ≤ count * nodeWidth := by
    refine (blockedCohortMeshLabels_card_le J node T nodeWidth j (fun t _ => ?_)).trans
      (Nat.mul_le_mul_right nodeWidth hCount')
    simpa [node, openCornerHull, openCornerBox_width] using Int.ofNat_le.mpr (hNative t j)
  have hFit (t : ι) (_ : t ∈ J) (j : Fin 3) (hj : j ≠ axis t) :
      3 * T + (J.card + 1) * (4 * T) + clearance ≤ f t j := by
    have hm := Nat.mul_le_mul_right (4 * T) (Nat.add_le_add_right hCount' 1)
    have hh := hAperture t j hj
    omega
  obtain ⟨q, p, span, hDistinct, hEx⟩ :=
    exists_stackedCohortExitFamily J blocked anchor reverse axis (fun t => openCornerReach (f t) (L t) (axis t))
      f T clearance minSpan hT (fun t _ => hAxis t) hFit
  have hs (t : ι) := hEx t (Finset.mem_univ t)
  have hSpan (t : ι) : span t ≤ maxSpan := by
    have hMul := Nat.mul_le_mul_right (4 * T) (show (blocked (axis t)).card + J.card + 1 ≤
      count * nodeWidth + count + 1 by have h := hBlocked (axis t); omega)
    have hx := (hs t).2.2.1
    dsimp only [maxSpan]
    omega
  let E (t : ι) : StackedPhysicalExit T minSpan extra (F t) (f t) (L t) (reverse t) (axis t) :=
    ⟨q t, p t, span t, (hs t).2.1, by rw [hExtra]; exact Nat.add_le_add_right (hSpan t) _,
      fun j hj => ((hs t).2.2.2.1 j hj).2, (hs t).2.2.2.2⟩
  refine ⟨L, reverse, hL, hGuard, hLow, hHigh, E, ?_, fun t => (hs t).1, ?_⟩
  · intro j hj t t' h
    exact hDistinct j hj (Finset.mem_univ t) (Finset.mem_univ t') h
  · intro t
    dsimp only
    have ha := openCorner_exitLinkWithRoom_subset_guard (anchor t) (reverse t) (axis t)
      (openCornerReach (f t) (L t) (axis t)) (q t) (f t) (p t) T (span t) maxSpan (hSpan t)
      (E t).transverse (E t).profile
    have hb := openCornerExitGuard_subset_paddedHull (anchor t) (reverse t) (f t) (L t) (axis t)
      (hAxis t) T maxSpan (fun j => (hGrow t j).le)
    exact ha.trans hb

namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool} {axis : Fin 3}

def outerLink (E : StackedPhysicalExit T minSpan extra F f L reverse axis) : HalfOpenLatticeBox 3 :=
  openCornerGridExitLink (openCornerAnchor F reverse) reverse axis (openCornerReach f L axis)
    E.offset (3 * T) E.span

def nativeNode (_E : StackedPhysicalExit T minSpan extra F f L reverse axis) : Finset (Site 3) :=
  let A := openCornerArenas (openCornerAnchor F reverse) reverse f L
  if axis = 0 then A.fArena.finsetCells else A.gArena

def nativeInput (_E : StackedPhysicalExit T minSpan extra F f L reverse axis) : Finset (Site 3) :=
  let A := openCornerArenas (openCornerAnchor F reverse) reverse f L
  if axis = 0 then A.footprint.finsetCells else A.gTerminal

theorem nativeNode_in_hull (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (hL : ∀ j, f j ≤ L j) :
    E.nativeNode ⊆ (openCornerHull (openCornerAnchor F reverse) reverse (openCornerReach f L)).finsetCells := by
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover (openCornerAnchor F reverse) reverse f L hL
  unfold nativeNode
  split
  · exact hF
  · exact hG

theorem nativeLink_tangent_neighbours (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    {u : Site 3} (hu : u ∈ E.outerLink.finsetCells) (j : Fin 3) (hj : j ≠ axis) :
    F.lower j ≤ u j ∧ u j < F.upper j := by
  rw [outerLink, openCornerGridExitLink, mem_openCornerBox] at hu
  have h := hu j
  have hSize := hSize j
  have hw : (E.offset j : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast E.transverse j hj
  have hq : (0 : ℤ) ≤ E.offset j := Int.natCast_nonneg _
  cases hs : reverse j <;> simp [hj, hs, openCornerCoordinate, openCornerAnchor, Nat.cast_mul] at h <;> omega

theorem nativeNode_disjoint_link (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (hL : ∀ j, f j ≤ L j) (hAxis : axis ≠ 2) :
    Disjoint E.nativeNode E.outerLink.finsetCells := by
  have h := openCornerHull_horizontalSeparation_from_its_exit (openCornerAnchor F reverse) reverse f L
    axis hAxis T E.span
  have hl := openCorner_exitLinkWithRoom_subset_guard (openCornerAnchor F reverse) reverse axis
    (openCornerReach f L axis) E.offset f E.site T E.span E.span le_rfl E.transverse E.profile
  exact h.disjoint_finsetCells.mono (E.nativeNode_in_hull hL) (Finset.subset_union_left.trans hl)

theorem nativeNode_periodCharge_zero (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (M : ℕ+) (hL : ∀ j, f j ≤ L j) (hPeriod : ∀ j, (M : ℕ) ∣ L j) :
    finiteRegionCharge (periodPalette M) E.nativeNode = 0 := by
  obtain ⟨_, hF, hG, _⟩ := openCornerArenas_neutral M (geometricFactor_period_eq_zero M)
    (openCornerAnchor F reverse) reverse f L hL hPeriod
  unfold nativeNode
  split
  · exact hF
  · exact hG

theorem outerLink_periodCharge_zero (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (M : ℕ+) (hPeriod : (M : ℕ) ∣ T) (hAxis : axis ≠ 2) :
    finiteRegionCharge (periodPalette M) E.outerLink.finsetCells = 0 := by
  have hWidth (j : Fin 3) : E.outerLink.upper j - E.outerLink.lower j =
      if j = axis then (E.span : ℤ) else 3 * (T : ℤ) := by
    unfold outerLink openCornerGridExitLink
    rw [openCornerBox_width]
    by_cases he : j = axis <;> simp [he, Nat.cast_mul]
  refine (E.outerLink.exists_periodBarTiling M 2 (fun j => ?_) ?_).charge_eq_zero
  · have h := hWidth j
    split at h <;> omega
  · rw [hWidth, if_neg hAxis.symm]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hPeriod) 3

/-- The chosen native room becomes a literal branch of the actual layout.
The upper input chart is built from the actual one F or two G rectangles. -/
def branchWithInputChart {V D : Type} (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (hT : 0 < T) (hAxis : axis ≠ 2) (hFat : ∀ j, 3 * T ≤ f j)
    (hWide : ∀ j, f j + T ≤ L j) (hSpan : T ≤ minSpan)
    (Lyt : ProtectedNetworkLayout V D (T : ℤ)) (v : V)
    (hRoom : Lyt.room v = placedGridRoom T E.site) (hCore : Lyt.roomCore v = placedGridCore T E.site)
    (hEntrance : annularArmIndex axis (reverse axis) ∈ Lyt.arms v) :
    { b : CohortTerminalBranch Lyt //
      b.axis = axis ∧ b.room = v ∧ b.outerNode = E.nativeNode ∧ b.outerLink = E.outerLink ∧
        Nonempty (CohortInputBoxChart T b.input b.window) ∧
        (∀ j ≠ axis, b.window.upper j - b.window.lower j = (T : ℤ) ∧
          b.linkCore.upper j - b.linkCore.lower j = (T : ℤ)) ∧ b.input = E.nativeInput } := by
  let a := openCornerAnchor F reverse
  have hL (j : Fin 3) : f j ≤ L j := (Nat.le_add_right _ _).trans (hWide j)
  have hFat' (j : Fin 3) : T ≤ f j := by have h := hFat j; omega
  let A := openCornerArenas a reverse f L
  have hPart : A.Partitions := openCornerArenas_partitions a reverse f L hL
  have hActualSpan : T ≤ E.span := hSpan.trans E.span_min
  have hn : T + 2 * T = 3 * T := by omega
  by_cases he : axis = 0
  · subst axis
    have hp := E.profile
    change CorridorRoomProfile (openCornerGridExitLink a reverse 0 (L 0) E.offset (3 * T) E.span)
      (openCornerGridExitLink a reverse 0 (L 0) (openCornerExitOffset E.offset T) T E.span)
      (placedGridRoom T E.site) (placedGridCore T E.site) 0 (reverse 0) at hp
    rw [openCornerGridExitLink_F, openCornerGridExitLink_F, ← hRoom, ← hCore, ← hn] at hp
    let b := openCornerTerminalBranch Lyt a reverse f L E.offset 0 E.span T hT hL
      (hWide 0) (hFat' 1) hActualSpan le_rfl
      (fun j hj => by simpa only [hn] using E.transverse j hj)
      (fun j _ => by simpa [hn] using hFat j) false v hp hEntrance
    refine ⟨b, rfl, rfl, ?_, ?_, ⟨openCornerFInputChart a reverse f L E.offset T hFat' E.transverse⟩, ?_, rfl⟩
    · exact hPart.fArena_split
    · change openCornerFExitLink a reverse L E.offset (T + 2 * T) E.span =
        openCornerGridExitLink a reverse 0 (L 0) E.offset (3 * T) E.span
      rw [hn, openCornerGridExitLink_F]
    · intro j hj
      change (openCornerFWindow a reverse f L (openCornerExitOffset E.offset T) T).upper j -
        (openCornerFWindow a reverse f L (openCornerExitOffset E.offset T) T).lower j = _ ∧
        (openCornerFExitLink a reverse L (openCornerExitOffset E.offset T) T E.span).upper j -
          (openCornerFExitLink a reverse L (openCornerExitOffset E.offset T) T E.span).lower j = _
      simp only [openCornerFWindow, openCornerFExitLink, openCornerRect_width]
      fin_cases j <;> simp_all
  · have hOne : axis = 1 := by fin_cases axis <;> simp_all
    subst axis
    have hp := E.profile
    change CorridorRoomProfile
      (openCornerGridExitLink a reverse 1 ((L 1 + f 1 : ℕ) : ℤ) E.offset (3 * T) E.span)
      (openCornerGridExitLink a reverse 1 ((L 1 + f 1 : ℕ) : ℤ) (openCornerExitOffset E.offset T) T E.span)
      (placedGridRoom T E.site) (placedGridCore T E.site) 1 (reverse 1) at hp
    rw [Nat.cast_add, openCornerGridExitLink_G, openCornerGridExitLink_G, ← hRoom, ← hCore, ← hn] at hp
    let b := openCornerTerminalBranch Lyt a reverse f L 0 E.offset T E.span hT hL
      (hWide 0) (hFat' 1) le_rfl hActualSpan (fun j _ => by simpa [hn] using hFat j)
      (fun j hj => by simpa only [hn] using E.transverse j hj) true v hp hEntrance
    refine ⟨b, rfl, rfl, ?_, ?_,
      ⟨openCornerGInputChart a reverse f L E.offset T hL hFat' (hWide 1) (hWide 2) E.transverse⟩, ?_, rfl⟩
    · exact hPart.gArena_split
    · change openCornerGExitLink a reverse f L E.offset (T + 2 * T) E.span =
        openCornerGridExitLink a reverse 1 ((L 1 + f 1 : ℕ) : ℤ) E.offset (3 * T) E.span
      rw [hn, Nat.cast_add, openCornerGridExitLink_G]
    · intro j hj
      change (openCornerGWindow a reverse f L (openCornerExitOffset E.offset T) T).upper j -
        (openCornerGWindow a reverse f L (openCornerExitOffset E.offset T) T).lower j = _ ∧
        (openCornerGExitLink a reverse f L (openCornerExitOffset E.offset T) T E.span).upper j -
          (openCornerGExitLink a reverse f L (openCornerExitOffset E.offset T) T E.span).lower j = _
      simp only [openCornerGWindow, openCornerGExitLink, openCornerRect_width]
      fin_cases j <;> simp_all

end StackedPhysicalExit

/-- Convert the chosen physical exits into an actual protected chart.
Distinct physical guards need only be disjoint in three dimensions. -/
theorem PrivateCohortComb.exists_stackedPhysicalChart {n : ℕ} (W : PrivateCohortComb n)
    (T minSpan extra : ℕ) (hT : 0 < T) (hSpan : T ≤ minSpan) (ambient : HalfOpenLatticeBox 3)
    (F : Fin (n + 1) → HalfOpenLatticeBox 3)
    (f L : Fin (n + 1) → Fin 3 → ℕ) (reverse : Fin (n + 1) → Fin 3 → Bool)
    (axis : Fin (n + 1) → Fin 3)
    (E : ∀ t, StackedPhysicalExit T minSpan extra (F t) (f t) (L t) (reverse t) (axis t))
    (hAxis : ∀ j, axis j ≠ 2)
    (hSize : ∀ t j, (F t).upper j - (F t).lower j = (f t j : ℤ))
    (hFat : ∀ t j, 3 * T ≤ f t j) (hL : ∀ t j, f t j + T ≤ L t j)
    (hMatch : ∀ t, W.roomSite (PrivateCohortComb.terminal t) = (E t).site)
    (hDistinct : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => (E t).site j) :
    let node (t : Fin (n + 1)) :=
      openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t) (openCornerReach (f t) (L t))
    let guard (t : Fin (n + 1)) := openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t)
      (openCornerPaddedReach (f t) (L t) extra)
    let Lyt := W.physicalWithEntrances T hT axis (fun t => reverse t (axis t))
    (∀ t, (E t).site (axis t) ∉ blockedCohortMeshLabels Finset.univ node T (axis t)) →
    (∀ t, (guard t).upper 2 ≤ W.level * gridPitch T) →
    (∀ t, (guard t).IsNestedIn ambient) →
    (∀ t, (E t).outerLink.finsetCells ⊆ (guard t).finsetCells) →
    (Pairwise fun t u => Disjoint (guard t).finsetCells (guard u).finsetCells) →
    Lyt.arena ⊆ ambient.finsetCells →
    ∃ (branch : Fin (n + 1) → CohortTerminalBranch Lyt) (X : ProtectedCohortExterior Lyt branch),
      X.arena ⊆ ambient.finsetCells ∧
      (∀ t, Nonempty (CohortInputBoxChart T (branch t).input (branch t).window)) ∧
      (∀ M : ℕ+, (M : ℕ) ∣ T → (∀ t j, (M : ℕ) ∣ L t j) →
        finiteRegionCharge (periodPalette M) X.arena = 0 ∧
        ∀ lower : ℕ, lower ≤ T → Nonempty (CohortCoreCover M lower X.lowerCore)) ∧
      (∀ t, (branch t).outerNode = (E t).nativeNode ∧ (branch t).outerLink = (E t).outerLink ∧
        (branch t).input = (E t).nativeInput) := by
  intro node guard Lyt hSafe hBelow hGuard hLink hApart hRegular
  let v := PrivateCohortComb.terminal (n := n)
  have hRoom (t : Fin (n + 1)) : Lyt.room (v t) = placedGridRoom T (E t).site := by
    change placedGridRoom T (W.roomSite (v t)) = _
    rw [hMatch t]
  have hCore (t : Fin (n + 1)) : Lyt.roomCore (v t) = placedGridCore T (E t).site := by
    change placedGridCore T (W.roomSite (v t)) = _
    rw [hMatch t]
  let B (t : Fin (n + 1)) := (E t).branchWithInputChart hT (hAxis t) (hFat t) (hL t) hSpan Lyt
    (v t) (hRoom t) (hCore t) (W.physicalWithEntrances_has_arm T hT axis (fun t => reverse t (axis t)) t)
  let branch (t : Fin (n + 1)) := (B t).val
  have hW (t : Fin (n + 1)) (j : Fin 3) : f t j ≤ L t j := (Nat.le_add_right _ _).trans (hL t j)
  have hNodeHull (t : Fin (n + 1)) : (branch t).outerNode ⊆ (node t).finsetCells := by
    rw [(B t).property.2.2.1]
    exact (E t).nativeNode_in_hull (hW t)
  have hHullGuard (t : Fin (n + 1)) : (node t).finsetCells ⊆ (guard t).finsetCells := by
    intro u hu
    simp only [node, guard, openCornerHull, mem_openCornerBox] at hu ⊢
    intro j
    have hle : openCornerReach (f t) (L t) j ≤ openCornerPaddedReach (f t) (L t) extra j :=
      Nat.le_add_right _ _
    exact ⟨(hu j).1, (hu j).2.trans_le (Int.ofNat_le.mpr hle)⟩
  have hNodeGuard (t : Fin (n + 1)) := (hNodeHull t).trans (hHullGuard t)
  have hLinkGuard (t : Fin (n + 1)) : (branch t).outerLink.finsetCells ⊆ (guard t).finsetCells := by
    rw [(B t).property.2.2.2.1]
    exact hLink t
  have hWithin (t : Fin (n + 1)) (j : Fin 3) :
      (node t).lower j ≤ (F t).lower j ∧ (F t).upper j ≤ (node t).upper j := by
    have hs := hSize t j
    have hw (k : Fin 3) : (f t k : ℤ) ≤ L t k := Int.ofNat_le.mpr (hW t k)
    have hr : (f t j : ℤ) ≤ openCornerReach (f t) (L t) j := by
      fin_cases j
      · simpa [openCornerReach] using hw 0
      · simp [openCornerReach]
      · simpa [openCornerReach] using hw 2
    cases hr' : reverse t j <;> simp [node, openCornerHull, openCornerBox, openCornerAnchor, hr'] <;> omega
  have hBlockedNode (t) (u : Site 3) (hu : u ∈ (branch t).outerNode) (j : Fin 3) (_ : j ≠ 2) :
      u j / gridPitch T ∈ blockedCohortMeshLabels Finset.univ node T j :=
    mem_blockedCohortMeshLabels_of_interval (Finset.mem_univ t)
      (((node t).mem_finsetCells_iff u).mp (hNodeHull t hu) j)
  have hBlockedLink (t) (u : Site 3) (hu : u ∈ (branch t).outerLink.finsetCells)
      (j : Fin 3) (_ : j ≠ 2) (hj : j ≠ axis t) : u j / gridPitch T ∈
          blockedCohortMeshLabels Finset.univ node T j := by
    rw [(B t).property.2.2.2.1] at hu
    have h := (E t).nativeLink_tangent_neighbours (hSize t) hu j hj
    obtain ⟨hl, hh⟩ := hWithin t j
    exact mem_blockedCohortMeshLabels_of_interval (Finset.mem_univ t) ⟨hl.trans h.1, h.2.trans_le hh⟩
  have below (t : Fin (n + 1)) (u : Site 3) (hu : u ∈ (guard t).finsetCells) :
      u 2 < W.level * gridPitch T :=
    (((guard t).mem_finsetCells_iff u).mp hu 2).2.trans_le (hBelow t)
  have hBoth (t : Fin (n + 1)) :
      (branch t).outerNode ∪ (branch t).outerLink.finsetCells ⊆ (guard t).finsetCells :=
    Finset.union_subset (hNodeGuard t) (hLinkGuard t)
  have hOwn (t : Fin (n + 1)) : Disjoint (branch t).outerNode (branch t).outerLink.finsetCells := by
    rw [(B t).property.2.2.1, (B t).property.2.2.2.1]
    exact (E t).nativeNode_disjoint_link (hW t) (hAxis t)
  let X := W.protectedChart_of_stackedGuards T hT axis (fun t => reverse t (axis t)) branch
    (blockedCohortMeshLabels Finset.univ node T) (fun t => (B t).property.2.1)
    (fun t => (B t).property.1) hAxis
    (fun j hj t u h => hDistinct j hj (by simpa only [hMatch] using h))
    (fun t => by simpa only [hMatch] using hSafe t)
    (fun t u hu => below t u (hNodeGuard t hu)) (fun t u hu => below t u (hLinkGuard t hu))
    hBlockedNode hBlockedLink (fun t u hu => (hApart hu).mono (hBoth t) (hBoth u)) hOwn
  refine ⟨branch, X, ?_, fun t => (B t).property.2.2.2.2.1, ?_, fun t =>
    ⟨(B t).property.2.2.1, (B t).property.2.2.2.1, (B t).property.2.2.2.2.2.2⟩⟩
  · intro u hu
    obtain ⟨part, _, hp⟩ := Finset.mem_biUnion.mp hu
    rcases part with _ | (t | t)
    · exact hRegular hp
    · exact (hGuard t).finsetCells_subset (hNodeGuard t hp)
    · exact (hGuard t).finsetCells_subset (hLinkGuard t hp)
  · intro M hMT hMP
    constructor
    · apply X.arena_periodCharge_zero M
      · exact W.skeleton.placed_arena_periodCharge_zero M T hT hMT
      · intro t
        rw [(B t).property.2.2.1]
        exact (E t).nativeNode_periodCharge_zero M (hW t) (hMP t)
      · intro t
        rw [(B t).property.2.2.2.1]
        exact (E t).outerLink_periodCharge_zero M hMT (hAxis t)
    · intro lower hLower
      have hDiv : (M : ℤ) ∣ (T : ℤ) := Int.natCast_dvd_natCast.mpr hMT
      refine ⟨X.lowerCoreCover_of_periodicBranches (Int.ofNat_lt.mpr hT) (Int.ofNat_le.mpr hLower)
        (fun t j => W.skeleton.placed_roomCore_period M T hMT t j)
        (fun t j hj => W.skeleton.placed_linkCore_period M T hMT t hj) ?_ ?_⟩
      · intro t j hj
        have he : (branch t).axis = axis t := (B t).property.1
        have h' : j ≠ axis t := he ▸ hj
        rw [((B t).property.2.2.2.2.2.1 j h').1]
        exact hDiv
      · intro t j hj
        have he : (branch t).axis = axis t := (B t).property.1
        have h' : j ≠ axis t := he ▸ hj
        rw [((B t).property.2.2.2.2.2.1 j h').2]
        exact hDiv

/-- Padding preserves disjointness from a physical gap on any one of the
three axes. The separating axis can be vertical. -/
theorem stackedPaddedGuards_disjoint_of_physical_gap (F G : HalfOpenLatticeBox 3)
    (s s' : Fin 3 → Bool) (f L f' L' : Fin 3 → ℕ) (extra budget : ℕ)
    (hF : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hG : ∀ j, G.upper j - G.lower j = (f' j : ℤ))
    (hBudgetF : ∀ j, openCornerPaddedReach f L extra j ≤ f j + budget)
    (hBudgetG : ∀ j, openCornerPaddedReach f' L' extra j ≤ f' j + budget)
    (hGap : ∃ j, F.upper j + 2 * (budget : ℤ) ≤ G.lower j ∨
      G.upper j + 2 * (budget : ℤ) ≤ F.lower j) :
    Disjoint (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)).finsetCells
      (openCornerHull (openCornerAnchor G s') s' (openCornerPaddedReach f' L' extra)).finsetCells := by
  obtain ⟨j, h⟩ := hGap
  obtain ⟨hFlo, hFhi⟩ := openCornerPaddedHull_bounds_from_footprint F s f L extra budget hF hBudgetF j
  obtain ⟨hGlo, hGhi⟩ := openCornerPaddedHull_bounds_from_footprint G s' f' L' extra budget hG hBudgetG j
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hu' := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hu j
  have hv' := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hv j
  rcases h with h | h <;> omega

private theorem gridRoom_lower_mem (T : ℕ) (hT : 0 < T) (p : Site 3) :
    (placedGridRoom T p).lower ∈ (placedGridRoom T p).finsetCells := by
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
  intro j
  have ht : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  simp only [placedGridRoom, le_refl, true_and]
  omega

/-- True room labels inside a lower work box automatically have full
mesh cells, a spine lane and a separate private plane in the ambient,
provided the specified positive-end shelf is available. -/
theorem exists_privateCohortComb_from_rooms_in_workspace {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (T : ℕ) (hT : 0 < T)
    (work ambient : HalfOpenLatticeBox 3) (p : ι → Site 3)
    (hDistinct : (J : Set ι).InjOn (fun j => p j 0))
    (hLow : ∀ j, ambient.lower j ≤ work.lower j)
    (hHigh : ∀ j, work.upper j + 8 * (T : ℤ) ≤ ambient.upper j)
    (hIn : ∀ t ∈ J, (placedGridRoom T (p t)).finsetCells ⊆ work.finsetCells) :
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      (∀ j, W.roomSite (PrivateCohortComb.terminal j) = p (order j).val) ∧
      work.upper 2 ≤ W.level * gridPitch T ∧ (W.physical T hT).arena ⊆ ambient.finsetCells := by
  have hT' : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  have hp : 0 < gridPitch T := by dsimp [gridPitch]; omega
  have hlo (t : ι) (ht : t ∈ J) (j : Fin 3) :
      work.lower j ≤ p t j * gridPitch T ∧ p t j * gridPitch T < work.upper j :=
    (work.mem_finsetCells_iff _).mp (hIn t ht (gridRoom_lower_mem T hT (p t))) j
  have hGrid (t : ι) (ht : t ∈ J) (j : Fin 3) :
      ambient.lower j ≤ p t j * gridPitch T ∧ (p t j + 1) * gridPitch T ≤ ambient.upper j := by
    refine ⟨(hLow j).trans (hlo t ht j).1, ?_⟩
    rw [add_mul, one_mul]
    have ha := (hlo t ht j).2
    have hb := hHigh j
    dsimp only [gridPitch] at *
    omega
  have hSide (t : ι) (ht : t ∈ J) (j : Fin 3) : (p t j + 2) * gridPitch T ≤ ambient.upper j := by
    rw [add_mul]
    have ha := (hlo t ht j).2
    have hb := hHigh j
    dsimp only [gridPitch] at *
    omega
  obtain ⟨W, order, hLevel, _, hRooms, hAmbient⟩ :=
    exists_privateCohortComb_in_ambient J n hCard T hT ambient p hDistinct hGrid
      (fun t ht => hSide t ht 2) (fun t ht => hSide t ht 1)
  refine ⟨W, order, hRooms, ?_, hAmbient⟩
  have hm := Int.emod_lt_of_pos (ambient.upper 2) hp
  have he := Int.emod_add_mul_ediv (ambient.upper 2) (gridPitch T)
  change W.level = ambient.upper 2 / gridPitch T - 1 at hLevel
  have hh := hHigh 2
  rw [hLevel, sub_mul, one_mul, mul_comm (_ / _)]
  dsimp only [gridPitch] at *
  omega

/-- A full protected cohort chart from literal separated physical footprints.
Separation can be in any axis. All local guards are chosen inside the work
box, and the entire comb lies in the original ambient including its shelf. -/
theorem exists_stackedCohortChart_from_physical_footprints (n : ℕ) (M : ℕ+)
    (work ambient : HalfOpenLatticeBox 3) (F : Fin (n + 1) → HalfOpenLatticeBox 3)
    (f : Fin (n + 1) → Fin 3 → ℕ) (axis : Fin (n + 1) → Fin 3)
    (T clearance minSpan width : ℕ) (hT : 0 < T) (hSpan : T ≤ minSpan)
    (hAxis : ∀ t, axis t ≠ 2)
    (hIn : ∀ t, (F t).IsNestedIn work)
    (hSize : ∀ t j, (F t).upper j - (F t).lower j = (f t j : ℤ))
    (hWidth : ∀ t j, f t j ≤ width)
    (hAperture : ∀ t j, 3 * T + (n + 2) * (4 * T) + clearance ≤ f t j)
    (hLow : ∀ j, ambient.lower j ≤ work.lower j)
    (hHigh : ∀ j, work.upper j + 8 * (T : ℤ) ≤ ambient.upper j) :
    let nativeBound := 2 * width + T + (M : ℕ)
    let extra := stackedEscapeExtra T minSpan (n + 1) nativeBound
    let budget := nativeBound + extra
    (∀ j, ((2 * budget : ℕ) : ℤ) ≤ work.upper j - work.lower j) →
    (Pairwise fun t u => ∃ j : Fin 3, (F t).upper j + 2 * (budget : ℤ) ≤ (F u).lower j ∨
      (F u).upper j + 2 * (budget : ℤ) ≤ (F t).lower j) →
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥(Finset.univ : Finset (Fin (n + 1))))
      (L : Fin (n + 1) → Fin 3 → ℕ) (reverse : Fin (n + 1) → Fin 3 → Bool),
      let src (j : Fin (n + 1)) := (order j).val
      let Lyt := W.physicalWithEntrances T hT (axis ∘ src) (fun t => reverse (src t) (axis (src t)))
      ∃ (branch : Fin (n + 1) → CohortTerminalBranch Lyt) (X : ProtectedCohortExterior Lyt branch),
        X.arena ⊆ ambient.finsetCells ∧
        (∀ t, Nonempty (CohortInputBoxChart T (branch t).input (branch t).window)) ∧
        (∀ t j, (M : ℕ) ∣ L t j ∧ f t j + T ≤ L t j) ∧
        ((M : ℕ) ∣ T → finiteRegionCharge (periodPalette M) X.arena = 0 ∧
          ∀ lower : ℕ, lower ≤ T → Nonempty (CohortCoreCover M lower X.lowerCore)) ∧
        ∀ t,
          let A := openCornerArenas (openCornerAnchor (F (src t)) (reverse (src t)))
            (reverse (src t)) (f (src t)) (L (src t))
          A.footprint = F (src t) ∧
            ((branch t).outerNode = if axis (src t) = 0 then A.fArena.finsetCells else A.gArena) ∧
            ((branch t).input = if axis (src t) = 0 then (F (src t)).finsetCells else A.gTerminal) := by
  classical
  intro nativeBound extra budget hWork hGap
  have hCount : Fintype.card (Fin (n + 1)) ≤ n + 1 := by simp
  obtain ⟨L, reverse, hL, hGuard, _, _, E, hDistinct, hSafe, hFirst⟩ :=
    exists_stackedPhysicalExits_in_ambient M work F f axis T clearance minSpan width (n + 1)
      hT hAxis hCount hIn hSize hWidth (fun t j _ => hAperture t j) hWork
  let H (t : Fin (n + 1)) := openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t)
    (openCornerPaddedReach (f t) (L t) extra)
  have hRoom (t : Fin (n + 1)) :
      (placedGridRoom T (E t).site).finsetCells ⊆ work.finsetCells :=
    Finset.subset_union_right.trans ((hFirst t).trans (hGuard t).finsetCells_subset)
  obtain ⟨W, order, hMatch, hShelf, hComb⟩ := exists_privateCohortComb_from_rooms_in_workspace
    (Finset.univ : Finset (Fin (n + 1))) n (by simp) T hT work ambient (fun t => (E t).site)
    (fun _ _ _ _ h => hDistinct 0 (by decide) h) hLow hHigh (fun t _ => hRoom t)
  let src (j : Fin (n + 1)) := (order j).val
  have hSrcInj : Function.Injective src := fun _ _ h => order.injective (Subtype.ext h)
  have hSrcSurj : Function.Surjective src := by
    intro t
    obtain ⟨j, hj⟩ := order.surjective ⟨t, Finset.mem_univ _⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  let node (t : Fin (n + 1)) := openCornerHull (openCornerAnchor (F t) (reverse t)) (reverse t)
    (openCornerReach (f t) (L t))
  have hBlocked (j : Fin 3) :
      blockedCohortMeshLabels Finset.univ (node ∘ src) T j =
        blockedCohortMeshLabels Finset.univ node T j := by
    ext z
    simp only [blockedCohortMeshLabels, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨src t, ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨p, rfl⟩ := hSrcSurj t
      exact ⟨p, ht⟩
  have hGuardWithin (t) : (H t).IsNestedIn ambient := by
    intro j
    have hd : (H t).IsNestedIn work := hGuard t
    obtain ⟨hl, hw, hh⟩ := hd j
    have ha := hHigh j
    have hp : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    exact ⟨(hLow j).trans hl, hw, by omega⟩
  have hBudget (t) (j : Fin 3) : openCornerPaddedReach (f t) (L t) extra j ≤ f t j + budget := by
    have hg (k : Fin 3) : L t k ≤ width + T + (M : ℕ) := by
      have h := (hL t k).2.2
      have h₂ := hWidth t k
      omega
    have hy := hWidth t 1
    unfold openCornerPaddedReach
    dsimp only [budget, nativeBound]
    fin_cases j
    · have h := hg 0
      simp [openCornerReach]
      omega
    · have h := hg 1
      simp [openCornerReach]
      omega
    · have h := hg 2
      simp [openCornerReach]
      omega
  have hApart (t u : Fin (n + 1)) (h : t ≠ u) :
      Disjoint (H (src t)).finsetCells (H (src u)).finsetCells :=
    stackedPaddedGuards_disjoint_of_physical_gap _ _ _ _ _ _ _ _ _ _ (hSize _) (hSize _)
      (hBudget _) (hBudget _) (hGap (fun he => h (hSrcInj he)))
  obtain ⟨branch, X, hX, hChart, hPeriod, hBranch⟩ := W.exists_stackedPhysicalChart T minSpan extra hT hSpan ambient
    (F ∘ src) (f ∘ src) (L ∘ src) (reverse ∘ src) (axis ∘ src) (fun t => E (src t))
    (fun t => hAxis (src t)) (fun t => hSize (src t))
    (fun t j => by
      change 3 * T ≤ f (src t) j
      have h := hAperture (src t) j
      omega)
    (fun t j => (hL (src t) j).2.1) hMatch (fun j hj _ _ h => hSrcInj (hDistinct j hj h))
    (fun t => by
      change (E (src t)).site (axis (src t)) ∉ blockedCohortMeshLabels Finset.univ (node ∘ src) T (axis (src t))
      rw [hBlocked]
      exact hSafe (src t))
    (fun t => (hGuard (src t) 2).2.2.trans hShelf) (fun t => hGuardWithin (src t))
    (fun t => Finset.subset_union_left.trans (hFirst (src t))) hApart hComb
  refine ⟨W, order, L, reverse, branch, X, hX, hChart, fun t j => ⟨(hL t j).1, (hL t j).2.1⟩, fun hMT =>
    hPeriod M hMT (fun t j => (hL (src t) j).1), ?_⟩
  intro t
  have hFoot := openCornerArenas_recovers_footprint (F (src t)) (reverse (src t)) (f (src t))
    (L (src t)) (hSize (src t))
  refine ⟨hFoot, (hBranch t).1, ?_⟩
  rw [(hBranch t).2.2]
  let A := openCornerArenas (openCornerAnchor (F (src t)) (reverse (src t))) (reverse (src t))
    (f (src t)) (L (src t))
  change (if axis (src t) = 0 then A.footprint.finsetCells else A.gTerminal) =
    (if axis (src t) = 0 then (F (src t)).finsetCells else A.gTerminal)
  rw [hFoot]

end ContinuousRectangleTilings
