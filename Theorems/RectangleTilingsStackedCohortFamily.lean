import Theorems.RectangleTilingsCompiledStackedCohort

/-! Simultaneously reserve private levels for literal physical cohorts. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Simultaneous exit selection indexed by endpoint tags. The F and G tags
of one original hole use its same periodic lengths and reflected signs.
The bound counts the original node projections once, even when both tags
are present at different cuts. -/
theorem exists_stackedPhysicalExits_for_fixed_nodes {I J : Type} [Fintype I] [Fintype J]
    (F : J → HalfOpenLatticeBox 3) (f L : J → Fin 3 → ℕ) (reverse : J → Fin 3 → Bool)
    (port : I → J) (axis : I → Fin 3) (T clearance minSpan nodeWidth bound : ℕ)
    (hT : 0 < T) (hAxis : ∀ t, axis t ≠ 2)
    (hCount : Fintype.card I ≤ bound) (hNodes : Fintype.card J ≤ bound)
    (hSize : ∀ v j, f v j ≤ openCornerReach (f v) (L v) j)
    (hWidth : ∀ v j, openCornerReach (f v) (L v) j ≤ nodeWidth)
    (hFit : ∀ t j, j ≠ axis t → 3 * T + (bound + 1) * (4 * T) + clearance ≤ f (port t) j) :
    let extra := stackedEscapeExtra T minSpan bound nodeWidth
    let node (v : J) := openCornerHull (openCornerAnchor (F v) (reverse v)) (reverse v)
      (openCornerReach (f v) (L v))
    let guard (v : J) := openCornerHull (openCornerAnchor (F v) (reverse v)) (reverse v)
      (openCornerPaddedReach (f v) (L v) extra)
    ∃ E : ∀ t, StackedPhysicalExit T minSpan extra (F (port t)) (f (port t)) (L (port t))
      (reverse (port t)) (axis t),
      (∀ j ≠ (2 : Fin 3), Function.Injective fun t => (E t).site j) ∧
      (∀ t, (E t).site (axis t) ∉ blockedCohortMeshLabels Finset.univ node T (axis t)) ∧
      ∀ t, (E t).outerLink.finsetCells ∪ (placedGridRoom T (E t).site).finsetCells ⊆ (guard (port t)).finsetCells := by
  classical
  intro extra node guard
  let blocked := blockedCohortMeshLabels Finset.univ node T
  let nativeAnchor (t : I) := openCornerAnchor (F (port t)) (reverse (port t))
  let maxSpan := minSpan + (bound * nodeWidth + bound + 1) * (4 * T)
  have hExtra : extra = maxSpan + 3 * T := rfl
  have hBlocked (j : Fin 3) : (blocked j).card ≤ bound * nodeWidth := by
    refine (blockedCohortMeshLabels_card_le Finset.univ node T nodeWidth j (fun t _ => ?_)).trans
      (by simpa only [Finset.card_univ] using Nat.mul_le_mul_right nodeWidth hNodes)
    simpa [node, openCornerHull, openCornerBox_width] using Int.ofNat_le.mpr (hWidth t j)
  have hWindow (t : I) (_ : t ∈ (Finset.univ : Finset I)) (j : Fin 3) (hj : j ≠ axis t) :
      3 * T + ((Finset.univ : Finset I).card + 1) * (4 * T) + clearance ≤ f (port t) j := by
    have h := Nat.mul_le_mul_right (4 * T) (Nat.add_le_add_right hCount 1)
    have h' := hFit t j hj
    rw [Finset.card_univ]
    omega
  obtain ⟨q, p, span, hInj, hData⟩ := exists_stackedCohortExitFamily (Finset.univ : Finset I) blocked
    nativeAnchor (reverse ∘ port) axis (fun t => openCornerReach (f (port t)) (L (port t)) (axis t))
    (f ∘ port) T clearance minSpan hT (fun t _ => hAxis t) hWindow
  have hD (t : I) := hData t (Finset.mem_univ t)
  have hSpan (t : I) : span t ≤ maxSpan := by
    have h := (hD t).2.2.1
    rw [Finset.card_univ] at h
    have hb := hBlocked (axis t)
    have hh := Nat.mul_le_mul_right (4 * T) (show (blocked (axis t)).card + Fintype.card I + 1 ≤
      bound * nodeWidth + bound + 1 by omega)
    dsimp only [maxSpan]
    omega
  let E (t : I) : StackedPhysicalExit T minSpan extra (F (port t)) (f (port t)) (L (port t))
      (reverse (port t)) (axis t) :=
    ⟨q t, p t, span t, (hD t).2.1, by rw [hExtra]; exact Nat.add_le_add_right (hSpan t) _,
      fun j hj => ((hD t).2.2.2.1 j hj).2, (hD t).2.2.2.2⟩
  refine ⟨E, fun j hj _ _ h => hInj j hj (Finset.mem_univ _) (Finset.mem_univ _) h,
    fun t => (hD t).1, ?_⟩
  intro t
  have hE := openCorner_exitLinkWithRoom_subset_guard (nativeAnchor t) (reverse (port t)) (axis t)
    (openCornerReach (f (port t)) (L (port t)) (axis t)) (q t) (f (port t)) (p t)
    T (span t) maxSpan (hSpan t) (E t).transverse (E t).profile
  exact hE.trans (openCornerExitGuard_subset_paddedHull (nativeAnchor t) (reverse (port t))
    (f (port t)) (L (port t)) (axis t) (hAxis t) T maxSpan (hSize (port t)))

/-- Put all regular combs into one literal ambient with pairwise disjoint
private levels and a common spine lane. The shelf requires only the
number of cohorts plus one rounding pitch. The first-room labels are
chosen once for the entire endpoint family. -/
theorem exists_privateCohortCombs_commonShelf {C I : Type*} [Fintype C]
    (J : C → Finset I) (n : C → ℕ) (p : I → Site 3) (T : ℕ) (hT : 0 < T)
    (work ambient : HalfOpenLatticeBox 3)
    (hCard : ∀ c, (J c).card = n c + 1)
    (hApart : Pairwise fun c d => Disjoint (J c) (J d))
    (hLabels : ∀ {c d t u}, t ∈ J c → u ∈ J d → p t 0 = p u 0 → t = u)
    (hRooms : ∀ c t, t ∈ J c → (placedGridRoom T (p t)).finsetCells ⊆ work.finsetCells)
    (hLow : ∀ j, ambient.lower j ≤ work.lower j)
    (hHigh0 : work.upper 0 + gridPitch T ≤ ambient.upper 0)
    (hHigh1 : work.upper 1 + 2 * gridPitch T ≤ ambient.upper 1)
    (hHigh2 : work.upper 2 + ((Fintype.card C : ℤ) + 1) * gridPitch T ≤ ambient.upper 2) :
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(J c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = p (order c j).val) ∧
      (∀ c, work.upper 2 ≤ (W c).level * gridPitch T) ∧
      (∀ c, ((W c).physical T hT).arena ⊆ ambient.finsetCells) ∧
      Pairwise (fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) := by
  classical
  let grid := cohortAmbientGrid T ambient
  let lo := grid.upper 2 - (Fintype.card C : ℤ)
  let hi := grid.upper 2
  let spine := grid.upper 1 - 1
  have hPos : 0 < gridPitch T := by
    have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    dsimp only [gridPitch]
    omega
  have hShelf : work.upper 2 ≤ lo * gridPitch T := by
    have hm := Int.emod_lt_of_pos (ambient.upper 2) hPos
    have he := Int.emod_add_mul_ediv (ambient.upper 2) (gridPitch T)
    change work.upper 2 ≤ (ambient.upper 2 / gridPitch T - (Fintype.card C : ℤ)) * gridPitch T
    rw [sub_mul, mul_comm (_ / _)]
    have h := hHigh2
    rw [add_mul, one_mul] at h
    omega
  have roomLower (c : C) (t : I) (ht : t ∈ J c) (j : Fin 3) :
      work.lower j ≤ p t j * gridPitch T ∧ p t j * gridPitch T < work.upper j := by
    have hm : (placedGridRoom T (p t)).lower ∈ (placedGridRoom T (p t)).finsetCells := by
      apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
      intro k
      have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
      simp only [placedGridRoom, le_refl, true_and]
      omega
    exact (work.mem_finsetCells_iff _).mp (hRooms c t ht hm) j
  have hGrid (c : C) (t : I) (ht : t ∈ J c) : p t ∈ grid.cells := by
    apply (mem_cohortAmbientGrid T hT ambient _).mpr
    intro j
    refine ⟨(hLow j).trans (roomLower c t ht j).1, ?_⟩
    rw [add_mul, one_mul]
    fin_cases j
    · have h := (roomLower c t ht 0).2
      exact (by omega : p t 0 * gridPitch T + gridPitch T ≤ ambient.upper 0)
    · have h := (roomLower c t ht 1).2
      exact (by omega : p t 1 * gridPitch T + gridPitch T ≤ ambient.upper 1)
    · have h := (roomLower c t ht 2).2
      have hh := hHigh2
      rw [add_mul, one_mul] at hh
      have hn : 0 ≤ (Fintype.card C : ℤ) * gridPitch T := by positivity
      exact (by omega : p t 2 * gridPitch T + gridPitch T ≤ ambient.upper 2)
  have hBefore (c : C) (t : I) (ht : t ∈ J c) : p t 1 < spine := by
    have hp : (p t 1 + 2) * gridPitch T ≤ ambient.upper 1 := by
      rw [add_mul]
      have h := (roomLower c t ht 1).2
      omega
    have hh := (Int.le_ediv_iff_mul_le hPos).mpr hp
    change p t 1 + 2 ≤ grid.upper 1 at hh
    dsimp only [spine]
    omega
  have hBelow (c : C) (t : I) (ht : t ∈ J c) : p t 2 < lo := by
    have h := (roomLower c t ht 2).2.trans_le hShelf
    by_contra! he
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right he hPos.le)) h
  obtain ⟨level, hInject, hLevels⟩ := exists_privateGridLevels (Finset.univ : Finset C) lo hi (by simp [lo, hi])
  choose W order hLevel hSpine hMap using fun c => exists_privateCohortComb_of_terminalSites
    (J c) (n c) (hCard c) p (fun _ ht _ hu he => hLabels ht hu he) (level c) spine
    (fun t ht => (hBelow c t ht).trans_le (hLevels c (Finset.mem_univ _)).1) (hBefore c)
  have hShelfW (c : C) : work.upper 2 ≤ (W c).level * gridPitch T := by
    rw [hLevel c]
    exact hShelf.trans (mul_le_mul_of_nonneg_right (hLevels c (Finset.mem_univ _)).1 hPos.le)
  have hTerminal (c : C) (j : Fin (n c + 1)) : (W c).roomSite (PrivateCohortComb.terminal j) ∈ grid.cells := by
    rw [hMap c j]
    exact hGrid c _ (order c j).property
  have hZ (c : C) : grid.lower 2 ≤ (W c).level ∧ (W c).level < grid.upper 2 := by
    refine ⟨?_, hLevel c ▸ (hLevels c (Finset.mem_univ _)).2⟩
    have h := (hTerminal c 0) 2
    change grid.lower 2 ≤ (W c).height 0 ∧ _ at h
    exact h.1.trans ((W c).below_level 0).le
  have hY (c : C) : grid.lower 1 ≤ (W c).spineY ∧ (W c).spineY < grid.upper 1 := by
    have h := (hTerminal c 0) 1
    have h' := (W c).before_spine 0
    change grid.lower 1 ≤ (W c).lane 0 ∧ _ at h
    have he := hSpine c
    dsimp only [spine] at he
    omega
  refine ⟨W, order, hMap, hShelfW, fun c =>
    ((W c).physical_arena_subset_enclosure T hT grid (hTerminal c) (hZ c) (hY c)).trans
      (cohortAmbientGrid_inside T hT ambient), ?_⟩
  intro c d hne
  apply (W c).physical_arena_disjoint (Z := W d) ?_ ?_ ((hSpine c).trans (hSpine d).symm) T hT
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    have hc := congrFun (hMap c k) 0
    have hd := congrFun (hMap d j) 0
    change (W c).label k = p (order c k).val 0 at hc
    change (W d).label j = p (order d j).val 0 at hd
    have he := hLabels (order c k).property (order d j).property (hc.symm.trans (hk.trans (hj.symm.trans hd)))
    exact Finset.disjoint_left.mp (hApart hne) (order c k).property (he.symm ▸ (order d j).property)
  · intro he
    have hh := (hLevel c).symm.trans (he.trans (hLevel d))
    exact hne (hInject (Finset.mem_univ _) (Finset.mem_univ _) hh)

namespace StackedPhysicalExit

variable {T minSpan extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {reverse : Fin 3 → Bool}

/-- Two different event cuts of the same physical hole can use the same
neighborhood. Their actual F and G nodes and first links remain disjoint. -/
theorem nativePieces_disjoint_for_opposite_exits
    (E : StackedPhysicalExit T minSpan extra F f L reverse 0)
    (E' : StackedPhysicalExit T minSpan extra F f L reverse 1) (hL : ∀ j, f j ≤ L j) :
    Disjoint (E.nativeNode ∪ E.outerLink.finsetCells) (E'.nativeNode ∪ E'.outerLink.finsetCells) := by
  let a := openCornerAnchor F reverse
  let hull := openCornerHull a reverse (openCornerReach f L)
  let GF := openCornerExitGuard a reverse 0 (L 0) f T E.span
  let GG := openCornerExitGuard a reverse 1 ((L 1 : ℤ) + f 1) f T E'.span
  have hF : E.outerLink.finsetCells ⊆ GF.finsetCells := by
    apply Finset.subset_union_left.trans
      (openCorner_exitLinkWithRoom_subset_guard a reverse 0 (L 0) E.offset f E.site T E.span E.span
        le_rfl E.transverse E.profile)
  have hG : E'.outerLink.finsetCells ⊆ GG.finsetCells := by
    have h := openCorner_exitLinkWithRoom_subset_guard a reverse 1 ((L 1 : ℤ) + f 1) E'.offset f E'.site
      T E'.span E'.span le_rfl E'.transverse (by simpa [openCornerReach, Nat.cast_add] using E'.profile)
    exact Finset.subset_union_left.trans (by simpa [outerLink, openCornerReach, Nat.cast_add, GG, a] using h)
  have hHullF : Disjoint hull.finsetCells GF.finsetCells :=
    (openCornerHull_horizontalSeparation_from_its_exit a reverse f L 0 (by decide) T E.span).disjoint_finsetCells
  have hHullG : Disjoint hull.finsetCells GG.finsetCells := by
    simpa [hull, GG, openCornerReach, Nat.cast_add] using
      (openCornerHull_horizontalSeparation_from_its_exit a reverse f L 1 (by decide) T E'.span).disjoint_finsetCells
  apply Finset.disjoint_union_left.mpr
  constructor
  · apply Finset.disjoint_union_right.mpr
    constructor
    · simpa [nativeNode, a] using (openCornerArenas_partitions a reverse f L hL).arenas_disjoint
    · exact hHullG.mono (E.nativeNode_in_hull hL) hG
  · apply Finset.disjoint_union_right.mpr
    exact ⟨hHullF.symm.mono hF (E'.nativeNode_in_hull hL),
      (openCorner_FGguards_disjoint a reverse f L T E.span E'.span (hL 0)).mono hF hG⟩

/-- Typed version for two tags of the same original physical hole. -/
theorem nativePieces_disjoint_for_same_port {J : Type*}
    (F : J → HalfOpenLatticeBox 3) (f L : J → Fin 3 → ℕ) (reverse : J → Fin 3 → Bool)
    {p q : J} {i j : Fin 3} (E : StackedPhysicalExit T minSpan extra (F p) (f p) (L p) (reverse p) i)
    (G : StackedPhysicalExit T minSpan extra (F q) (f q) (L q) (reverse q) j)
    (he : p = q) (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j) (hL : ∀ t, f p t ≤ L p t) :
    Disjoint (E.nativeNode ∪ E.outerLink.finsetCells) (G.nativeNode ∪ G.outerLink.finsetCells) := by
  subst q
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact E.nativePieces_disjoint_for_opposite_exits G hL
  · exact (hj rfl).elim
  · exact (G.nativePieces_disjoint_for_opposite_exits E hL).symm
  · exact (hij rfl).elim
  · exact (hj rfl).elim
  · exact (hi rfl).elim
  · exact (hi rfl).elim
  · exact (hi rfl).elim

end StackedPhysicalExit

/-- A foreign comb misses a terminal neighborhood even when their physical
footprints have overlapping projections. The node is rejected by the safe
normal lane. A native link is rejected by the same test or its unique
transverse lane. The whole neighborhood must lie below the comb's shelf. -/
theorem PrivateCohortComb.physical_disjoint_foreign_nativePieces {n : ℕ} (W : PrivateCohortComb n)
    {T minSpan extra : ℕ} (hT : 0 < T) {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {reverse : Fin 3 → Bool} {axis : Fin 3}
    (E : StackedPhysicalExit T minSpan extra F f L reverse axis)
    (normal : Fin (n + 1) → Fin 3) (banned : Fin 3 → Finset ℤ)
    (hHorizontal : ∀ k, normal k ≠ 2)
    (hSafe : ∀ k, W.roomSite (PrivateCohortComb.terminal k) (normal k) ∉ banned (normal k))
    (hDistinct : ∀ k j, j ≠ 2 → E.site j ≠ W.roomSite (PrivateCohortComb.terminal k) j)
    (hBelow : ∀ u ∈ E.nativeNode ∪ E.outerLink.finsetCells, u 2 < W.level * gridPitch T)
    (hNode : ∀ u ∈ E.nativeNode, ∀ j ≠ (2 : Fin 3), u j / gridPitch T ∈ banned j)
    (hLink : ∀ u ∈ E.outerLink.finsetCells, ∀ j ≠ (2 : Fin 3), j ≠ axis → u j / gridPitch T ∈ banned j) :
    Disjoint (W.physical T hT).arena (E.nativeNode ∪ E.outerLink.finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro u hReg hLoc
  obtain ⟨k, hk⟩ := W.physical_below_level_in_exactColumn T hT hReg (hBelow u hLoc)
  have hEq (j : Fin 3) (hj : j ≠ 2) :
      u j / gridPitch T = W.roomSite (PrivateCohortComb.terminal k) j :=
    gridRoom_interval_ediv T hT _ j _ (hk j hj)
  rcases Finset.mem_union.mp hLoc with hN | hL
  · apply hSafe k
    rw [← hEq (normal k) (hHorizontal k)]
    exact hNode u hN (normal k) (hHorizontal k)
  · by_cases hn : normal k = axis
    · let j : Fin 3 := if axis = 0 then 1 else 0
      have hj : j ≠ 2 := by dsimp [j]; split <;> decide
      have ha : j ≠ axis := by
        dsimp [j]
        split
        · rename_i h
          rw [h]
          decide
        · rename_i h
          exact Ne.symm h
      obtain ⟨hl, hh, _, _⟩ := E.profile.transverse j ha
      have hw := (E.outerLink.mem_finsetCells_iff u).mp hL j
      have he : u j / gridPitch T = E.site j := by
        apply gridRoom_interval_ediv T hT _ j _
        change (placedGridRoom T E.site).lower j ≤ u j ∧ u j < (placedGridRoom T E.site).upper j
        rw [hl, hh]
        exact hw
      exact hDistinct k j hj (he.symm.trans (hEq j hj))
    · apply hSafe k
      rw [← hEq (normal k) (hHorizontal k)]
      exact hLink u hL (normal k) (hHorizontal k) hn

/-- Combine already constructed local protected charts. This formulation
expresses exactly the three families of required physical clearances. -/
theorem ProtectedCohortExterior.disjoint_of_regular_and_localPieces
    {V E I V' E' I' : Type} [Fintype V] [Fintype E] [Fintype I]
    [Fintype V'] [Fintype E'] [Fintype I']
    {g h : ℤ} {L : ProtectedNetworkLayout V E g} {L' : ProtectedNetworkLayout V' E' h}
    {B : I → CohortTerminalBranch L} {B' : I' → CohortTerminalBranch L'}
    (X : ProtectedCohortExterior L B) (Y : ProtectedCohortExterior L' B')
    (hReg : Disjoint L.arena L'.arena)
    (hLeft : ∀ t : I', Disjoint L.arena ((B' t).outerNode ∪ (B' t).outerLink.finsetCells))
    (hRight : ∀ t : I, Disjoint ((B t).outerNode ∪ (B t).outerLink.finsetCells) L'.arena)
    (hLocal : ∀ t : I, ∀ u : I', Disjoint ((B t).outerNode ∪ (B t).outerLink.finsetCells)
      ((B' u).outerNode ∪ (B' u).outerLink.finsetCells)) :
    Disjoint X.arena Y.arena := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hv
  rcases s with _ | (s | s) <;> rcases t with _ | (t | t)
  · exact Finset.disjoint_left.mp hReg hs ht
  · exact Finset.disjoint_left.mp (hLeft t) hs (Finset.mem_union_left _ ht)
  · exact Finset.disjoint_left.mp (hLeft t) hs (Finset.mem_union_right _ ht)
  · exact Finset.disjoint_left.mp (hRight s) (Finset.mem_union_left _ hs) ht
  · exact Finset.disjoint_left.mp (hLocal s t) (Finset.mem_union_left _ hs) (Finset.mem_union_left _ ht)
  · exact Finset.disjoint_left.mp (hLocal s t) (Finset.mem_union_left _ hs) (Finset.mem_union_right _ ht)
  · exact Finset.disjoint_left.mp (hRight s) (Finset.mem_union_right _ hs) ht
  · exact Finset.disjoint_left.mp (hLocal s t) (Finset.mem_union_right _ hs) (Finset.mem_union_left _ ht)
  · exact Finset.disjoint_left.mp (hLocal s t) (Finset.mem_union_right _ hs) (Finset.mem_union_right _ ht)

/-- Shared escape labels and a common shelf give pairwise-disjoint actual
protected cohort arenas. Local F/G identities and period certificates
remain available for each independent literal-height converter. -/
theorem exists_stackedCohortCharts_of_tagged_exits {C I J : Type} [Fintype C] [Fintype J]
    (groups : C → Finset I) (n : C → ℕ) (port : I → J) (axis : I → Fin 3)
    (F : J → HalfOpenLatticeBox 3) (f L : J → Fin 3 → ℕ) (reverse : J → Fin 3 → Bool)
    (T minSpan extra : ℕ) (hT : 0 < T) (hSpan : T ≤ minSpan)
    (E : ∀ t, StackedPhysicalExit T minSpan extra (F (port t)) (f (port t)) (L (port t))
      (reverse (port t)) (axis t))
    (work ambient : HalfOpenLatticeBox 3)
    (hCard : ∀ c, (groups c).card = n c + 1)
    (hGroupApart : Pairwise fun c d => Disjoint (groups c) (groups d))
    (hAxis : ∀ t, axis t ≠ 2)
    (hDistinct : ∀ j ≠ (2 : Fin 3), Function.Injective fun t => (E t).site j)
    (hSize : ∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ))
    (hFat : ∀ v j, 3 * T ≤ f v j) (hL : ∀ v j, f v j + T ≤ L v j)
    (hLow : ∀ j, ambient.lower j ≤ work.lower j)
    (hHigh0 : work.upper 0 + gridPitch T ≤ ambient.upper 0)
    (hHigh1 : work.upper 1 + 2 * gridPitch T ≤ ambient.upper 1)
    (hHigh2 : work.upper 2 + ((Fintype.card C : ℤ) + 1) * gridPitch T ≤ ambient.upper 2) :
    let node (v : J) := openCornerHull (openCornerAnchor (F v) (reverse v)) (reverse v) (openCornerReach (f v) (L v))
    let guard (v : J) := openCornerHull (openCornerAnchor (F v) (reverse v)) (reverse v)
      (openCornerPaddedReach (f v) (L v) extra)
    (∀ t, (E t).site (axis t) ∉ blockedCohortMeshLabels Finset.univ node T (axis t)) →
    (∀ v, (guard v).IsNestedIn work) →
    (∀ t, (E t).outerLink.finsetCells ∪ (placedGridRoom T (E t).site).finsetCells ⊆ (guard (port t)).finsetCells) →
    (Pairwise fun v w => Disjoint (guard v).finsetCells (guard w).finsetCells) →
    (∀ c, (groups c : Set I).InjOn port) →
    (∀ t u, t ≠ u → port t = port u → axis t ≠ axis u) →
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(groups c)),
      let src (c : C) (t : Fin (n c + 1)) := (order c t).val
      let Lyt (c : C) := (W c).physicalWithEntrances T hT (axis ∘ src c) (fun t => reverse (port (src c t)) (axis (src c t)))
      ∃ (B : ∀ c, Fin (n c + 1) → CohortTerminalBranch (Lyt c))
        (X : ∀ c, ProtectedCohortExterior (Lyt c) (B c)),
        (∀ c, (X c).arena ⊆ ambient.finsetCells) ∧ Pairwise (fun c d => Disjoint (X c).arena (X d).arena) ∧
        (∀ c t, Nonempty (CohortInputBoxChart T (B c t).input (B c t).window)) ∧
        (∀ c t, (B c t).input = (E (src c t)).nativeInput) ∧
        (∀ c v, (∀ t ∈ groups c, port t = v → axis t ≠ 0) → Disjoint (X c).arena (F v).finsetCells) ∧
        ∀ (M : ℕ+), (M : ℕ) ∣ T → (∀ v j, (M : ℕ) ∣ L v j) → ∀ c,
          finiteRegionCharge (ProjectedArray.periodPalette M) (X c).arena = 0 ∧
          ∀ lower : ℕ, lower ≤ T → Nonempty (CohortCoreCover M lower (X c).lowerCore) := by
  classical
  intro node guard hSafe hGuard hFirst hApart hInjPort hMate
  have hp : 0 < gridPitch T := by
    have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    dsimp only [gridPitch]
    omega
  have hRoom (c : C) (t : I) (_ : t ∈ groups c) :
      (placedGridRoom T (E t).site).finsetCells ⊆ work.finsetCells :=
    Finset.subset_union_right.trans ((hFirst t).trans (hGuard (port t)).finsetCells_subset)
  obtain ⟨W, order, hMatch, hShelf, hRegular, hRegularDisj⟩ :=
    exists_privateCohortCombs_commonShelf groups n (fun t => (E t).site) T hT work ambient hCard
      hGroupApart (fun _ _ he => hDistinct 0 (by decide) he) hRoom hLow hHigh0 hHigh1 hHigh2
  let src (c : C) (t : Fin (n c + 1)) := (order c t).val
  let Lyt (c : C) := (W c).physicalWithEntrances T hT (axis ∘ src c)
    (fun t => reverse (port (src c t)) (axis (src c t)))
  have hHigh (j : Fin 3) : work.upper j ≤ ambient.upper j := by
    fin_cases j
    · exact le_trans (le_add_of_nonneg_right hp.le) hHigh0
    · exact le_trans (le_add_of_nonneg_right (by positivity)) hHigh1
    · exact le_trans (le_add_of_nonneg_right (by positivity)) hHigh2
  have hN (v : J) : (guard v).IsNestedIn ambient :=
    fun j => ⟨(hLow j).trans (hGuard v j).1, (hGuard v j).2.1, (hGuard v j).2.2.trans (hHigh j)⟩
  have hSrc (c : C) : Function.Injective (src c) := fun _ _ he => (order c).injective (Subtype.ext he)
  have hPort (c : C) : Function.Injective (port ∘ src c) := fun t u he =>
    hSrc c (hInjPort c (order c t).property (order c u).property he)
  have hLen (v) (j : Fin 3) : f v j ≤ L v j := (Nat.le_add_right _ _).trans (hL v j)
  have hFootNode (v : J) : (F v).finsetCells ⊆ (node v).finsetCells := by
    let a := openCornerAnchor (F v) (reverse v)
    let A := openCornerArenas a (reverse v) (f v) (L v)
    have hFoot : A.footprint = F v := openCornerArenas_recovers_footprint _ _ _ _ (hSize v)
    have hPart := openCornerArenas_partitions a (reverse v) (f v) (L v) (hLen v)
    have h := (openCornerArenas_hull_cover a (reverse v) (f v) (L v) (hLen v)).2.1
    rw [← hFoot]
    rw [← hPart.fArena_split] at h
    exact Finset.subset_union_left.trans h
  have hNodeGuard (v : J) : (node v).finsetCells ⊆ (guard v).finsetCells := by
    intro u hu
    simp only [node, guard, openCornerHull, mem_openCornerBox] at hu ⊢
    intro j
    have h : openCornerReach (f v) (L v) j ≤ openCornerPaddedReach (f v) (L v) extra j :=
      Nat.le_add_right _ _
    exact ⟨(hu j).1, (hu j).2.trans_le (Int.ofNat_le.mpr h)⟩
  have hNodeLink (t : I) :
      (E t).nativeNode ∪ (E t).outerLink.finsetCells ⊆ (guard (port t)).finsetCells := by
    exact Finset.union_subset (((E t).nativeNode_in_hull (hLen (port t))).trans (hNodeGuard (port t)))
      (Finset.subset_union_left.trans (hFirst t))
  have hBlock (c : C) (j : Fin 3) :
      blockedCohortMeshLabels Finset.univ (node ∘ port ∘ src c) T j ⊆
        blockedCohortMeshLabels Finset.univ node T j := by
    intro z hz
    obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨port (src c t), Finset.mem_univ _, h⟩
  have hBuild (c : C) :
      ∃ (branch : Fin (n c + 1) → CohortTerminalBranch (Lyt c))
        (X : ProtectedCohortExterior (Lyt c) branch),
        X.arena ⊆ ambient.finsetCells ∧
        (∀ t, Nonempty (CohortInputBoxChart T (branch t).input (branch t).window)) ∧
        (∀ M : ℕ+, (M : ℕ) ∣ T → (∀ v j, (M : ℕ) ∣ L v j) →
          finiteRegionCharge (ProjectedArray.periodPalette M) X.arena = 0 ∧
          ∀ lower : ℕ, lower ≤ T → Nonempty (CohortCoreCover M lower X.lowerCore)) ∧
        (∀ t, (branch t).outerNode = (E (src c t)).nativeNode ∧ (branch t).outerLink = (E (src c t)).outerLink ∧
          (branch t).input = (E (src c t)).nativeInput) := by
    obtain ⟨B, X, hA, hChart, hP, hExact⟩ := (W c).exists_stackedPhysicalChart T minSpan extra hT hSpan ambient
      (F ∘ port ∘ src c) (f ∘ port ∘ src c) (L ∘ port ∘ src c) (reverse ∘ port ∘ src c) (axis ∘ src c)
      (fun t => E (src c t)) (fun t => hAxis (src c t)) (fun t => hSize (port (src c t)))
      (fun t => hFat (port (src c t))) (fun t => hL (port (src c t))) (hMatch c)
      (fun j hj _ _ he => hSrc c (hDistinct j hj he))
      (fun t ht => hSafe (src c t) (hBlock c (axis (src c t)) ht))
      (fun t => (hGuard (port (src c t)) 2).2.2.trans (hShelf c))
      (fun t => hN (port (src c t))) (fun t => Finset.subset_union_left.trans (hFirst (src c t)))
      (fun t u h => hApart (fun he => h (hPort c he))) (hRegular c)
    exact ⟨B, X, hA, hChart, fun M hMT horig => hP M hMT (fun t => horig (port (src c t))), hExact⟩
  choose B X hArena hChart hPeriod hExact using hBuild
  have hForeign (c d : C) (hne : c ≠ d) (t : Fin (n d + 1)) :
      Disjoint (Lyt c).arena ((B d t).outerNode ∪ (B d t).outerLink.finsetCells) := by
    rw [(hExact d t).1, (hExact d t).2.1]
    let a := src d t
    change Disjoint ((W c).physical T hT).arena ((E a).nativeNode ∪ (E a).outerLink.finsetCells)
    refine (W c).physical_disjoint_foreign_nativePieces hT (E a) (axis ∘ src c)
      (blockedCohortMeshLabels Finset.univ node T) (fun t => hAxis (src c t))
      (fun t => by rw [hMatch c t]; exact hSafe (src c t)) ?_ ?_ ?_ ?_
    · intro k j hj he
      have hMatch' := congrFun (hMatch c k) j
      have hh := hDistinct j hj (he.trans hMatch')
      exact Finset.disjoint_left.mp (hGroupApart hne) (order c k).property
        (hh ▸ (order d t).property)
    · intro u hu
      exact (((guard (port a)).mem_finsetCells_iff u).mp (hNodeLink a hu) 2).2.trans_le
        ((hGuard (port a) 2).2.2.trans (hShelf c))
    · intro u hu j _
      exact mem_blockedCohortMeshLabels_of_interval (Finset.mem_univ (port a))
        (((node (port a)).mem_finsetCells_iff u).mp ((E a).nativeNode_in_hull (hLen (port a)) hu) j)
    · intro u hu j _ hj
      have h := (E a).nativeLink_tangent_neighbours (hSize (port a)) hu j hj
      have hfg : (f (port a) j : ℤ) ≤ openCornerReach (f (port a)) (L (port a)) j := by
        have hNat (k : Fin 3) : f (port a) k ≤ L (port a) k := hLen (port a) k
        fin_cases j
        · simpa [openCornerReach] using Int.ofNat_le.mpr (hNat 0)
        · simp [openCornerReach]
        · simpa [openCornerReach] using Int.ofNat_le.mpr (hNat 2)
      have hF := hSize (port a) j
      apply mem_blockedCohortMeshLabels_of_interval (Finset.mem_univ (port a))
      change (node (port a)).lower j ≤ u j ∧ u j < (node (port a)).upper j
      cases hs : reverse (port a) j <;>
        simp [node, openCornerHull, openCornerAnchor, openCornerBox, hs] <;> omega
  refine ⟨W, order, B, X, hArena, ?_, hChart, fun c t => (hExact c t).2.2, ?_, ?_⟩
  · intro c d hne
    apply (X c).disjoint_of_regular_and_localPieces (X d) (hRegularDisj hne)
      (hForeign c d hne) (fun t => (hForeign d c hne.symm t).symm)
    intro t u
    rw [(hExact c t).1, (hExact c t).2.1, (hExact d u).1, (hExact d u).2.1]
    by_cases he : port (src c t) = port (src d u)
    · have hTag : src c t ≠ src d u := by
        intro h
        change (order c t).val = (order d u).val at h
        exact Finset.disjoint_left.mp (hGroupApart hne) (order c t).property (h.symm ▸ (order d u).property)
      exact StackedPhysicalExit.nativePieces_disjoint_for_same_port F f L reverse (E (src c t)) (E (src d u)) he
        (hAxis (src c t)) (hAxis (src d u)) (hMate _ _ hTag he) (hLen _)
    · exact (hApart he).mono (hNodeLink _) (hNodeLink _)
  · intro c v hNoF
    have hReg : Disjoint (Lyt c).arena (F v).finsetCells := by
      apply Finset.disjoint_left.mpr
      intro u hu hv
      have hB := ((guard v).mem_finsetCells_iff u).mp (hNodeGuard v (hFootNode v hv)) 2
      obtain ⟨k, hk⟩ := (W c).physical_below_level_in_exactColumn T hT hu
        (hB.2.trans_le ((hGuard v 2).2.2.trans (hShelf c)))
      let j := axis (src c k)
      have eq := gridRoom_interval_ediv T hT _ j (u j) (hk j (hAxis (src c k)))
      apply hSafe (src c k)
      rw [← congrFun (hMatch c k) j, ← eq]
      exact mem_blockedCohortMeshLabels_of_interval (Finset.mem_univ v)
        (((node v).mem_finsetCells_iff u).mp (hFootNode v hv) j)
    have hEach (t : Fin (n c + 1)) :
        Disjoint ((B c t).outerNode ∪ (B c t).outerLink.finsetCells) (F v).finsetCells := by
      rw [(hExact c t).1, (hExact c t).2.1]
      let a := src c t
      by_cases he : port a = v
      · subst v
        have hn0 := hNoF a (order c t).property rfl
        let A := openCornerArenas (openCornerAnchor (F (port a)) (reverse (port a)))
          (reverse (port a)) (f (port a)) (L (port a))
        have hPart : A.Partitions := openCornerArenas_partitions _ _ _ _ (hLen (port a))
        have hFoot : A.footprint = F (port a) := openCornerArenas_recovers_footprint _ _ _ _ (hSize _)
        have hNode : Disjoint (E a).nativeNode (F (port a)).finsetCells := by
          change Disjoint (if axis a = 0 then A.fArena.finsetCells else A.gArena) (F (port a)).finsetCells
          rw [if_neg hn0, ← hFoot]
          have h := hPart.arenas_disjoint.symm
          rw [← hPart.fArena_split] at h
          exact h.mono_right Finset.subset_union_left
        have hSep := (openCornerHull_horizontalSeparation_from_its_exit
          (openCornerAnchor (F (port a)) (reverse (port a))) (reverse (port a)) (f (port a)) (L (port a))
          (axis a) (hAxis a) T (E a).span).disjoint_finsetCells
        have hExt := openCorner_exitLinkWithRoom_subset_guard (openCornerAnchor (F (port a)) (reverse (port a)))
          (reverse (port a)) (axis a) (openCornerReach (f (port a)) (L (port a)) (axis a))
          (E a).offset (f (port a)) (E a).site T (E a).span (E a).span le_rfl (E a).transverse (E a).profile
        exact Finset.disjoint_union_left.mpr ⟨hNode, hSep.symm.mono
          (Finset.subset_union_left.trans hExt) (hFootNode (port a))⟩
      · exact (hApart he).mono (hNodeLink a) ((hFootNode v).trans (hNodeGuard v))
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨q, _, hU⟩ := Finset.mem_biUnion.mp hu
    rcases q with _ | (t | t)
    · exact Finset.disjoint_left.mp hReg hU hv
    · exact Finset.disjoint_left.mp (hEach t) (Finset.mem_union_left _ hU) hv
    · exact Finset.disjoint_left.mp (hEach t) (Finset.mem_union_right _ hU) hv
  · exact fun M hMT hLM c => hPeriod c M hMT hLM

/-- Simultaneous protected cohort arenas for a finite family of raw physical
footprints and their exact start/end tags. Different original holes may
be separated along any axis. The only common reserved area is the stated
positive-end work shelf. -/
theorem exists_stackedCohortFamily_from_physical_footprints {C I J : Type}
    [Fintype C] [Fintype I] [Fintype J] (M : ℕ+)
    (groups : C → Finset I) (n : C → ℕ) (port : I → J) (axis : I → Fin 3)
    (F : J → HalfOpenLatticeBox 3) (f : J → Fin 3 → ℕ)
    (T clearance minSpan width bound : ℕ) (hT : 0 < T) (hSpan : T ≤ minSpan)
    (work ambient : HalfOpenLatticeBox 3)
    (hCard : ∀ c, (groups c).card = n c + 1)
    (hApart : Pairwise fun c d => Disjoint (groups c) (groups d))
    (hCount : Fintype.card I ≤ bound) (hNodes : Fintype.card J ≤ bound)
    (hAxis : ∀ t, axis t ≠ 2) (hInj : ∀ c, (groups c : Set I).InjOn port)
    (hMate : ∀ t u, t ≠ u → port t = port u → axis t ≠ axis u)
    (hSize : ∀ v j, (F v).upper j - (F v).lower j = (f v j : ℤ))
    (hWidth : ∀ v j, f v j ≤ width) (hIn : ∀ v, (F v).IsNestedIn work)
    (hAperture : ∀ v j, 3 * T + (bound + 1) * (4 * T) + clearance ≤ f v j)
    (hLow : ∀ j, ambient.lower j ≤ work.lower j)
    (hHigh0 : work.upper 0 + gridPitch T ≤ ambient.upper 0)
    (hHigh1 : work.upper 1 + 2 * gridPitch T ≤ ambient.upper 1)
    (hHigh2 : work.upper 2 + ((Fintype.card C : ℤ) + 1) * gridPitch T ≤ ambient.upper 2) :
    let nativeBound := 2 * width + T + (M : ℕ)
    let extra := stackedEscapeExtra T minSpan bound nativeBound
    let budget := nativeBound + extra
    (∀ j, ((2 * budget : ℕ) : ℤ) ≤ work.upper j - work.lower j) →
    (Pairwise fun v w => ∃ j : Fin 3, (F v).upper j + 2 * (budget : ℤ) ≤ (F w).lower j ∨
      (F w).upper j + 2 * (budget : ℤ) ≤ (F v).lower j) →
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(groups c))
      (L : J → Fin 3 → ℕ) (reverse : J → Fin 3 → Bool),
      let src (c : C) (t : Fin (n c + 1)) := (order c t).val
      let Lyt (c : C) := (W c).physicalWithEntrances T hT (axis ∘ src c)
        (fun t => reverse (port (src c t)) (axis (src c t)))
      ∃ (B : ∀ c, Fin (n c + 1) → CohortTerminalBranch (Lyt c))
        (X : ∀ c, ProtectedCohortExterior (Lyt c) (B c)),
        (∀ c, (X c).arena ⊆ ambient.finsetCells) ∧ Pairwise (fun c d => Disjoint (X c).arena (X d).arena) ∧
        (∀ c t, Nonempty (CohortInputBoxChart T (B c t).input (B c t).window)) ∧
        (∀ v j, (M : ℕ) ∣ L v j ∧ f v j + T ≤ L v j) ∧
        (∀ c t, (B c t).input = if axis (src c t) = 0 then (F (port (src c t))).finsetCells
          else (openCornerArenas (openCornerAnchor (F (port (src c t))) (reverse (port (src c t))))
            (reverse (port (src c t))) (f (port (src c t))) (L (port (src c t)))).gTerminal) ∧
        (∀ c v, (∀ t ∈ groups c, port t = v → axis t ≠ 0) → Disjoint (X c).arena (F v).finsetCells) ∧
        ((M : ℕ) ∣ T → ∀ c, finiteRegionCharge (ProjectedArray.periodPalette M) (X c).arena = 0 ∧
          ∀ lower : ℕ, lower ≤ T → Nonempty (CohortCoreCover M lower (X c).lowerCore)) ∧
        let carrier (v : J) := (openCornerArenas (openCornerAnchor (F v) (reverse v)) (reverse v) (f v) (L v)).carrier
        (∀ v, (carrier v).finsetCells ⊆ work.finsetCells) ∧
          Pairwise (fun v w => Disjoint (carrier v).finsetCells (carrier w).finsetCells) := by
  classical
  intro nativeBound extra budget hRoom hGap
  obtain ⟨L, reverse, hLen, hGuard, _, _, _, _, _, _⟩ :=
    exists_stackedPhysicalExits_in_ambient M work F f (fun _ => 0) T clearance minSpan width bound
      hT (fun _ => (by decide : (0 : Fin 3) ≠ 2)) hNodes hIn hSize hWidth
      (fun v j _ => hAperture v j) hRoom
  have hNativeLo (v) (j : Fin 3) : f v j ≤ openCornerReach (f v) (L v) j := by
    have hlo (k : Fin 3) : f v k ≤ L v k := (Nat.le_add_right _ _).trans (hLen v k).2.1
    fin_cases j
    · simpa [openCornerReach] using hlo 0
    · simp [openCornerReach]
    · simpa [openCornerReach] using hlo 2
  have hNativeHi (v) (j : Fin 3) : openCornerReach (f v) (L v) j ≤ nativeBound := by
    have hHi (k : Fin 3) : L v k ≤ width + T + (M : ℕ) := by
      have hx := (hLen v k).2.2
      have hy := hWidth v k
      omega
    have hw := hWidth v 1
    dsimp only [nativeBound]
    fin_cases j
    · have h := hHi 0
      simp [openCornerReach]
      omega
    · have h := hHi 1
      simp [openCornerReach]
      omega
    · have h := hHi 2
      simp [openCornerReach]
      omega
  have hBudget (v) (j : Fin 3) : openCornerPaddedReach (f v) (L v) extra j ≤ f v j + budget := by
    have h := hNativeHi v j
    unfold openCornerPaddedReach
    dsimp only [budget]
    split <;> omega
  have hGuardDisj (v w : J) (h : v ≠ w) :=
    stackedPaddedGuards_disjoint_of_physical_gap (F v) (F w) (reverse v) (reverse w) (f v) (L v) (f w) (L w)
      extra budget (hSize v) (hSize w) (hBudget v) (hBudget w) (hGap h)
  obtain ⟨E, hDistinct, hSafe, hFirst⟩ := exists_stackedPhysicalExits_for_fixed_nodes F f L reverse port axis
    T clearance minSpan nativeBound bound hT hAxis hCount hNodes hNativeLo hNativeHi (fun t j _ => hAperture (port t) j)
  obtain ⟨W, order, B, X, hArena, hArenaDisj, hChart, hInput, hPark, hPeriod⟩ :=
    exists_stackedCohortCharts_of_tagged_exits groups n port axis F f L reverse T minSpan extra hT hSpan E work ambient
      hCard hApart hAxis hDistinct hSize (fun v j => by have h := hAperture v j; omega)
      (fun v j => (hLen v j).2.1) hLow hHigh0 hHigh1 hHigh2 hSafe hGuard hFirst hGuardDisj hInj hMate
  refine ⟨W, order, L, reverse, B, X, hArena, hArenaDisj, hChart, fun v j => ⟨(hLen v j).1, (hLen v j).2.1⟩,
    ?_, hPark, (fun hMT => hPeriod M hMT (fun v j => (hLen v j).1)), ?_⟩
  · intro c t
    let k := (order c t).val
    let A := openCornerArenas (openCornerAnchor (F (port k)) (reverse (port k))) (reverse (port k))
      (f (port k)) (L (port k))
    have hFoot : A.footprint = F (port k) := openCornerArenas_recovers_footprint _ _ _ _ (hSize _)
    have hin : (B c t).input = if axis k = 0 then A.footprint.finsetCells else A.gTerminal := hInput c t
    rw [hFoot] at hin
    exact hin
  · intro carrier
    let guard (v : J) := openCornerHull (openCornerAnchor (F v) (reverse v)) (reverse v)
      (openCornerPaddedReach (f v) (L v) extra)
    have hFit (v : J) : (carrier v).finsetCells ⊆ (guard v).finsetCells := by
      let a := openCornerAnchor (F v) (reverse v)
      have hN := (openCornerArenas_hull_cover a (reverse v) (f v) (L v)
        (fun j => (Nat.le_add_right _ _).trans (hLen v j).2.1)).1
      intro u hu
      have h := hN hu
      rw [openCornerHull, mem_openCornerBox] at h
      change u ∈ (openCornerHull a (reverse v) (openCornerPaddedReach (f v) (L v) extra)).finsetCells
      rw [openCornerHull, mem_openCornerBox]
      intro j
      have hWidth : openCornerReach (f v) (L v) j ≤ openCornerPaddedReach (f v) (L v) extra j :=
        Nat.le_add_right _ _
      exact ⟨(h j).1, (h j).2.trans_le (Int.ofNat_le.mpr hWidth)⟩
    exact ⟨fun v => (hFit v).trans (hGuard v).finsetCells_subset,
      fun v w h => (hGuardDisj v w h).mono (hFit v) (hFit w)⟩

end ContinuousRectangleTilings
