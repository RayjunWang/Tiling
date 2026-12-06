import Theorems.RectangleTilingsCohortPhysicalCertificates

/-! Literal clearances for assembling physical F/G terminals and a protected comb. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

namespace HalfOpenLatticeBox

/-- Horizontal projections are disjoint along one actual horizontal axis. -/
def HorizontallySeparated (A B : HalfOpenLatticeBox 3) : Prop :=
  ∃ j : Fin 3, j ≠ 2 ∧ (A.upper j ≤ B.lower j ∨ B.upper j ≤ A.lower j)

theorem HorizontallySeparated.disjoint_finsetCells {A B : HalfOpenLatticeBox 3}
    (h : A.HorizontallySeparated B) : Disjoint A.finsetCells B.finsetCells := by
  obtain ⟨j, _, h⟩ := h
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have hA := (A.mem_finsetCells_iff u).mp hu j
  have hB := (B.mem_finsetCells_iff u).mp hv j
  rcases h with h | h <;> omega

end HalfOpenLatticeBox

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

/-- The horizontal cross-section of the actual reserved terminal column.
It has width three mesh units, even though the indexing pitch is four. -/
def TerminalColumn (T : ℕ) (j : Fin (n + 1)) (u : Site 3) : Prop :=
  ∀ t : Fin 3, t ≠ 2 →
    (placedGridRoom T (W.roomSite (terminal j))).lower t ≤ u t ∧
      u t < (placedGridRoom T (W.roomSite (terminal j))).upper t

private theorem terminalColumn_mem_room_at_lowerHeight (T : ℕ) (hT : 0 < T)
    {j : Fin (n + 1)} {u : Site 3} (hu : W.TerminalColumn T j u) :
    Function.update u 2 ((placedGridRoom T (W.roomSite (terminal j))).lower 2) ∈
      (placedGridRoom T (W.roomSite (terminal j))).finsetCells := by
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
  intro t
  by_cases he : t = 2
  · subst t
    have ht : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    simp only [Function.update_self, le_refl, true_and, placedGridRoom]
    omega
  · simpa only [Function.update_of_ne he] using hu t he

/-- The exact physical column, with no enlargement to the unused mesh
strip, accounts for every comb cell below its private routing plane. -/
theorem physical_below_level_in_exactColumn (T : ℕ) (hT : 0 < T) {u : Site 3}
    (hu : u ∈ (W.physical T hT).arena) (hBelow : u 2 < W.level * gridPitch T) :
    ∃ j, W.TerminalColumn T j u := by
  let K := W.skeleton
  have hp : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
  obtain ⟨p, _, hbox⟩ := Finset.mem_biUnion.mp hu
  have hmem := (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hbox
  cases p with
  | inl room =>
    change ∀ t, (placedGridRoom T (W.roomSite room)).lower t ≤ u t ∧ _ at hmem
    rcases room with j | j | j
    · exact ⟨j, fun t _ => hmem t⟩
    · have hz := (hmem 2).1
      change W.level * gridPitch T ≤ u 2 at hz
      omega
    · have hz := (hmem 2).1
      change W.level * gridPitch T ≤ u 2 at hz
      omega
  | inr link =>
    change ∀ t, (K.placedLink T link).lower t ≤ u t ∧ u t < (K.placedLink T link).upper t at hmem
    rcases link with j | j | j
    · refine ⟨j, fun t ht => ?_⟩
      have h := hmem t
      simpa [K, placedLink, HalfOpenLatticeBox.axisSlab, ht, PrivateCohortComb.skeleton,
        linkLow, linkAxis, placedRoom] using h
    · have hz := (hmem 2).1
      change W.level * gridPitch T ≤ u 2 at hz
      omega
    · have hz := (hmem 2).1
      change W.level * gridPitch T ≤ u 2 at hz
      omega

theorem placed_exitLink_misses_owned_column (T : ℕ) {j : Fin (n + 1)}
    {outer core : HalfOpenLatticeBox 3} {axis : Fin 3} {side : Bool}
    (hAxis : axis ≠ 2)
    (hProf : CorridorRoomProfile outer core (placedGridRoom T (W.roomSite (terminal j)))
      (placedGridCore T (W.roomSite (terminal j))) axis side)
    {u : Site 3} (hu : u ∈ outer.finsetCells) :
    ¬ W.TerminalColumn T j u := by
  intro hcol
  have h := (outer.mem_finsetCells_iff u).mp hu axis
  have hc := hcol axis hAxis
  have he := hProf.end_face
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte] at he <;> omega

/-- A protected chart follows from literal terminal footprints and below-plane
clearances. The owned exit needs no artificially enlarged column clearance:
its end-face equality handles that column exactly. -/
def protectedChart_of_terminalClearances (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    (branch : Fin (n + 1) → CohortTerminalBranch (W.physicalWithEntrances T hT axis side))
    (hTerm : ∀ j, (branch j).room = terminal j)
    (hAxis : ∀ j, (branch j).axis ≠ 2)
    (hNodeBelow : ∀ j u, u ∈ (branch j).outerNode → u 2 < W.level * gridPitch T)
    (hLinkBelow : ∀ j u, u ∈ (branch j).outerLink.finsetCells → u 2 < W.level * gridPitch T)
    (hNodeClear : ∀ j k u, u ∈ (branch j).outerNode → ¬ W.TerminalColumn T k u)
    (hLinkClear : ∀ j k, j ≠ k → ∀ u ∈ (branch j).outerLink.finsetCells, ¬ W.TerminalColumn T k u)
    (hNodes : Pairwise fun j k => Disjoint (branch j).outerNode (branch k).outerNode)
    (hLinks : Pairwise fun j k => Disjoint (branch j).outerLink.finsetCells (branch k).outerLink.finsetCells)
    (hMixed : ∀ j k, Disjoint (branch j).outerNode (branch k).outerLink.finsetCells) :
    ProtectedCohortExterior (W.physicalWithEntrances T hT axis side) branch where
  outerDisjoint := by
    have nodeReg (j : Fin (n + 1)) : Disjoint (W.physicalWithEntrances T hT axis side).arena
        (branch j).outerNode := by
      apply Finset.disjoint_left.mpr
      intro u hR hN
      obtain ⟨k, hk⟩ := W.physical_below_level_in_exactColumn T hT hR (hNodeBelow j u hN)
      exact hNodeClear j k u hN hk
    have linkReg (j : Fin (n + 1)) : Disjoint (W.physicalWithEntrances T hT axis side).arena
        (branch j).outerLink.finsetCells := by
      apply Finset.disjoint_left.mpr
      intro u hR hL
      obtain ⟨k, hk⟩ := W.physical_below_level_in_exactColumn T hT hR (hLinkBelow j u hL)
      by_cases h : j = k
      · subst k
        have hp := (branch j).roomAttach
        rw [hTerm j] at hp
        exact W.placed_exitLink_misses_owned_column T (hAxis j) hp hL hk
      · exact hLinkClear j k h u hL hk
    intro r s hne
    rcases r with _ | (_ | _) <;> rcases s with _ | (_ | _)
    · exact (hne rfl).elim
    · exact nodeReg _
    · exact linkReg _
    · exact (nodeReg _).symm
    · exact hNodes (fun he => hne (congrArg (fun j => (some (Sum.inl j) : CohortExteriorPiece (Fin (n + 1)))) he))
    · exact hMixed _ _
    · exact (linkReg _).symm
    · exact (hMixed _ _).symm
    · exact hLinks (fun he => hne (congrArg (fun j => (some (Sum.inr j) : CohortExteriorPiece (Fin (n + 1)))) he))

/-- A foreign guard can be avoided using only a horizontal separating face.
The terminal room can lie at any height inside its own guard. -/
theorem misses_terminalColumn_of_guard_separation (T : ℕ) (hT : 0 < T) {j : Fin (n + 1)}
    {A B : HalfOpenLatticeBox 3} (hSep : A.HorizontallySeparated B)
    (hB : (placedGridRoom T (W.roomSite (terminal j))).finsetCells ⊆ B.finsetCells)
    {u : Site 3} (hu : u ∈ A.finsetCells) : ¬ W.TerminalColumn T j u := by
  rintro hcol
  obtain ⟨t, hne, h⟩ := hSep
  have ha := (A.mem_finsetCells_iff u).mp hu t
  have hb := (B.mem_finsetCells_iff _).mp (hB (W.terminalColumn_mem_room_at_lowerHeight T hT hcol)) t
  rw [Function.update_of_ne hne] at hb
  rcases h with h | h <;> omega

/-- From separated literal guard boxes, build the actual protected chart.
Only contacts inside each single local neighborhood need be checked.
The private comb handles every regular-room/corridor interaction. -/
def protectedChart_of_horizontalGuardBoxes (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    (branch : Fin (n + 1) → CohortTerminalBranch (W.physicalWithEntrances T hT axis side))
    (H : Fin (n + 1) → HalfOpenLatticeBox 3)
    (hTerm : ∀ j, (branch j).room = terminal j)
    (hAxis : ∀ j, (branch j).axis ≠ 2)
    (hGuardBelow : ∀ j, (H j).upper 2 ≤ W.level * gridPitch T)
    (hRoomGuard : ∀ j, (placedGridRoom T (W.roomSite (terminal j))).finsetCells ⊆ (H j).finsetCells)
    (hNode : ∀ j, (branch j).outerNode ⊆ (H j).finsetCells)
    (hLink : ∀ j, (branch j).outerLink.finsetCells ⊆ (H j).finsetCells)
    (hGuard : Pairwise fun j k => (H j).HorizontallySeparated (H k))
    (hOwnNode : ∀ j u, u ∈ (branch j).outerNode → ¬ W.TerminalColumn T j u)
    (hOwnFace : ∀ j, Disjoint (branch j).outerNode (branch j).outerLink.finsetCells) :
    ProtectedCohortExterior (W.physicalWithEntrances T hT axis side) branch := by
  have below (j : Fin (n + 1)) (u : Site 3) (hu : u ∈ (H j).finsetCells) :
      u 2 < W.level * gridPitch T :=
    (((H j).mem_finsetCells_iff u).mp hu 2).2.trans_le (hGuardBelow j)
  refine W.protectedChart_of_terminalClearances T hT axis side branch hTerm hAxis
    (fun j u hu => below j u (hNode j hu)) (fun j u hu => below j u (hLink j hu)) ?_ ?_ ?_ ?_ ?_
  · intro j k u hu
    by_cases h : j = k
    · subst k
      exact hOwnNode j u hu
    · exact W.misses_terminalColumn_of_guard_separation T hT (hGuard h) (hRoomGuard k) (hNode j hu)
  · exact fun j k he _ hu =>
      W.misses_terminalColumn_of_guard_separation T hT (hGuard he) (hRoomGuard k) (hLink j hu)
  · exact fun j k he => (hGuard he).disjoint_finsetCells.mono (hNode j) (hNode k)
  · exact fun j k he => (hGuard he).disjoint_finsetCells.mono (hLink j) (hLink k)
  · intro j k
    by_cases h : j = k
    · subst k
      exact hOwnFace j
    · exact (hGuard h).disjoint_finsetCells.mono (hNode j) (hLink k)

/-- Build a protected chart inside the actual ambient base, retaining the
separating faces between nodes, exits, and stationary protected regions. -/
theorem exists_protectedChart_of_separated_guards (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool)
    (branch : Fin (n + 1) → CohortTerminalBranch (W.physicalWithEntrances T hT axis side))
    (H node exit : Fin (n + 1) → HalfOpenLatticeBox 3)
    (grid ambient : HalfOpenLatticeBox 3) (reserved : Finset (Site 3))
    (hTerm : ∀ j, (branch j).room = terminal j)
    (hAxis : ∀ j, (branch j).axis ≠ 2)
    (hGuardBelow : ∀ j, (H j).upper 2 ≤ W.level * gridPitch T)
    (hRoomExit : ∀ j, (placedGridRoom T (W.roomSite (terminal j))).finsetCells ⊆ (exit j).finsetCells)
    (hNode : ∀ j, (branch j).outerNode ⊆ (node j).finsetCells)
    (hLink : ∀ j, (branch j).outerLink.finsetCells ⊆ (exit j).finsetCells)
    (hNodeGuard : ∀ j, (node j).finsetCells ⊆ (H j).finsetCells)
    (hExitGuard : ∀ j, (exit j).finsetCells ⊆ (H j).finsetCells)
    (hGuard : Pairwise fun j k => (H j).HorizontallySeparated (H k))
    (hOwn : ∀ j, (node j).HorizontallySeparated (exit j))
    (hTerminalGrid : ∀ j, W.roomSite (terminal j) ∈ grid.cells)
    (hLevel : grid.lower 2 ≤ W.level ∧ W.level < grid.upper 2)
    (hSpine : grid.lower 1 ≤ W.spineY ∧ W.spineY < grid.upper 1)
    (hGridFit : (stretchedLatticeBox (fun _ x => x * gridPitch T) grid).finsetCells ⊆ ambient.finsetCells)
    (hGuardFit : ∀ j, (H j).finsetCells ⊆ ambient.finsetCells)
    (hGuardSafe : ∀ j, Disjoint (H j).finsetCells reserved)
    (hProtectBelow : ∀ u ∈ reserved, u 2 < W.level * gridPitch T)
    (hProtectClear : ∀ u ∈ reserved, ∀ j, ¬ W.TerminalColumn T j u) :
    ∃ X : ProtectedCohortExterior (W.physicalWithEntrances T hT axis side) branch,
      X.arena ⊆ ambient.finsetCells ∧ Disjoint X.arena reserved := by
  let X := W.protectedChart_of_horizontalGuardBoxes T hT axis side branch H hTerm hAxis hGuardBelow
    (fun j => (hRoomExit j).trans (hExitGuard j)) (fun j => (hNode j).trans (hNodeGuard j))
    (fun j => (hLink j).trans (hExitGuard j)) hGuard
    (fun j _ hu => W.misses_terminalColumn_of_guard_separation T hT (hOwn j) (hRoomExit j) (hNode j hu))
    (fun j => (hOwn j).disjoint_finsetCells.mono (hNode j) (hLink j))
  have hFit : (W.physicalWithEntrances T hT axis side).arena ⊆ ambient.finsetCells :=
    (W.physical_arena_subset_enclosure T hT grid hTerminalGrid hLevel hSpine).trans hGridFit
  have hClear : Disjoint (W.physicalWithEntrances T hT axis side).arena reserved := by
    apply Finset.disjoint_left.mpr
    intro u hu hp
    obtain ⟨j, hj⟩ := W.physical_below_level_in_exactColumn T hT hu (hProtectBelow u hp)
    exact hProtectClear u hp j hj
  refine ⟨X, ?_, ?_⟩
  · intro u hu
    obtain ⟨piece, _, hU⟩ := Finset.mem_biUnion.mp hu
    rcases piece with _ | (j | j)
    · exact hFit hU
    · exact hGuardFit j (hNodeGuard j (hNode j hU))
    · exact hGuardFit j (hExitGuard j (hLink j hU))
  · apply Finset.disjoint_left.mpr
    intro u hu hp
    obtain ⟨piece, _, hU⟩ := Finset.mem_biUnion.mp hu
    rcases piece with _ | (j | j)
    · exact Finset.disjoint_left.mp hClear hU hp
    · exact Finset.disjoint_left.mp (hGuardSafe j) (hNodeGuard j (hNode j hU)) hp
    · exact Finset.disjoint_left.mp (hGuardSafe j) (hExitGuard j (hLink j hU)) hp

end PrivateCohortComb

/-- Grid cells entirely contained in the original ambient box, including an
ambient with nonaligned or negative endpoints. -/
def cohortAmbientGrid (T : ℕ) (ambient : HalfOpenLatticeBox 3) : HalfOpenLatticeBox 3 where
  lower j := -((-ambient.lower j) / gridPitch T)
  upper j := ambient.upper j / gridPitch T

theorem mem_cohortAmbientGrid (T : ℕ) (hT : 0 < T) (ambient : HalfOpenLatticeBox 3) (p : Site 3) :
    p ∈ (cohortAmbientGrid T ambient).cells ↔
      ∀ j, ambient.lower j ≤ p j * gridPitch T ∧ (p j + 1) * gridPitch T ≤ ambient.upper j := by
  have hp : 0 < gridPitch T := by
    have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    dsimp [gridPitch]
    omega
  change (∀ j, -((-ambient.lower j) / gridPitch T) ≤ p j ∧ p j < ambient.upper j / gridPitch T) ↔ _
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨hl, hh⟩
    have hl' : -p j ≤ -ambient.lower j / gridPitch T := by omega
    have h := (Int.le_ediv_iff_mul_le hp).mp hl'
    rw [neg_mul] at h
    exact ⟨by omega, (Int.le_ediv_iff_mul_le hp).mp (by omega : p j + 1 ≤ _)⟩
  · rintro ⟨hl, hh⟩
    have h : -p j ≤ -ambient.lower j / gridPitch T :=
      (Int.le_ediv_iff_mul_le hp).mpr (by rw [neg_mul]; omega)
    have h' := (Int.le_ediv_iff_mul_le hp).mpr hh
    omega

theorem cohortAmbientGrid_inside (T : ℕ) (hT : 0 < T) (ambient : HalfOpenLatticeBox 3) :
    (stretchedLatticeBox (fun _ x => x * gridPitch T) (cohortAmbientGrid T ambient)).finsetCells ⊆
      ambient.finsetCells := by
  have hp : 0 < gridPitch T := by
    have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    dsimp [gridPitch]
    omega
  intro u hu
  apply (ambient.mem_finsetCells_iff u).mpr
  intro j
  have hw := ((stretchedLatticeBox (fun _ x => x * gridPitch T)
    (cohortAmbientGrid T ambient)).mem_finsetCells_iff u).mp hu j
  rcases hw with ⟨hlo, hhi⟩
  change (-((-ambient.lower j) / gridPitch T)) * gridPitch T ≤ u j at hlo
  change u j < (ambient.upper j / gridPitch T) * gridPitch T at hhi
  have h₁ := (Int.le_ediv_iff_mul_le hp).mp (le_refl ((-ambient.lower j) / gridPitch T))
  have h₂ := (Int.le_ediv_iff_mul_le hp).mp (le_refl (ambient.upper j / gridPitch T))
  rw [neg_mul] at hlo
  omega

/-- Build the actual sorted private comb and choose its shelf and spine
inside an arbitrary physical ambient. The extra grid room above the
first terminals is specified in literal coordinates. -/
theorem exists_privateCohortComb_in_ambient {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (T : ℕ) (hT : 0 < T)
    (ambient : HalfOpenLatticeBox 3) (p : ι → Site 3)
    (hDistinct : (J : Set ι).InjOn (fun j => p j 0))
    (hTerminal : ∀ j ∈ J, ∀ t, ambient.lower t ≤ p j t * gridPitch T ∧
      (p j t + 1) * gridPitch T ≤ ambient.upper t)
    (hTop : ∀ j ∈ J, (p j 2 + 2) * gridPitch T ≤ ambient.upper 2)
    (hSide : ∀ j ∈ J, (p j 1 + 2) * gridPitch T ≤ ambient.upper 1) :
    ∃ (W : PrivateCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      let grid := cohortAmbientGrid T ambient
      W.level = grid.upper 2 - 1 ∧ W.spineY = grid.upper 1 - 1 ∧
      (∀ j, W.roomSite (PrivateCohortComb.terminal j) = p (order j).val) ∧
      (W.physical T hT).arena ⊆ ambient.finsetCells := by
  let grid := cohortAmbientGrid T ambient
  let top := grid.upper 2 - 1
  let side := grid.upper 1 - 1
  have hp : 0 < gridPitch T := by
    have h : 0 < (T : ℤ) := Int.ofNat_lt.mpr hT
    dsimp [gridPitch]
    omega
  have hZ (j : ι) (hj : j ∈ J) : p j 2 < top := by
    have h := (Int.le_ediv_iff_mul_le hp).mpr (hTop j hj)
    change p j 2 + 2 ≤ grid.upper 2 at h
    dsimp only [top]
    omega
  have hY (j : ι) (hj : j ∈ J) : p j 1 < side := by
    have h := (Int.le_ediv_iff_mul_le hp).mpr (hSide j hj)
    change p j 1 + 2 ≤ grid.upper 1 at h
    dsimp only [side]
    omega
  obtain ⟨W, order, hLevel, hSpine, hSite⟩ :=
    exists_privateCohortComb_of_terminalSites J n hCard p hDistinct top side hZ hY
  have hGrid (j : Fin (n + 1)) : W.roomSite (PrivateCohortComb.terminal j) ∈ grid.cells := by
    rw [hSite j]
    exact (mem_cohortAmbientGrid T hT ambient _).mpr (hTerminal _ (order j).property)
  have hGridZ : grid.lower 2 ≤ W.level ∧ W.level < grid.upper 2 := by
    have h := (hGrid 0) 2
    have h' := W.below_level 0
    change grid.lower 2 ≤ W.height 0 ∧ W.height 0 < grid.upper 2 at h
    dsimp only [top] at hLevel
    omega
  have hGridY : grid.lower 1 ≤ W.spineY ∧ W.spineY < grid.upper 1 := by
    have h := (hGrid 0) 1
    have h' := W.before_spine 0
    change grid.lower 1 ≤ W.lane 0 ∧ W.lane 0 < grid.upper 1 at h
    dsimp only [side] at hSpine
    omega
  exact ⟨W, order, hLevel, hSpine, hSite,
    (W.physical_arena_subset_enclosure T hT grid hGrid hGridZ hGridY).trans
      (cohortAmbientGrid_inside T hT ambient)⟩

/-- One literal guard contains either reflected exit, its matched first room,
and the original F/G node. The extra reach is horizontal only. -/
def openCornerPaddedReach (f L : Fin 3 → ℕ) (extra : ℕ) (j : Fin 3) : ℕ :=
  openCornerReach f L j + if j = 2 then 0 else extra

private theorem openCornerHull_subset_of_reach (a : Site 3) (s : Fin 3 → Bool)
    (r R : Fin 3 → ℕ) (h : ∀ j, r j ≤ R j) :
    (openCornerHull a s r).finsetCells ⊆ (openCornerHull a s R).finsetCells := by
  intro u hu
  simp only [openCornerHull, mem_openCornerBox] at hu ⊢
  exact fun j => ⟨(hu j).1, (hu j).2.trans_le (Int.ofNat_le.mpr (h j))⟩

theorem openCornerExitGuard_subset_paddedHull (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (T maxSpan : ℕ)
    (hL : ∀ j, f j ≤ openCornerReach f L j) :
    (openCornerExitGuard a s axis (openCornerReach f L axis) f T maxSpan).finsetCells ⊆
      (openCornerHull a s (openCornerPaddedReach f L (maxSpan + 3 * T))).finsetCells := by
  intro u hu
  simp only [openCornerExitGuard, openCornerHull, mem_openCornerBox] at hu ⊢
  intro j
  specialize hu j
  by_cases hj : j = axis
  · subst j
    simp [openCornerPaddedReach, hAxis, Nat.cast_add, Nat.cast_mul] at hu ⊢
    have ha : (0 : ℤ) ≤ openCornerReach f L axis := Int.natCast_nonneg _
    exact ⟨by omega, by omega⟩
  · simp [hj, openCornerPaddedReach, Nat.cast_add] at hu ⊢
    have hs : (f j : ℤ) ≤ openCornerReach f L j := Int.ofNat_le.mpr (hL j)
    have hp : (0 : ℤ) ≤ ((if j = 2 then 0 else maxSpan + 3 * T : ℕ) : ℤ) := Int.natCast_nonneg _
    exact ⟨hu.1, by omega⟩

theorem openCornerHull_horizontalSeparation_from_its_exit (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (T bound : ℕ) :
    (openCornerHull a s (openCornerReach f L)).HorizontallySeparated
      (openCornerExitGuard a s axis (openCornerReach f L axis) f T bound) := by
  refine ⟨axis, hAxis, ?_⟩
  cases he : s axis
  · left
    simp [openCornerHull, openCornerExitGuard, openCornerBox, he]
  · right
    simp [openCornerHull, openCornerExitGuard, openCornerBox, he]

/-- Construct both local exit profiles from the real bounded footprint.
The entire padded guard stays in the original ambient box and the
two exits follow the true inward signs at every clipped outer face. -/
theorem exists_openCornerFGGuardedRooms_from_footprint
    (M : ℕ+) (B F : HalfOpenLatticeBox 3) (f : Fin 3 → ℕ)
    (T clearance minSpan : ℕ) (hT : 0 < T)
    (hNested : F.IsNestedIn B) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hAperture : ∀ j, 3 * T + 4 * T + clearance ≤ f j)
    (hRoom : ∀ j,
      2 * (openCornerPaddedReach f (fun t => f t + T + M) (minSpan + 4 * T + 3 * T) j : ℤ) -
        (f j : ℤ) ≤ B.upper j - B.lower j) :
    ∃ (L : Fin 3 → ℕ) (reverse : Fin 3 → Bool),
      let a := openCornerAnchor F reverse
      let A := openCornerArenas a reverse f L
      let G := openCornerHull a reverse (openCornerPaddedReach f L (minSpan + 4 * T + 3 * T))
      (∀ j, (M : ℕ) ∣ L j ∧ f j + T ≤ L j ∧ L j < f j + T + M) ∧
      A.footprint = F ∧ A.Partitions ∧ G.IsNestedIn B ∧
      (∀ j, F.lower j = B.lower j → reverse j = false) ∧
      (∀ j, F.upper j = B.upper j → reverse j = true) ∧
      ∃ (qF qG : Fin 3 → ℕ) (pF pG : Site 3) (spanF spanG : ℕ),
        let OF := openCornerFExitLink a reverse L qF (3 * T) spanF
        let OG := openCornerGExitLink a reverse f L qG (3 * T) spanG
        let CF := openCornerFExitLink a reverse L (openCornerExitOffset qF T) T spanF
        let CG := openCornerGExitLink a reverse f L (openCornerExitOffset qG T) T spanG
        (∀ j ≠ 0, qF j + 3 * T ≤ f j) ∧ (∀ j ≠ 1, qG j + 3 * T ≤ f j) ∧
        minSpan ≤ spanF ∧ spanF < minSpan + 4 * T ∧ minSpan ≤ spanG ∧ spanG < minSpan + 4 * T ∧
        CorridorRoomProfile OF CF (placedGridRoom T pF) (placedGridCore T pF) 0 (reverse 0) ∧
        CorridorRoomProfile OG CG (placedGridRoom T pG) (placedGridCore T pG) 1 (reverse 1) ∧
        A.fArena.finsetCells ⊆ G.finsetCells ∧ A.gArena ⊆ G.finsetCells ∧
        OF.finsetCells ∪ (placedGridRoom T pF).finsetCells ⊆ G.finsetCells ∧
        OG.finsetCells ∪ (placedGridRoom T pG).finsetCells ⊆ G.finsetCells ∧
        Disjoint (OF.finsetCells ∪ (placedGridRoom T pF).finsetCells)
          (OG.finsetCells ∪ (placedGridRoom T pG).finsetCells) := by
  obtain ⟨L, hL⟩ := exists_openCorner_periodicLengths M f T
  let extra := minSpan + 4 * T + 3 * T
  let reach := openCornerPaddedReach f L extra
  have hGrow (j : Fin 3) : f j < L j := by have h := (hL j).2.1; omega
  have hGrow' (j : Fin 3) : f j < openCornerReach f L j := by
    fin_cases j
    · simpa [openCornerReach] using hGrow 0
    · simp [openCornerReach]
      have h := hGrow 1
      omega
    · simpa [openCornerReach] using hGrow 2
  have hReach' (j : Fin 3) : openCornerReach f L j ≤ reach j := Nat.le_add_right _ _
  have hUp (j : Fin 3) : reach j ≤ openCornerPaddedReach f (fun t => f t + T + M) extra j := by
    apply Nat.add_le_add_right
    fin_cases j
    · simpa [openCornerReach] using (hL 0).2.2.le
    · simpa [openCornerReach] using Nat.add_le_add_right (hL 1).2.2.le (f 1)
    · simpa [openCornerReach] using (hL 2).2.2.le
  have hGeom (j : Fin 3) : 2 * (reach j : ℤ) - (f j : ℤ) ≤ B.upper j - B.lower j := by
    have h₁ := Int.ofNat_le.mpr (hUp j)
    have h₂ := hRoom j
    change 2 * (openCornerPaddedReach f (fun t => f t + T + M) extra j : ℤ) -
      (f j : ℤ) ≤ B.upper j - B.lower j at h₂
    omega
  obtain ⟨reverse, hGuard, hLow, hHigh⟩ :=
    exists_openCorner_inward_hull B F f reach hNested hSize (fun j => (hGrow' j).trans_le (hReach' j)) hGeom
  let a := openCornerAnchor F reverse
  have hLF (j : Fin 3) : f j ≤ L j := (hGrow j).le
  refine ⟨L, reverse, hL, openCornerArenas_recovers_footprint F reverse f L hSize,
    openCornerArenas_partitions a reverse f L hLF, hGuard, hLow, hHigh, ?_⟩
  obtain ⟨qF, qG, pF, pG, spanF, spanG, ⟨hMinF, hSpanF⟩, ⟨hMinG, hSpanG⟩, hFitF, hFitG, profF, profG⟩ :=
    exists_openCornerFGGridExitRooms a reverse f L T clearance minSpan hT hAperture
  obtain ⟨_, hF, hG⟩ := openCornerArenas_hull_cover a reverse f L hLF
  have hPad := openCornerHull_subset_of_reach a reverse _ _ hReach'
  have hFitF' (j : Fin 3) (hj : j ≠ 0) : qF j + 3 * T ≤ f j := (hFitF j hj).2
  have hFitG' (j : Fin 3) (hj : j ≠ 1) : qG j + 3 * T ≤ f j := (hFitG j hj).2
  have hProfF := profF
  have hProfG := profG
  rw [← openCornerGridExitLink_F, ← openCornerGridExitLink_F] at hProfF
  rw [← openCornerGridExitLink_G, ← openCornerGridExitLink_G] at hProfG
  have hFirstF := openCorner_exitLinkWithRoom_subset_guard a reverse 0 (L 0)
    qF f pF T spanF (minSpan + 4 * T) hSpanF.le hFitF' hProfF
  have hFirstG := openCorner_exitLinkWithRoom_subset_guard a reverse 1 ((L 1 : ℤ) + f 1)
    qG f pG T spanG (minSpan + 4 * T) hSpanG.le hFitG' hProfG
  rw [openCornerGridExitLink_F] at hFirstF
  rw [openCornerGridExitLink_G] at hFirstG
  have hPadF := openCornerExitGuard_subset_paddedHull a reverse f L 0 (by decide) T
    (minSpan + 4 * T) (fun j => (hGrow' j).le)
  have hPadG := openCornerExitGuard_subset_paddedHull a reverse f L 1 (by decide) T
    (minSpan + 4 * T) (fun j => (hGrow' j).le)
  have hPadF' : (openCornerExitGuard a reverse 0 (L 0) f T (minSpan + 4 * T)).finsetCells ⊆
      (openCornerHull a reverse reach).finsetCells := by simpa [openCornerReach] using hPadF
  have hPadG' : (openCornerExitGuard a reverse 1 ((L 1 : ℤ) + f 1) f T (minSpan + 4 * T)).finsetCells ⊆
      (openCornerHull a reverse reach).finsetCells := by simpa [openCornerReach, Nat.cast_add] using hPadG
  refine ⟨qF, qG, pF, pG, spanF, spanG, hFitF', hFitG', hMinF, hSpanF, hMinG, hSpanG, profF, profG,
    hF.trans hPad, hG.trans hPad, hFirstF.trans hPadF', hFirstG.trans hPadG', ?_⟩
  exact (openCorner_FGguards_disjoint a reverse f L T (minSpan + 4 * T) (minSpan + 4 * T)
    (hLF 0)).mono hFirstF hFirstG

/-- The padded local construction has an a priori reach in the original
coordinates for either sign on each side. -/
theorem openCornerPaddedHull_bounds_from_footprint (F : HalfOpenLatticeBox 3)
    (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (extra budget : ℕ)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hBudget : ∀ j, openCornerPaddedReach f L extra j ≤ f j + budget) :
    let H := openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)
    ∀ j, F.lower j - (budget : ℤ) ≤ H.lower j ∧ H.upper j ≤ F.upper j + (budget : ℤ) := by
  dsimp only
  intro j
  have h := hSize j
  have hR : (openCornerPaddedReach f L extra j : ℤ) ≤ (f j : ℤ) + (budget : ℤ) := by
    exact_mod_cast hBudget j
  have hb : (0 : ℤ) ≤ budget := Int.natCast_nonneg _
  cases hs : s j <;> simp [openCornerHull, openCornerAnchor, openCornerBox, hs] <;> omega

theorem openCornerPaddedHulls_horizontalSeparation_of_physical_gap (F F' : HalfOpenLatticeBox 3)
    (s s' : Fin 3 → Bool) (f L f' L' : Fin 3 → ℕ) (extra extra' budget budget' : ℕ)
    (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hSize' : ∀ j, F'.upper j - F'.lower j = (f' j : ℤ))
    (hBudget : ∀ j, openCornerPaddedReach f L extra j ≤ f j + budget)
    (hBudget' : ∀ j, openCornerPaddedReach f' L' extra' j ≤ f' j + budget')
    (hSep : ∃ j : Fin 3, j ≠ 2 ∧
      (F.upper j + (budget : ℤ) + (budget' : ℤ) ≤ F'.lower j ∨
       F'.upper j + (budget' : ℤ) + (budget : ℤ) ≤ F.lower j)) :
    (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)).HorizontallySeparated
      (openCornerHull (openCornerAnchor F' s') s' (openCornerPaddedReach f' L' extra')) := by
  obtain ⟨j, hAxis, h⟩ := hSep
  obtain ⟨ha, hb⟩ := openCornerPaddedHull_bounds_from_footprint F s f L extra budget hSize hBudget j
  obtain ⟨ha', hb'⟩ := openCornerPaddedHull_bounds_from_footprint F' s' f' L' extra' budget' hSize' hBudget' j
  exact ⟨j, hAxis, h.elim (fun hl => Or.inl (by omega)) fun hr => Or.inr (by omega)⟩

end ContinuousRectangleTilings
