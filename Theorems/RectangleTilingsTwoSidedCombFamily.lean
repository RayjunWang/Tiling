import Theorems.RectangleTilingsTwoSidedCohortGrid
import Theorems.RectangleTilingsSplitCombClearance

/-! Simultaneous two-sided cohort combs with finite shelf exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_twoSidedCohortComb_of_terminalSites {ι : Type*} (J : Finset ι) (n : ℕ)
    (hCard : J.card = n + 1) (p : ι → Site 3)
    (hx : (J : Set ι).InjOn (fun t => p t 0)) (level spineY : ℤ)
    (hLevel : ∀ t ∈ J, p t 2 ≠ level) (hSpine : ∀ t ∈ J, p t 1 ≠ spineY) :
    ∃ (W : TwoSidedCohortComb n) (order : Fin (n + 1) ≃ ↥J),
      W.level = level ∧ W.spineY = spineY ∧
      ∀ j, W.roomSite (PrivateCohortComb.terminal j) = p (order j).val := by
  classical
  let S := J.image (fun t => p t 0)
  have hS : S.card = n + 1 := (Finset.card_image_of_injOn hx).trans hCard
  let sorted := S.orderIsoOfFin hS
  let labelOf (t : ↥J) : ↥S :=
    ⟨p t.val 0, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
  have bijective : Function.Bijective labelOf := by
    constructor
    · intro a b h
      exact Subtype.ext (hx a.property b.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  let labelEquiv := Equiv.ofBijective labelOf bijective
  let order := sorted.toEquiv.trans labelEquiv.symm
  let W : TwoSidedCohortComb n := {
    label := fun j => (sorted j).val
    height := fun j => p (order j).val 2
    lane := fun j => p (order j).val 1
    level := level
    spineY := spineY
    labels_ordered := fun _ _ h => sorted.strictMono h
    off_level := fun j => hLevel _ (order j).property
    off_spine := fun j => hSpine _ (order j).property }
  refine ⟨W, order, rfl, rfl, ?_⟩
  intro j
  have hLabel : p (order j).val 0 = (sorted j).val :=
    congrArg Subtype.val (labelEquiv.apply_symm_apply (sorted j))
  funext i
  fin_cases i
  · exact hLabel.symm
  · rfl
  · rfl

namespace TwoSidedCohortComb

open PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)

/-- The whole path, including arbitrary terminal lanes and long
spine segments, lies in the literal grid enclosure. -/
theorem gridCells_subset_enclosure (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.gridCells : Set (Site 3)) ⊆ B.cells := by
  intro u hu
  rcases (W.mem_gridCells u).mp hu with ⟨j, hx, h | h⟩ | ⟨hy, hz, hlo, hhi⟩
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    have h2 : B.lower 2 ≤ W.height j ∧ W.height j < B.upper 2 := hTerminal j 2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [h.1]
      exact h1
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      omega
  · have h0 : B.lower 0 ≤ W.label j ∧ W.label j < B.upper 0 := hTerminal j 0
    have h1 : B.lower 1 ≤ W.lane j ∧ W.lane j < B.upper 1 := hTerminal j 1
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      rw [hx]
      exact h0
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      omega
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [h.2.2]
      exact hLevel
  · have h0 : B.lower 0 ≤ W.label 0 := (hTerminal 0 0).1
    have hN : W.label (Fin.last n) < B.upper 0 := (hTerminal (Fin.last n) 0).2
    intro i
    fin_cases i
    · change B.lower 0 ≤ u 0 ∧ u 0 < B.upper 0
      omega
    · change B.lower 1 ≤ u 1 ∧ u 1 < B.upper 1
      rw [hy]
      exact hSpine
    · change B.lower 2 ≤ u 2 ∧ u 2 < B.upper 2
      rw [hz]
      exact hLevel

theorem physical_arena_subset_enclosure (T : ℕ) (hT : 0 < T) (B : HalfOpenLatticeBox 3)
    (hTerminal : ∀ j, W.roomSite (terminal j) ∈ B.cells)
    (hLevel : B.lower 2 ≤ W.level ∧ W.level < B.upper 2)
    (hSpine : B.lower 1 ≤ W.spineY ∧ W.spineY < B.upper 1) :
    (W.physical T hT).arena ⊆
      (stretchedLatticeBox (fun _ x => x * RectilinearNetworkSkeleton.gridPitch T) B).finsetCells := by
  intro u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hu)
  have hTp : (0 : ℤ) < T := by exact_mod_cast hT
  have hP : 0 < RectilinearNetworkSkeleton.gridPitch T := by
    dsimp only [RectilinearNetworkSkeleton.gridPitch]; omega
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mpr
  apply wireGridBlock_cells_subset_stretched _ (fun _ _ _ h => mul_lt_mul_of_pos_right h hP)
    (W.gridCells_subset_enclosure B hTerminal hLevel hSpine hv)
  exact (HalfOpenLatticeBox.mem_finsetCells_iff _ u).mp hu

/-- A literal whole regular comb avoids every registered obstacle
when its three segment types use the listed free transverse labels. -/
theorem physical_avoids_split_obstacles (T : ℕ) (hT : 0 < T)
    {ι : Type*} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (hRiser : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.lane j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1)
    (hElbow : ∀ i ∈ I, ∀ j,
      W.label j ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 0 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2)
    (hSpine : ∀ i ∈ I,
      W.spineY ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 1 ∨
        W.level ∉ blockedCohortMeshLabels ({i} : Finset ι) R T 2) :
    Disjoint (W.physical T hT).arena (I.biUnion fun i => (R i).finsetCells) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hR
  obtain ⟨i, hi, hxR⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨p, hp, hp'⟩ := Finset.mem_biUnion.mp (W.physical_arena_subset T hT hx)
  have hPitch : 0 < gridPitch T := by
    have ht := Int.natCast_pos.mpr hT
    unfold gridPitch
    omega
  have hGrid (j : Fin 3) : x j / gridPitch T = p j := by
    have h := ((wireGridBlock (fun _ x => x * gridPitch T) p).mem_finsetCells_iff x).mp hp' j
    change p j * gridPitch T ≤ x j ∧ x j < (p j + 1) * gridPitch T at h
    have hL := (Int.le_ediv_iff_mul_le hPitch).mpr h.1
    have hU := (Int.ediv_lt_iff_lt_mul hPitch).mpr h.2
    omega
  have hHit (j : Fin 3) : p j ∈ blockedCohortMeshLabels ({i} : Finset ι) R T j :=
    (hGrid j) ▸ mem_blockedCohortMeshLabels_of_interval (Finset.mem_singleton_self i)
      (((R i).mem_finsetCells_iff x).mp hxR j)
  rcases (W.mem_gridCells p).mp hp with ⟨j, hx', hp'' | hp''⟩ | ⟨hy', hz', _, _⟩
  · exact (hRiser i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.1 ▸ hHit 1))
  · exact (hElbow i hi j).elim (fun h => h (hx' ▸ hHit 0)) (fun h => h (hp''.2.2 ▸ hHit 2))
  · exact (hSpine i hi).elim (fun h => h (hy' ▸ hHit 1)) (fun h => h (hz' ▸ hHit 2))

end TwoSidedCohortComb

/-- Route all cohorts through genuine private deck levels and one
common spine lane while retaining each actual terminal site. The three
blocker conditions apply to the whole physical riser, elbow, and spine. -/
theorem exists_protectedTwoSidedCombFamily {κ ι ρ : Type} [Fintype κ]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3)
    (deckBan spineBan : Finset ℤ) (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + (deckBan.card : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + (spineBan.card : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hTerminalDeck : ∀ c t, t ∈ members c → site t 2 ∈ deckBan)
    (hTerminalSpine : ∀ c t, t ∈ members c → site t 1 ∈ spineBan)
    (hRiser : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1)
    (hElbow : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan)
    (hSpine : ∀ o ∈ obstacles,
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ spineBan ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan) :
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∈ Finset.Ico deckLo deckHi ∧ (W c).level ∉ deckBan ∧
        (W c).spineY ∈ Finset.Ico spineLo spineHi ∧ (W c).spineY ∉ spineBan) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  classical
  obtain ⟨level, hInj, hUsable⟩ := exists_privateGridLevels_avoiding (Finset.univ : Finset κ) deckBan
    deckLo deckHi (by simpa only [Finset.card_univ] using hDeckRoom)
  obtain ⟨s, _, hS⟩ := exists_privateGridLevels_avoiding (Finset.univ : Finset Unit) spineBan
    spineLo spineHi (by simpa using hSpineRoom)
  let spine := s ()
  have hLv (c : κ) := hUsable c (Finset.mem_univ _)
  have hSp := hS () (Finset.mem_univ _)
  choose W order hLevel hCommon hSite using fun c =>
    exists_twoSidedCohortComb_of_terminalSites (members c) (n c) (hMembers c) site
      hX.injOn (level c) spine
      (fun t ht h => (hLv c).2.2 (h ▸ hTerminalDeck c t ht))
      (fun t ht h => hSp.2.2 (show spine ∈ spineBan from h ▸ hTerminalSpine c t ht))
  have hx (c : κ) (j : Fin (n c + 1)) : (W c).label j = site (order c j).val 0 :=
    congrFun (hSite c j) 0
  have hy (c : κ) (j : Fin (n c + 1)) : (W c).lane j = site (order c j).val 1 :=
    congrFun (hSite c j) 1
  refine ⟨W, order, hSite, ?_, ?_, ?_, ?_⟩
  · intro c
    apply (W c).physical_arena_subset_enclosure T hT grid
    · intro j
      rw [hSite c j]
      exact hSites c _ (order c j).property
    · rw [hLevel c]
      exact ⟨hDeckGrid.1.trans (hLv c).1, (hLv c).2.1.trans_le hDeckGrid.2⟩
    · rw [hCommon c]
      exact ⟨hSpineGrid.1.trans hSp.1, hSp.2.1.trans_le hSpineGrid.2⟩
  · intro c d hne
    apply (W c).physical_arena_disjoint (Z := W d) _ _ ((hCommon c).trans (hCommon d).symm) T hT
    · apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨j, _, hJ⟩ := Finset.mem_image.mp hz
      obtain ⟨k, _, hK⟩ := Finset.mem_image.mp hw
      have he : (order c j).val = (order d k).val := hX ((hx c j).symm.trans (hJ.trans (hK.symm.trans (hx d k))))
      exact Finset.disjoint_left.mp (hSeparate hne) (order c j).property (he.symm ▸ (order d k).property)
    · rw [hLevel c, hLevel d]
      exact fun h => hne (hInj (Finset.mem_univ _) (Finset.mem_univ _) h)
  · intro c
    rw [hLevel c, hCommon c]
    exact ⟨Finset.mem_Ico.mpr ⟨(hLv c).1, (hLv c).2.1⟩, (hLv c).2.2,
      Finset.mem_Ico.mpr ⟨hSp.1, hSp.2.1⟩, hSp.2.2⟩
  · intro c
    apply (W c).physical_avoids_split_obstacles T hT obstacles R
    · intro o ho j
      rw [hx c j, hy c j]
      exact hRiser o ho c _ (order c j).property
    · intro o ho j
      rw [hx c j, hLevel c]
      exact (hElbow o ho c _ (order c j).property).imp id
        (fun h hm => (hLv c).2.2 (h hm))
    · intro o ho
      rw [hCommon c, hLevel c]
      exact (hSpine o ho).imp (fun h hm => hSp.2.2 (h hm))
        (fun h hm => (hLv c).2.2 (h hm))

end ContinuousRectangleTilings

