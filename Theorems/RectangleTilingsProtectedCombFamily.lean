import Theorems.RectangleTilingsSplitCombClearance

/-! Actual simultaneous regular combs with common spine and private decks. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Route all cohorts through genuine private deck levels and one
common spine lane while retaining each actual terminal site. The three
blocker conditions apply to the whole physical riser, elbow, and spine. -/
theorem exists_protectedRegularCombFamily_withLaneReadback {κ ι ρ : Type} [Fintype κ]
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
    (hBelow : ∀ c t, t ∈ members c → site t 2 < deckLo)
    (hBefore : ∀ c t, t ∈ members c → site t 1 < spineLo)
    (hRiser : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1)
    (hElbow : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan)
    (hSpine : ∀ o ∈ obstacles,
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ spineBan ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan) :
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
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
    exists_privateCohortComb_of_terminalSites (members c) (n c) (hMembers c) site
      hX.injOn (level c) spine
      (fun t ht => (hBelow c t ht).trans_le (hLv c).1)
      (fun t ht => (hBefore c t ht).trans_le hSp.1)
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

/-- Route all cohorts around the given blockers with the original
terminal sites and positively identified, mutually disjoint arenas. -/
theorem exists_protectedRegularCombFamily {κ ι ρ : Type} [Fintype κ]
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
    (hBelow : ∀ c t, t ∈ members c → site t 2 < deckLo)
    (hBefore : ∀ c t, t ∈ members c → site t 1 < spineLo)
    (hRiser : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1)
    (hElbow : ∀ o ∈ obstacles, ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan)
    (hSpine : ∀ o ∈ obstacles,
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ spineBan ∨
        blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ deckBan) :
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  obtain ⟨W, order, hTerm, hNest, hDis, _, hAvoid⟩ :=
    exists_protectedRegularCombFamily_withLaneReadback n members site T hT grid hMembers hSites hSeparate hX
      obstacles R deckBan spineBan deckLo deckHi spineLo spineHi hDeckRoom hSpineRoom hDeckGrid hSpineGrid
      hBelow hBefore hRiser hElbow hSpine
  exact ⟨W, order, hTerm, hNest, hDis, hAvoid⟩

end ContinuousRectangleTilings
