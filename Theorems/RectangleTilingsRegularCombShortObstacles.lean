import Theorems.RectangleTilingsProtectedCombFamily

/-! A concrete blocker budget for regular combs around literal long rods. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Each obstacle may be arbitrarily long in its declared axis. The
deck only tests short z widths, and the spine only tests the short y
widths of z-long obstacles. The terminals retain their exact labels. -/
theorem exists_protectedRegularCombFamily_of_short_axes_withDeckBan
    {κ ι ρ : Type} [Fintype κ]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (width : ℕ)
    (hShort : ∀ o ∈ obstacles, ∀ j ≠ long o, (R o).upper j - (R o).lower j ≤ (width : ℤ))
    (extraDeck : Finset ℤ)
    (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) + extraDeck.card ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hBelow : ∀ c t, t ∈ members c → site t 2 < deckLo)
    (hBefore : ∀ c t, t ∈ members c → site t 1 < spineLo)
    (hPrivateX : ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) R T 0)
    (hPrivateY : ∀ c t, t ∈ members c →
      site t 1 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) R T 1) :
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∉ extraDeck) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  classical
  let deck := obstacles.filter fun o => long o ≠ 2
  let spine := obstacles.filter fun o => long o = 2
  let badDeck := blockedCohortMeshLabels deck R T 2
  let badSpine := blockedCohortMeshLabels spine R T 1
  have hDeck : badDeck.card ≤ obstacles.card * width := by
    refine (blockedCohortMeshLabels_card_le deck R T width 2 ?_).trans ?_
    · intro o ho
      obtain ⟨ho, hp⟩ := Finset.mem_filter.mp ho
      exact hShort o ho 2 (Ne.symm hp)
    · exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hSp : badSpine.card ≤ obstacles.card * width := by
    refine (blockedCohortMeshLabels_card_le spine R T width 1 ?_).trans ?_
    · intro o ho
      obtain ⟨ho, hp⟩ := Finset.mem_filter.mp ho
      exact hShort o ho 1 (by rw [hp]; decide)
    · exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hSmall (S : Finset ρ) (o : ρ) (ho : o ∈ S) (j : Fin 3) :
      blockedCohortMeshLabels ({o} : Finset ρ) R T j ⊆ blockedCohortMeshLabels S R T j := by
    intro x hx
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hx
    have hEq := Finset.mem_singleton.mp hp
    exact Finset.mem_biUnion.mpr ⟨p, hEq.symm ▸ ho, h⟩
  have hRiser (o : ρ) (ho : o ∈ obstacles) (c : κ) (t : ι) (ht : t ∈ members c) :
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
      site t 1 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 1 := by
    by_cases hx : long o = 0
    · exact Or.inr fun h => hPrivateY c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 1 h)
    · exact Or.inl fun h => hPrivateX c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 0 h)
  have hElbow (o : ρ) (ho : o ∈ obstacles) (c : κ) (t : ι) (ht : t ∈ members c) :
      site t 0 ∉ blockedCohortMeshLabels ({o} : Finset ρ) R T 0 ∨
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck := by
    by_cases hx : long o = 0
    · exact Or.inr ((hSmall deck o (Finset.mem_filter.mpr ⟨ho, by rw [hx]; decide⟩) 2).trans Finset.subset_union_left)
    · exact Or.inl fun h => hPrivateX c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 0 h)
  have hSpine (o : ρ) (ho : o ∈ obstacles) :
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ badSpine ∨
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck := by
    by_cases hz : long o = 2
    · exact Or.inl (hSmall spine o (Finset.mem_filter.mpr ⟨ho, hz⟩) 1)
    · exact Or.inr ((hSmall deck o (Finset.mem_filter.mpr ⟨ho, hz⟩) 2).trans Finset.subset_union_left)
  have hDeckCount : (badDeck ∪ extraDeck).card ≤ obstacles.card * width + extraDeck.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right hDeck _)
  obtain ⟨W, order, hSite, hInside, hDisj, hLevels, hAvoid⟩ := exists_protectedRegularCombFamily_withLaneReadback
    n members site T hT grid hMembers hSites hSeparate hX obstacles R (badDeck ∪ extraDeck) badSpine
    deckLo deckHi spineLo spineHi
    (by have h := Int.ofNat_le.mpr hDeckCount; omega) (by have h := Int.ofNat_le.mpr hSp; omega)
    hDeckGrid hSpineGrid hBelow hBefore hRiser hElbow hSpine
  exact ⟨W, order, hSite, hInside, hDisj, fun c h => (hLevels c).2.1 (Finset.mem_union_right _ h), hAvoid⟩

/-- The ordinary protected regular comb uses only the short-axis
obstacle lists. -/
theorem exists_protectedRegularCombFamily_of_short_axes
    {κ ι ρ : Type} [Fintype κ]
    (n : κ → ℕ) (members : κ → Finset ι) (site : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → site t ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => site i 0))
    (obstacles : Finset ρ) (R : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (width : ℕ)
    (hShort : ∀ o ∈ obstacles, ∀ j ≠ long o, (R o).upper j - (R o).lower j ≤ (width : ℤ))
    (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hBelow : ∀ c t, t ∈ members c → site t 2 < deckLo)
    (hBefore : ∀ c t, t ∈ members c → site t 1 < spineLo)
    (hPrivateX : ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) R T 0)
    (hPrivateY : ∀ c t, t ∈ members c →
      site t 1 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) R T 1) :
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  obtain ⟨W, order, hSite, hInside, hDisj, _, hAvoid⟩ :=
    exists_protectedRegularCombFamily_of_short_axes_withDeckBan n members site T hT grid hMembers hSites hSeparate hX
      obstacles R long width hShort ∅ deckLo deckHi spineLo spineHi (by simpa using hDeckRoom) hSpineRoom
      hDeckGrid hSpineGrid hBelow hBefore hPrivateX hPrivateY
  exact ⟨W, order, hSite, hInside, hDisj, hAvoid⟩

end ContinuousRectangleTilings
