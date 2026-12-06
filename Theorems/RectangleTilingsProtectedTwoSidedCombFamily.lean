import Theorems.RectangleTilingsTwoSidedCombFamily
import Theorems.RectangleTilingsTwoSidedLeadClearance
import Theorems.RectangleTilingsPhysicalNetworkAxes

/-! Select disjoint two-sided combs around long stationary obstacles and actual native leads. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Each obstacle may be arbitrarily long in its declared axis. The
deck only tests short z widths, and the spine only tests the short y
widths of z-long obstacles. The terminals retain their exact labels. -/
theorem exists_protectedTwoSidedCombFamily_of_short_axes
    {κ ι ρ : Type} [Fintype κ] [Fintype ι]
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
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) + extraDeck.card + (Fintype.card ι : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hPrivateX : ∀ c t, t ∈ members c →
      site t 0 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) R T 0)
    (hPrivateY : ∀ c t, t ∈ members c →
      site t 1 ∉ blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) R T 1) :
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = site (order c j).val) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, (W c).level ∉ extraDeck) ∧
      ∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (R o).finsetCells)) := by
  classical
  let deck := obstacles.filter fun o => long o ≠ 2
  let spine := obstacles.filter fun o => long o = 2
  let termDeck := (Finset.univ : Finset ι).image fun t => site t 2
  let termSpine := (Finset.univ : Finset ι).image fun t => site t 1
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
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck ∪ termDeck := by
    by_cases hx : long o = 0
    · exact Or.inr (((hSmall deck o (Finset.mem_filter.mpr ⟨ho, by rw [hx]; decide⟩) 2).trans Finset.subset_union_left).trans Finset.subset_union_left)
    · exact Or.inl fun h => hPrivateX c t ht (hSmall _ o (Finset.mem_filter.mpr ⟨ho, hx⟩) 0 h)
  have hSpine (o : ρ) (ho : o ∈ obstacles) :
      blockedCohortMeshLabels ({o} : Finset ρ) R T 1 ⊆ badSpine ∪ termSpine ∨
      blockedCohortMeshLabels ({o} : Finset ρ) R T 2 ⊆ badDeck ∪ extraDeck ∪ termDeck := by
    by_cases hz : long o = 2
    · exact Or.inl ((hSmall spine o (Finset.mem_filter.mpr ⟨ho, hz⟩) 1).trans Finset.subset_union_left)
    · exact Or.inr (((hSmall deck o (Finset.mem_filter.mpr ⟨ho, hz⟩) 2).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have hTermDeck : termDeck.card ≤ Fintype.card ι := by
    simpa only [termDeck, Finset.card_univ] using
      Finset.card_image_le (f := fun t => site t 2) (s := (Finset.univ : Finset ι))
  have hTermSpine : termSpine.card ≤ Fintype.card ι := by
    simpa only [termSpine, Finset.card_univ] using
      Finset.card_image_le (f := fun t => site t 1) (s := (Finset.univ : Finset ι))
  have hDeckCount : (badDeck ∪ extraDeck ∪ termDeck).card ≤
      obstacles.card * width + extraDeck.card + Fintype.card ι :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hDeck _)) hTermDeck)
  have hSpineCount : (badSpine ∪ termSpine).card ≤ obstacles.card * width + Fintype.card ι :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hSp hTermSpine)
  obtain ⟨W, order, hSite, hInside, hDisj, hLevels, hAvoid⟩ := exists_protectedTwoSidedCombFamily
    n members site T hT grid hMembers hSites hSeparate hX obstacles R
    (badDeck ∪ extraDeck ∪ termDeck) (badSpine ∪ termSpine) deckLo deckHi spineLo spineHi
    (by have h := Int.ofNat_le.mpr hDeckCount; omega) (by have h := Int.ofNat_le.mpr hSpineCount; omega)
    hDeckGrid hSpineGrid
    (fun _ t _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    (fun _ t _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩))
    hRiser hElbow hSpine
  exact ⟨W, order, hSite, hInside, hDisj, fun c h =>
    (hLevels c).2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ h)), hAvoid⟩

/-- Place the genuine regular combs through the supplied terminal grid
sites. A native tube may touch a selected terminal but cannot meet the
comb. Each riser uses its private transverse label, and every deck
uses a coordinate away from the raw native boxes. -/
theorem exists_transverseTwoSidedCombFamily_avoidingLeads
    {κ ι ρ : Type} [Fintype κ] [Fintype ι]
    (e : Fin 3 ≃ Fin 3) (he₀ : e 0 = 1) (he₁ : e 1 = 2) (he₂ : e 2 = 0)
    (n : κ → ℕ) (members : κ → Finset ι) (q : ι → Site 3)
    (T : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3)
    (hMembers : ∀ c, (members c).card = n c + 1)
    (hSites : ∀ c t, t ∈ members c → reindexSite e (q t) ∈ grid.cells)
    (hSeparate : Pairwise fun c d => Disjoint (members c) (members d))
    (hX : Function.Injective (fun i => q i 1))
    (obstacles : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3) (width : ℕ)
    (hShort : ∀ o ∈ obstacles, ∀ j ≠ long o, (obstacle o).upper j - (obstacle o).lower j ≤ (width : ℤ))
    (leadIdx : Finset ι) (raw : ι → HalfOpenLatticeBox 3) (side : ι → Bool) (rawWidth : ℕ)
    (hRaw : ∀ p ∈ leadIdx, (raw p).upper 0 - (raw p).lower 0 ≤ (rawWidth : ℤ))
    (hLeadFit : ∀ p ∈ leadIdx, (raw p).lower 0 ≤ (placedGridRoom T (q p)).lower 0 ∧
      (placedGridRoom T (q p)).upper 0 ≤ (raw p).upper 0)
    (deckLo deckHi spineLo spineHi : ℤ)
    (hDeckRoom : deckLo + (Fintype.card κ : ℤ) + ((obstacles.card * width : ℕ) : ℤ) +
      ((leadIdx.card * rawWidth : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) + (Fintype.card ι : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hPrivateX : ∀ c t, t ∈ members c → q t 1 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) obstacle T 0)
    (hPrivateY : ∀ c t, t ∈ members c → q t 2 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) obstacle T 1) :
    let lead (p : ι) := nativeWideLeadTube (raw p) T (q p) (side p) false
    ∃ (W : ∀ c, TwoSidedCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
      (∀ c j, (W c).roomSite (PrivateCohortComb.terminal j) = reindexSite e (q (order c j).val)) ∧
      (∀ c, ((W c).physical T hT).arena ⊆
        (stretchedLatticeBox (fun _ z => z * gridPitch T) grid).finsetCells) ∧
      (Pairwise fun c d => Disjoint ((W c).physical T hT).arena ((W d).physical T hT).arena) ∧
      (∀ c, Disjoint ((W c).physical T hT).arena (obstacles.biUnion (fun o => (obstacle o).finsetCells))) ∧
      (∀ c p, p ∈ leadIdx → Disjoint ((W c).physical T hT).arena ((lead p).reindex e).finsetCells) := by
  intro lead
  let blocked := blockedCohortMeshLabels leadIdx raw T 0
  have hb : blocked.card ≤ leadIdx.card * rawWidth := blockedCohortMeshLabels_card_le leadIdx raw T rawWidth 0 hRaw
  have hInjective : Function.Injective (fun i => reindexSite e (q i) 0) := by
    simpa only [reindexSite_apply, he₀] using hX
  obtain ⟨W, order, hTerm, hInside, hApart, hDeck, hAvoid⟩ :=
    exists_protectedTwoSidedCombFamily_of_short_axes n members (fun i => reindexSite e (q i))
      T hT grid hMembers hSites hSeparate hInjective obstacles obstacle long width hShort blocked
      deckLo deckHi spineLo spineHi (by have h := Int.ofNat_le.mpr hb; omega) hSpineRoom hDeckGrid hSpineGrid
      (by simpa only [reindexSite_apply, he₀] using hPrivateX) (by simpa only [reindexSite_apply, he₁] using hPrivateY)
  refine ⟨W, order, hTerm, hInside, hApart, hAvoid, ?_⟩
  intro c p hp
  apply (W c).physical_disjoint_nativeWideLead T hT e he₀ he₁ he₂ leadIdx raw p hp (q p) (side p)
    (hLeadFit p hp) (hDeck c)
  intro j hj
  have hx : (W c).label j = q (order c j).val 1 := by
    simpa only [TwoSidedCohortComb.roomSite, PrivateCohortComb.terminal, reindexSite_apply, he₀]
      using congrFun (hTerm c j) 0
  have he := hX (hx.symm.trans hj)
  simpa only [he] using hTerm c j


end ContinuousRectangleTilings

