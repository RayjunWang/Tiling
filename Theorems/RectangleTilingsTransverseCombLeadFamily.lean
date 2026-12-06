import Theorems.RectangleTilingsRegularCombShortObstacles
import Theorems.RectangleTilingsNativeLeadCombClearance
import Theorems.RectangleTilingsPhysicalNetworkAxes

/-! Simultaneous combs avoid their own and foreign native tubes. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Place the genuine regular combs through the supplied terminal grid
sites. A native tube may touch a selected terminal but cannot meet the
comb. Each riser uses its private transverse label, and every deck
uses a coordinate away from the raw native boxes. -/
theorem exists_transverseRegularCombFamily_avoidingLeads
    {κ ι ρ : Type} [Fintype κ]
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
      ((leadIdx.card * rawWidth : ℕ) : ℤ) ≤ deckHi)
    (hSpineRoom : spineLo + 1 + ((obstacles.card * width : ℕ) : ℤ) ≤ spineHi)
    (hDeckGrid : grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2)
    (hSpineGrid : grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1)
    (hBelow : ∀ c t, t ∈ members c → q t 0 < deckLo)
    (hBefore : ∀ c t, t ∈ members c → q t 2 < spineLo)
    (hPrivateX : ∀ c t, t ∈ members c → q t 1 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o ≠ 0) obstacle T 0)
    (hPrivateY : ∀ c t, t ∈ members c → q t 2 ∉
      blockedCohortMeshLabels (obstacles.filter fun o => long o = 0) obstacle T 1) :
    let lead (p : ι) := nativeWideLeadTube (raw p) T (q p) (side p) false
    ∃ (W : ∀ c, PrivateCohortComb (n c)) (order : ∀ c, Fin (n c + 1) ≃ ↥(members c)),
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
    exists_protectedRegularCombFamily_of_short_axes_withDeckBan n members (fun i => reindexSite e (q i))
      T hT grid hMembers hSites hSeparate hInjective obstacles obstacle long width hShort blocked
      deckLo deckHi spineLo spineHi (by have h := Int.ofNat_le.mpr hb; omega) hSpineRoom hDeckGrid hSpineGrid
      (by simpa only [reindexSite_apply, he₂] using hBelow) (by simpa only [reindexSite_apply, he₁] using hBefore)
      (by simpa only [reindexSite_apply, he₀] using hPrivateX) (by simpa only [reindexSite_apply, he₁] using hPrivateY)
  refine ⟨W, order, hTerm, hInside, hApart, hAvoid, ?_⟩
  intro c p hp
  apply (W c).physical_disjoint_nativeWideLead T hT e he₀ he₁ he₂ leadIdx raw p hp (q p) (side p)
    (hLeadFit p hp) (hDeck c)
  intro j hj
  have hx : (W c).label j = q (order c j).val 1 := by
    simpa only [PrivateCohortComb.roomSite, PrivateCohortComb.terminal, reindexSite_apply, he₀]
      using congrFun (hTerm c j) 0
  have he := hX (hx.symm.trans hj)
  simpa only [he] using hTerm c j

end ContinuousRectangleTilings
