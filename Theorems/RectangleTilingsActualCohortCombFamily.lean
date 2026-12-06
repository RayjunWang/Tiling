import Theorems.RectangleTilingsAssignedRegularArrayRooms
import Theorems.RectangleTilingsActualCohortCombMembers

/-! Simultaneous physical combs for the entire exact event-tag inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- This order places the first regular riser in original coordinate
zero, transverse to the wide native delivery in coordinate two. -/
def cohortRoutingAxes : Fin 3 ≃ Fin 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

@[simp] theorem cohortRoutingAxes_zero : cohortRoutingAxes 0 = 1 := by decide
@[simp] theorem cohortRoutingAxes_one : cohortRoutingAxes 1 = 2 := by decide
@[simp] theorem cohortRoutingAxes_two : cohortRoutingAxes 2 = 0 := by decide

/-- Route every literal cohort with its actual old native endpoints
and one genuinely selected array room. The array compartment need
only have the displayed clear regular-grid space. -/
theorem exists_actualCohortCombFamily_withArrayRooms {ι ρ : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (T margin : ℕ) (hT : 0 < T) (grid : HalfOpenLatticeBox 3) :
    ∀ (native : Slot S level len start top → Site 3)
      (raw : Slot S level len start top → HalfOpenLatticeBox 3)
      (side : Slot S level len start top → Bool)
      (compartment : Cut S level len start top → HalfOpenLatticeBox 3)
      (I : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
      (width rawWidth : ℕ) (deckLo deckHi spineLo spineHi : ℤ),
    let e := cohortRoutingAxes
    let slots := (Finset.univ : Finset (Slot S level len start top))
    let cuts := (Finset.univ : Finset (Cut S level len start top))
    let banX := blockedCohortMeshLabels (I.filter fun p => long p ≠ 0) obstacle T 0
    let banY := blockedCohortMeshLabels (I.filter fun p => long p = 0) obstacle T 1
    let blocked (j : Fin 3) := if j = 1 then banX ∪ slots.image (fun t => native t 1) else if j = 2 then banY else ∅
    (Function.Injective fun t => native t 1) →
    (∀ t, reindexSite e (native t) ∈ grid.cells ∧ native t 0 < deckLo ∧ native t 2 < spineLo ∧
      native t 1 ∉ banX ∧ native t 2 ∉ banY) →
    (∀ t, (raw t).upper 0 - (raw t).lower 0 ≤ (rawWidth : ℤ) ∧
      (raw t).lower 0 ≤ (placedGridRoom T (native t)).lower 0 ∧
      (placedGridRoom T (native t)).upper 0 ≤ (raw t).upper 0) →
    (∀ o ∈ I, ∀ j ≠ long o, (obstacle o).upper j - (obstacle o).lower j ≤ (width : ℤ)) →
    (∀ z j, 2 * (margin : ℤ) + ((cuts.card : ℤ) + (blocked j).card + 3) * gridPitch T ≤
      (compartment z).upper j - (compartment z).lower j) →
    (∀ z (q : Site 3), (placedGridRoom T q).IsNestedIn (compartment z) →
      reindexSite e q ∈ grid.cells ∧ q 0 < deckLo ∧ q 2 < spineLo) →
    deckLo + (cuts.card : ℤ) + ((I.card * width : ℕ) : ℤ) + ((slots.card * rawWidth : ℕ) : ℤ) ≤ deckHi →
    spineLo + 1 + ((I.card * width : ℕ) : ℤ) ≤ spineHi →
    grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2 →
    grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1 →
    ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim native array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, PrivateCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
        (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite e (site (order z j).val)) ∧
        (∀ z j, (compartment z).lower j + (margin : ℤ) ≤ (placedGridRoom T (array z)).lower j ∧
          (placedGridRoom T (array z)).upper j + (margin : ℤ) ≤ (compartment z).upper j) ∧
        (∀ z, ((W z).physical T hT).arena ⊆
          (stretchedLatticeBox (fun _ t => t * gridPitch T) grid).finsetCells) ∧
        (Pairwise fun z u => Disjoint ((W z).physical T hT).arena ((W u).physical T hT).arena) ∧
        (∀ z, Disjoint ((W z).physical T hT).arena (I.biUnion fun p => (obstacle p).finsetCells)) ∧
        ∀ z t, Disjoint ((W z).physical T hT).arena ((nativeWideLeadTube (raw t) T (native t) (side t) false).reindex e).finsetCells := by
  classical
  intro native raw side compartment I obstacle long width rawWidth deckLo deckHi spineLo spineHi
    e slots cuts banX banY blocked hNat hNative hRaw hShort hSpace hComp hDeck hSpine hDeckGrid hSpineGrid
  obtain ⟨array, hArray, hBan, hArrayBounds, _⟩ :=
    exists_regularArrayRooms_in_assignedCompartments compartment T margin hT blocked
      (fun z j => by simpa only [cuts, Finset.card_univ] using hSpace z j)
  let n := fun z : Cut S level len start top => (groups S level len start top z).card
  let site : CohortTerminal S level len start top → Site 3 := Sum.elim native array
  let members := cohortCombMembers S level len start top
  let active := slots.image (Sum.inl : Slot S level len start top → CohortTerminal S level len start top)
  let allRaw := Sum.elim raw (fun _ : Cut S level len start top => grid)
  let allSide := Sum.elim side (fun _ : Cut S level len start top => false)
  have hArrayNest (z : Cut S level len start top) : (placedGridRoom T (array z)).IsNestedIn (compartment z) := by
    intro j
    have h := hArrayBounds z j
    have hTz : (0 : ℤ) ≤ T := Int.natCast_nonneg _
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    refine ⟨by omega, ?_, by omega⟩
    simp only [placedGridRoom]
    omega
  have hBannedX (z : Cut S level len start top) : array z 1 ∉ banX ∪ slots.image (fun t => native t 1) := by
    simpa only [blocked, if_true] using hBan z 1
  have hBannedY (z : Cut S level len start top) : array z 2 ∉ banY := by
    simpa only [blocked, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true] using hBan z 2
  have hBoth : Function.Injective fun t => site t 1 := by
    rintro (t | z) (u | v) he
    · exact congrArg Sum.inl (hNat he)
    · exact (hBannedX v (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, he⟩))).elim
    · exact (hBannedX z (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, he.symm⟩))).elim
    · exact congrArg Sum.inr (hArray he)
  have hSite (t : CohortTerminal S level len start top) : reindexSite e (site t) ∈ grid.cells ∧
      site t 0 < deckLo ∧ site t 2 < spineLo ∧ site t 1 ∉ banX ∧ site t 2 ∉ banY := by
    cases t with
    | inl t => exact hNative t
    | inr z =>
      obtain ⟨hIn, hBelow, hBefore⟩ := hComp z (array z) (hArrayNest z)
      exact ⟨hIn, hBelow, hBefore, fun h => hBannedX z (Finset.mem_union_left _ h), hBannedY z⟩
  have hActive (u : CohortTerminal S level len start top) (hu : u ∈ active) : ∃ t, u = Sum.inl t := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hu
    exact ⟨t, ht.symm⟩
  have hActiveCard : active.card = slots.card := Finset.card_image_of_injective _ Sum.inl_injective
  obtain ⟨W, order, hRead, hIn, hDis, hAvoid, hLead⟩ := exists_transverseRegularCombFamily_avoidingLeads
    e cohortRoutingAxes_zero cohortRoutingAxes_one cohortRoutingAxes_two n members site T hT grid
    (cohortCombMembers_card S level len start top) (fun _ t _ => (hSite t).1)
    (cohortCombMembers_pairwise S level len start top) hBoth I obstacle long width hShort active allRaw allSide rawWidth
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).1)
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).2)
    deckLo deckHi spineLo spineHi (by simpa only [hActiveCard, cuts, Finset.card_univ] using hDeck)
    hSpine hDeckGrid hSpineGrid (fun _ t _ => (hSite t).2.1) (fun _ t _ => (hSite t).2.2.1)
    (fun _ t _ => (hSite t).2.2.2.1) (fun _ t _ => (hSite t).2.2.2.2)
  exact ⟨array, W, order, hRead, hArrayBounds, hIn, hDis, hAvoid,
    fun z t => hLead z (.inl t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)⟩

end ContinuousRectangleTilings.LiteralCohortTags
