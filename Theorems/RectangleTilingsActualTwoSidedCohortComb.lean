import Theorems.RectangleTilingsProtectedTwoSidedCombFamily
import Theorems.RectangleTilingsTwoSidedCombShelves
import Theorems.RectangleTilingsActualProtectedCohortComb

/-! Place the literal event cohorts and their assigned array rooms with a two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 16000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

/-- Route every literal cohort with its actual old native endpoints
and one genuinely selected array room. The array compartment need
only have the displayed clear regular-grid space. -/
theorem exists_actualTwoSidedCohortCombFamily_withArrayRooms {ι ρ : Type}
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
    (∀ t, reindexSite e (native t) ∈ grid.cells ∧
      native t 1 ∉ banX ∧ native t 2 ∉ banY) →
    (∀ t, (raw t).upper 0 - (raw t).lower 0 ≤ (rawWidth : ℤ) ∧
      (raw t).lower 0 ≤ (placedGridRoom T (native t)).lower 0 ∧
      (placedGridRoom T (native t)).upper 0 ≤ (raw t).upper 0) →
    (∀ o ∈ I, ∀ j ≠ long o, (obstacle o).upper j - (obstacle o).lower j ≤ (width : ℤ)) →
    (∀ z j, 2 * (margin : ℤ) + ((cuts.card : ℤ) + (blocked j).card + 3) * gridPitch T ≤
      (compartment z).upper j - (compartment z).lower j) →
    (∀ z (q : Site 3), (placedGridRoom T q).IsNestedIn (compartment z) →
      reindexSite e q ∈ grid.cells) →
    deckLo + (cuts.card : ℤ) + ((I.card * width : ℕ) : ℤ) + ((slots.card * rawWidth : ℕ) : ℤ) + (Fintype.card (CohortTerminal S level len start top) : ℤ) ≤ deckHi →
    spineLo + 1 + ((I.card * width : ℕ) : ℤ) + (Fintype.card (CohortTerminal S level len start top) : ℤ) ≤ spineHi →
    grid.lower 2 ≤ deckLo ∧ deckHi ≤ grid.upper 2 →
    grid.lower 1 ≤ spineLo ∧ spineHi ≤ grid.upper 1 →
    ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim native array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, TwoSidedCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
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
      site t 1 ∉ banX ∧ site t 2 ∉ banY := by
    cases t with
    | inl t => exact hNative t
    | inr z =>
      exact ⟨hComp z (array z) (hArrayNest z), fun h => hBannedX z (Finset.mem_union_left _ h), hBannedY z⟩
  have hActive (u : CohortTerminal S level len start top) (hu : u ∈ active) : ∃ t, u = Sum.inl t := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hu
    exact ⟨t, ht.symm⟩
  have hActiveCard : active.card = slots.card := Finset.card_image_of_injective _ Sum.inl_injective
  obtain ⟨W, order, hRead, hIn, hDis, hAvoid, hLead⟩ := exists_transverseTwoSidedCombFamily_avoidingLeads
    e cohortRoutingAxes_zero cohortRoutingAxes_one cohortRoutingAxes_two n members site T hT grid
    (cohortCombMembers_card S level len start top) (fun _ t _ => (hSite t).1)
    (cohortCombMembers_pairwise S level len start top) hBoth I obstacle long width hShort active allRaw allSide rawWidth
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).1)
    (fun u hu => by obtain ⟨t, rfl⟩ := hActive u hu; exact (hRaw t).2)
    deckLo deckHi spineLo spineHi (by simpa only [hActiveCard, cuts, Finset.card_univ] using hDeck)
    hSpine hDeckGrid hSpineGrid (fun _ t _ => (hSite t).2.1) (fun _ t _ => (hSite t).2.2)
  exact ⟨array, W, order, hRead, hArrayBounds, hIn, hDis, hAvoid,
    fun z t => hLead z (.inl t) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)⟩


/-- Choose the interior decks, common spine, private array rooms and all actual
cohort combs. The input lead sites are the sites of the protected
selection and the obstacle list includes every frozen native room. -/
theorem exists_actualProtectedTwoSidedCohortComb {ι V ρ : Type} [Fintype V]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (mesh fat margin rawWidth stationaryWidth : ℕ)
    (hMesh : 0 < mesh)
    (raw : V → HalfOpenLatticeBox 3) (owner : Slot S level len start top → V)
    (old q : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3)
    (O : Finset ρ) (obstacle : ρ → HalfOpenLatticeBox 3) (long : ρ → Fin 3)
    (hRaw : ∀ v j, (raw v).upper j - (raw v).lower j ≤ (rawWidth : ℤ))
    (hShort : ∀ r ∈ O, ∀ j ≠ long r, (obstacle r).upper j - (obstacle r).lower j ≤ (stationaryWidth : ℤ))
    (hSame : ∀ i j, j ≠ (2 : Fin 3) → q i j = old i j)
    (hInj : Function.Injective fun i => q i 1)
    (hBan : ∀ i, old i 1 ∉ stationaryLeadBans O obstacle long mesh 1)
    (hRay : ∀ i, q i 2 ∉ blockedCohortMeshLabels Finset.univ raw mesh 2 ∧
      q i 2 ∉ blockedCohortMeshLabels (O.filter fun r => long r = 1) obstacle mesh 2)
    (hTang : ∀ i, (raw (owner i)).lower 0 ≤ (placedGridRoom mesh (q i)).lower 0 ∧
      (placedGridRoom mesh (q i)).upper 0 ≤ (raw (owner i)).upper 0) :
    let e := cohortRoutingAxes
    let I := (Finset.univ : Finset V).disjSum O
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let width := max rawWidth stationaryWidth
    let deck := nCuts + I.card * width + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + I.card * width + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let compliant (R : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + (fat : ℤ) + gridPitch mesh ≤ R.lower j ∧
        R.upper j + (fat : ℤ) + gridPitch mesh ≤ B.upper j
    (∀ j, 2 * (fat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ i, compliant (placedGridRoom mesh (q i))) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (margin : ℤ) + ((nCuts : ℤ) + (I.card * width + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ grid : HalfOpenLatticeBox 3,
      (∀ j, (B.reindex e).lower j + (fat : ℤ) ≤ grid.lower j * gridPitch mesh ∧
        grid.upper j * gridPitch mesh + (fat : ℤ) ≤ (B.reindex e).upper j) ∧
      ∃ array : Cut S level len start top → Site 3,
      let n (z : Cut S level len start top) := (groups S level len start top z).card
      let site : CohortTerminal S level len start top → Site 3 := Sum.elim q array
      let members := cohortCombMembers S level len start top
      ∃ (W : ∀ z, TwoSidedCohortComb (n z)) (order : ∀ z, Fin (n z + 1) ≃ ↥(members z)),
        (∀ z j, (W z).roomSite (PrivateCohortComb.terminal j) = reindexSite e (site (order z j).val)) ∧
        (∀ z j, (compartment z).lower j + (margin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
          (placedGridRoom mesh (array z)).upper j + (margin : ℤ) ≤ (compartment z).upper j) ∧
        (∀ z, ((W z).physical mesh hMesh).arena ⊆
          (stretchedLatticeBox (fun _ t => t * gridPitch mesh) grid).finsetCells) ∧
        (Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena) ∧
        (∀ z, Disjoint ((W z).physical mesh hMesh).arena (I.biUnion fun r =>
          ((Sum.elim raw obstacle r).reindex e).finsetCells)) ∧
        ∀ z t, Disjoint ((W z).physical mesh hMesh).arena
          ((nativeWideLeadTube (raw (owner t)) mesh (q t) (side t) false).reindex e).finsetCells := by
  classical
  intro e I nSlots nCuts width deck spine reserve compliant hAmbient hNative hComp hCompWidth
  let boxes := fun r => (Sum.elim raw obstacle r).reindex e
  let axis (r : V ⊕ ρ) := e.symm (nativeMixedObstacleAxis long r)
  let banX := blockedCohortMeshLabels (I.filter fun p => axis p ≠ 0) boxes mesh 0
  let banY := blockedCohortMeshLabels (I.filter fun p => axis p = 0) boxes mesh 1
  let slots := (Finset.univ : Finset (Slot S level len start top))
  let blocked (j : Fin 3) := if j = 1 then banX ∪ slots.image (fun t => q t 1) else if j = 2 then banY else ∅
  have hS (r : _) (hr : r ∈ I) (j : Fin 3) (hj : j ≠ axis r) :
      (boxes r).upper j - (boxes r).lower j ≤ (width : ℤ) :=
    nativeMixedRegistry_short_widths O raw obstacle long rawWidth stationaryWidth hRaw hShort r hr j hj
  have hX : banX.card ≤ I.card * width := by
    apply (blockedCohortMeshLabels_card_le _ boxes mesh width 0 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hr
    exact hS r hr 0 (Ne.symm hj)
  have hY : banY.card ≤ I.card * width := by
    apply (blockedCohortMeshLabels_card_le _ boxes mesh width 1 ?_).trans
      (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _))
    intro r hr
    obtain ⟨hr, hj⟩ := Finset.mem_filter.mp hr
    exact hS r hr 1 (by rw [hj]; decide)
  have hb (j : Fin 3) : (blocked j).card ≤ I.card * width + nSlots := by
    by_cases h₁ : j = 1
    · subst j
      simp only [blocked, if_true]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hX (by
        simpa only [slots, nSlots, Finset.card_univ] using Finset.card_image_le (f := fun t => q t 1) (s := slots)))
    · by_cases h₂ : j = 2
      · simp only [blocked, h₂, show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
        exact hY.trans (Nat.le_add_right _ _)
      · simp [blocked, h₁, h₂]
  obtain ⟨grid, hGrid, hCap, onGrid⟩ := exists_twoSidedCombGrid (B.reindex e) mesh fat
    (reserve ∘ e) hMesh (fun j => hAmbient (e j))
  have hPlaced (p : Site 3) (h : compliant (placedGridRoom mesh p)) :
      reindexSite e p ∈ grid.cells :=
    onGrid (reindexSite e p) (fun j => h (e j))
  refine ⟨grid, hGrid, ?_⟩
  apply exists_actualTwoSidedCohortCombFamily_withArrayRooms S level len start top mesh margin hMesh grid q (raw ∘ owner)
    side compartment I boxes axis width rawWidth (grid.upper 2 - (deck : ℤ)) (grid.upper 2)
    (grid.upper 1 - (spine : ℤ)) (grid.upper 1) hInj
  · intro t
    exact ⟨hPlaced (q t) (hNative t), nativeLead_labels_avoid_mixed_registry O raw obstacle long mesh (old t) (q t)
      (hSame t 1 (by decide)) (hBan t) (hRay t).1 (hRay t).2⟩
  · exact fun t => ⟨hRaw (owner t) 0, hTang t⟩
  · exact hS
  · intro z j
    change 2 * (margin : ℤ) + ((nCuts : ℤ) + (blocked j).card + 3) * gridPitch mesh ≤ _
    have hcard : ((blocked j).card : ℤ) ≤ (I.card * width + nSlots : ℕ) := Int.ofNat_le.mpr (hb j)
    have hp : 0 ≤ gridPitch mesh := by simp [gridPitch]
    have hh : (nCuts : ℤ) + (blocked j).card + 3 ≤ (nCuts : ℤ) + (I.card * width + nSlots : ℕ) + 3 := by
      omega
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hp)).trans (hCompWidth z j)
  · intro z p hp
    apply hPlaced p
    intro j
    have h := hComp z j
    have hn := hp j
    exact ⟨h.1.trans hn.1, by omega⟩
  · simp only [deck, nCuts, nSlots, Fintype.card_sum, Cut, Slot, Finset.card_univ, Fintype.card_coe, Nat.cast_add, Nat.cast_mul]
    omega
  · simp only [spine, nCuts, nSlots, Fintype.card_sum, Cut, Slot, Fintype.card_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    omega
  · exact ⟨by simpa [e, reserve] using hCap 2, le_rfl⟩
  · exact ⟨by simpa [e, reserve] using hCap 1, le_rfl⟩


end ContinuousRectangleTilings.LiteralCohortTags

