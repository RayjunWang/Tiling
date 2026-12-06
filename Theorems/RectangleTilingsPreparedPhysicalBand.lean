import Theorems.RectangleTilingsCohortPhysicalOverlay

/-! Extract the whole literal event-band construction from raw charge balance. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped BigOperators

/-- Round and allocate all actual physical endpoints in the band, and
positively compile all cohorts with a common scale. The returned exterior
is the literal untiled projected region, is proved neutral, and is the
only remaining tiling needed to close the entire band. -/
theorem exists_preparedPhysicalBand_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ lower upper scale fat margin room arrayBound exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ (T clearance minSpan width : ℕ) (_hT : 0 < T),
      max lower (max fat room) ≤ T → (M : ℕ) ∣ T → T ≤ minSpan →
      ∀ {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
        (F : ι → HalfOpenLatticeBox 3) (f : ι → Fin 3 → ℕ)
        (work ambient : HalfOpenLatticeBox 3) (originalStart : ℤ) (originalHeight : ℕ)
        (start : ℤ) (H : ℕ),
      2 * S.card ≤ N → originalStart ≤ start → start + (H : ℤ) ≤ originalStart + (originalHeight : ℤ) →
      0 < H → (M : ℕ) ∣ H →
      (∀ t ∈ S, (F t).IsNestedIn work) →
      (∀ t ∈ S, ∀ j, (F t).upper j - (F t).lower j = (f t j : ℤ)) →
      (∀ t ∈ S, ∀ j, f t j ≤ width) →
      (∀ t ∈ S, ∀ j, 3 * T + (N + 1) * (4 * T) + clearance ≤ f t j) →
      (∀ j, ambient.lower j ≤ work.lower j) →
      work.upper 0 + RectilinearNetworkSkeleton.gridPitch T ≤ ambient.upper 0 →
      work.upper 1 + 2 * RectilinearNetworkSkeleton.gridPitch T ≤ ambient.upper 1 →
      work.upper 2 + ((N : ℤ) + 1) * RectilinearNetworkSkeleton.gridPitch T ≤ ambient.upper 2 →
      let Q := ContinuousRectangleTilings.deleteAxisPalette P i
      let nativeBound := 2 * width + T + (M : ℕ)
      let budget := nativeBound + stackedEscapeExtra T minSpan N nativeBound
      let top := start + (H : ℤ)
      let Z := Cut S level len start top
      let n := groupExtra S level len start top
      let parked := (parkedBandPorts S start H level len).biUnion (fun t => (F t).finsetCells)
      (∀ j, ((2 * budget : ℕ) : ℤ) ≤ work.upper j - work.lower j) →
      (S : Set ι).Pairwise (fun t u => ∃ j : Fin 3,
        (F t).upper j + 2 * (budget : ℤ) ≤ (F u).lower j ∨
        (F u).upper j + 2 * (budget : ℤ) ≤ (F t).lower j) →
      (S : Set ι).PairwiseDisjoint (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells) →
      (S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells) ⊆
        extrudedRegion i originalStart originalHeight ambient.finsetCells) →
      finiteRegionCharge P (extrudedRegion i originalStart originalHeight ambient.finsetCells \
        S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t).finsetCells)) = 0 →
      (∀ z : Z, start + (lower : ℤ) ≤ z.val ∧ z.val + (upper : ℤ) ≤ top) →
      ∃ (L : ∀ z : Z, ProtectedNetworkLayout (PrivateCohortComb.Room (n z)) (PrivateCohortComb.Link (n z)) (T : ℤ))
        (B : ∀ z : Z, Fin (n z + 1) → CohortTerminalBranch (L z))
        (X : ∀ z : Z, ProtectedCohortExterior (L z) (B z))
        (piece : ∀ z : Z, PositiveCohortBandPiece P M i (X z) (PrivateCohortComb.spine 0)
          scale margin upper arrayBound exportBound start z.val H),
      let outside := (ambient.finsetCells \ parked) \ Finset.univ.biUnion (fun z => (X z).arena)
      let output := (Finset.univ : Finset Z).biUnion fun z =>
        literalTailRegion i z.val top (piece z).arrays.region ∪ (piece z).exports.region
      finiteRegionCharge Q outside = 0 ∧
      (∀ z, (X z).arena ⊆ ambient.finsetCells \ parked) ∧
      Pairwise (fun z w => Disjoint (X z).arena (X w).arena) ∧
      (∀ z, ∃ count ≤ 10 * N, ∃ boxes : Fin count → HalfOpenLatticeBox 3,
        (Finset.univ.biUnion fun j => (boxes j).finsetCells) = (X z).arena) ∧
      (FiniteRegionTiling Q outside →
        FiniteRegionTiling P (extrudedRegion i start H ambient.finsetCells \
          (physicalBandPunctures S i start H level len (fun t => (F t).finsetCells) ∪ output))) := by
  classical
  obtain ⟨D, _, makePrefill⟩ := exists_positivePhysicalBandPrefill_four hP M i hM
  obtain ⟨lower, upper, scale, fat, margin, room, K, k, hL, hU, hScale, hFat, hMod, makePieces⟩ :=
    hP.exists_positiveCohortBandPieces_four M i hM N
  refine ⟨max lower D, upper, scale, fat, margin, room, K, k, hL.trans_le (le_max_left _ _),
    hU, hScale, hFat, hMod, ?_⟩
  intro T clearance minSpan width hT hTmin hMT hSpan ι S level len F f work ambient originalStart originalHeight
    start H hSize hBefore hAfter hHpos hMH hIn hWidths hWidth hAperture hLow hHigh0 hHigh1 hHigh2
    Q nativeBound budget top Z n parked hRoom hGap hPrismDisj hRawFits hZero hCuts
  let I := Slot S level len start top
  let J := ↥S
  let gr := groups S level len start top
  let tPort (e : I) : J := ⟨port S level len start top e, (mem_tags.mp e.property).1⟩
  let tAxis := axis S level len start top
  have hIC : Fintype.card I ≤ N := by
    change Fintype.card ↥(tags S level len start top) ≤ N
    rw [Fintype.card_coe]
    exact (card_tags_le S level len start top).trans hSize
  have hJC : Fintype.card J ≤ N := by
    rw [Fintype.card_coe]
    omega
  have hZC : Fintype.card Z ≤ N := by
    change Fintype.card ↥(cuts S level len start top) ≤ N
    rw [Fintype.card_coe]
    exact Finset.card_image_le.trans ((card_tags_le S level len start top).trans hSize)
  have hTbound : max lower (max fat room) ≤ T := (max_le_max (le_max_left _ _) le_rfl).trans hTmin
  have hDT : D ≤ T := (le_max_right lower D).trans ((le_max_left _ _).trans hTmin)
  have hShelf : work.upper 2 + ((Fintype.card Z : ℤ) + 1) * RectilinearNetworkSkeleton.gridPitch T ≤ ambient.upper 2 := by
    have hz := Int.ofNat_le.mpr hZC
    have hp : 0 ≤ RectilinearNetworkSkeleton.gridPitch T := by simp [RectilinearNetworkSkeleton.gridPitch]
    have hm : ((Fintype.card Z : ℤ) + 1) ≤ (N : ℤ) + 1 := by omega
    have hh := mul_le_mul_of_nonneg_right hm hp
    omega
  obtain ⟨W, order, rounded, reverse, B, X, hArena, hApart, hChart, hLengths, hInputs, hStation, hPeriod,
      hCarrier, hCarrierDisj⟩ :=
    exists_stackedCohortFamily_from_physical_footprints M gr n tPort tAxis (F ∘ Subtype.val) (f ∘ Subtype.val)
      T clearance minSpan width N hT hSpan work ambient (group_card S level len start top)
      (groups_pairwiseDisjoint S level len start top) hIC hJC
      (axis_ne_vertical S level len start top)
      (fun z _ ht _ hu he => group_port_injOn S level len start top z ht hu (congrArg Subtype.val he))
      (fun t u he ht => axis_ne_of_same_port S level len start top t u he (congrArg Subtype.val ht))
      (fun t j => hWidths t.val t.property j) (fun t j => hWidth t.val t.property j)
      (fun t => hIn t.val t.property) (fun t j => hAperture t.val t.property j)
      hLow hHigh0 hHigh1 hShelf hRoom (fun t u hne => hGap t.property u.property (fun he => hne (Subtype.ext he)))
  let src (z : Z) (j : Fin (n z + 1)) := (order z j).val
  let L (z : Z) := (W z).physicalWithEntrances T hT (tAxis ∘ src z)
    (fun j => reverse (tPort (src z j)) (tAxis (src z j)))
  let rad (t : ι) (j : Fin 3) := if ht : t ∈ S then rounded ⟨t, ht⟩ j else 0
  let sign (t : ι) (j : Fin 3) := if ht : t ∈ S then reverse ⟨t, ht⟩ j else false
  let anchor (t : ι) := openCornerAnchor (F t) (sign t)
  let A (t : ι) := openCornerArenas (anchor t) (sign t) (f t) (rad t)
  let C (t : ι) := (A t).carrier.finsetCells
  let footprint (t : ι) := (F t).finsetCells
  have hrad (t : J) : rad t.val = rounded t := by funext j; simp [rad, t.property]
  have hsign (t : J) : sign t.val = reverse t := by funext j; simp [sign, t.property]
  have hF (t : ι) (ht : t ∈ S) : (A t).footprint = F t :=
    openCornerArenas_recovers_footprint _ _ _ _ (hWidths t ht)
  have hLen (t : ι) (ht : t ∈ S) (j : Fin 3) : f t j ≤ rad t j ∧ (M : ℕ) ∣ rad t j := by
    rw [show rad t = rounded ⟨t, ht⟩ from hrad ⟨t, ht⟩]
    exact ⟨(Nat.le_add_right _ _).trans (hLengths ⟨t, ht⟩ j).2, (hLengths ⟨t, ht⟩ j).1⟩
  have hCP (t : ι) (ht : t ∈ S) : (A t).Partitions :=
    openCornerArenas_partitions _ _ _ _ (fun j => (hLen t ht j).1)
  have hFsub (t : ι) (ht : t ∈ S) : footprint t ⊆ C t := by
    have hs := (hCP t ht).footprint_inCarrier
    rwa [hF t ht] at hs
  have hC' (t : J) : C t.val =
      (openCornerArenas (openCornerAnchor (F t.val) (reverse t)) (reverse t) (f t.val) (rounded t)).carrier.finsetCells := by
    simp only [C, A, anchor, hrad, hsign]
  have hFitCar (t : ι) (ht : t ∈ S) : C t ⊆ ambient.finsetCells := by
    rw [show C t = _ from hC' ⟨t, ht⟩]
    refine (hCarrier ⟨t, ht⟩).trans ?_
    intro u hu
    have hw := (work.mem_finsetCells_iff u).mp hu
    apply (ambient.mem_finsetCells_iff u).mpr
    intro j
    have hu' : work.upper j ≤ ambient.upper j := by
      have hp : 0 ≤ RectilinearNetworkSkeleton.gridPitch T := by simp [RectilinearNetworkSkeleton.gridPitch]
      fin_cases j <;> first
      | exact (le_add_of_nonneg_right hp).trans hHigh0
      | exact (le_add_of_nonneg_right (by positivity)).trans hHigh1
      | exact (le_add_of_nonneg_right (by positivity)).trans hHigh2
    exact ⟨(hLow j).trans (hw j).1, (hw j).2.trans_le hu'⟩
  have hCarDisj : (S : Set ι).PairwiseDisjoint C := by
    intro t ht u hu he
    change Disjoint (C t) (C u)
    rw [show C t = _ from hC' ⟨t, ht⟩, show C u = _ from hC' ⟨u, hu⟩]
    exact hCarrierDisj (fun h => he (congrArg Subtype.val h))
  have hB (z : Z) (j : Fin (n z + 1)) : (B z j).input =
      if (src z j).val.2 then footprint (src z j).val.1 else C (src z j).val.1 \ footprint (src z j).val.1 := by
    let t := tPort (src z j)
    have h := hInputs z j
    change (B z j).input = (if tAxis (src z j) = 0 then (F t.val).finsetCells else
      (openCornerArenas (openCornerAnchor (F t.val) (reverse t)) (reverse t) (f t.val) (rounded t)).gTerminal) at h
    rw [← hsign t, ← hrad t] at h
    change (B z j).input = (if tAxis (src z j) = 0 then (F t.val).finsetCells else (A t.val).gTerminal) at h
    rw [(hCP t.val t.property).gTerminal_eq, hF t.val t.property] at h
    cases hs : (src z j).val.2 <;> simpa [tAxis, axis, hs, t, tPort, port, footprint, C] using h
  have hExact (z : Z) : (X z).physicalInput = cohortPrefixBase S level len start top footprint C z :=
    cohortPrefixBase_eq_reindexed S level len start top footprint C z (order z) (fun j => (B z j).input) (hB z)
  have hInputCharge (z : Z) : finiteRegionCharge Q (X z).physicalInput = 0 := by
    rw [hExact]
    have hh := group_signed_eq_zero_of_original_region S level len start top i originalStart originalHeight
      ambient.finsetCells F hBefore hAfter hPrismDisj hRawFits hZero z
    have hd : (gr z : Set I).PairwiseDisjoint (fun t => if t.val.2 then footprint t.val.1 else C t.val.1 \ footprint t.val.1) := by
      intro t ht u hu hne
      have hport := group_port_injOn S level len start top z
      have hne' : t.val.1 ≠ u.val.1 := fun he => hne (hport ht hu he)
      have hsub (t : I) : (if t.val.2 then footprint t.val.1 else C t.val.1 \ footprint t.val.1) ⊆ C t.val.1 := by
        split
        · exact hFsub _ (mem_tags.mp t.property).1
        · exact Finset.sdiff_subset
      exact (hCarDisj (mem_tags.mp t.property).1 (mem_tags.mp u.property).1 hne').mono (hsub t) (hsub u)
    unfold cohortPrefixBase finiteRegionCharge
    rw [Finset.sum_biUnion hd]
    change (∑ t ∈ gr z, finiteRegionCharge Q
      (if t.val.2 then footprint t.val.1 else C t.val.1 \ footprint t.val.1)) = 0
    convert hh using 1
    apply Finset.sum_congr rfl
    intro t ht
    have hmem := (mem_tags.mp t.property).1
    have h0 := (openCornerArenas_projectedNeutral hP M hM i (anchor t.val.1) (sign t.val.1)
      (f t.val.1) (rad t.val.1) (fun j => (hLen _ hmem j).1) (fun j => (hLen _ hmem j).2)).1
    change finiteRegionCharge Q (C t.val.1) = 0 at h0
    cases ht' : t.val.2
    · simp only [axis, ht', Bool.false_eq_true, ↓reduceIte, port]
      rw [finiteRegionCharge_sdiff_of_subset _ _ _ (hFsub _ hmem), h0, zero_sub]
      rfl
    · simp [ht', axis, port, footprint, Q]
  have hCount (z : Z) : n z + 1 ≤ N := by
    rw [← group_card S level len start top z]
    exact (Finset.card_le_univ _).trans hIC
  have hnCut (z : Z) : start + (lower : ℤ) ≤ z.val :=
    (by exact_mod_cast Nat.le_max_left lower D : (lower : ℤ) ≤ max lower D) |>
      fun h => by have hh := (hCuts z).1; omega
  obtain ⟨piece⟩ := makePieces n T hT hTbound hCount W (fun z => tAxis ∘ src z)
    (fun z j => reverse (tPort (src z j)) (tAxis (src z j))) B X hChart
    (fun z => (hPeriod hMT z).2 lower ((le_max_left _ _).trans hTbound))
    (fun z => (hPeriod hMT z).1) hInputCharge start (fun z : Z => z.val) H hMH hnCut
    (fun z => (hCuts z).2)
  have hParked (z : Z) : Disjoint (X z).arena parked := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hv
    have htS := (Finset.mem_filter.mp ht).1
    exact Finset.disjoint_left.mp (hStation z ⟨t, htS⟩
      (fun e _ he => no_endingTag_of_parkedBandPort S start H level len ht e (congrArg Subtype.val he))) hu hv
  have hCombined (z : Z) : (X z).arena ⊆ ambient.finsetCells \ parked := by
    intro u hu
    exact Finset.mem_sdiff.mpr ⟨hArena z hu, fun hv => Finset.disjoint_left.mp (hParked z) hu hv⟩
  obtain ⟨hParkSub, hParkCharge⟩ := parkedBandPorts_charge_eq_ambient i S level len footprint originalStart originalHeight
    ambient.finsetCells start H (by
      have hH : (0 : ℤ) < H := Int.ofNat_lt.mpr hHpos
      omega) hAfter hRawFits hZero
  let outside := (ambient.finsetCells \ parked) \ Finset.univ.biUnion (fun z => (X z).arena)
  have hOutside : finiteRegionCharge Q outside = 0 := by
    have hAQ (z : Z) : finiteRegionCharge Q (X z).arena = 0 := by
      apply finiteRegionCharge_projected_zero_of_period_zero (hP.deleteAxisPalette i) M ?_ _ (hPeriod hMT z).1
      intro R hR j
      obtain ⟨R', hR', rfl⟩ := Finset.mem_image.mp hR
      exact hM R' hR' (i.succAbove j)
    have hAll : finiteRegionCharge Q (Finset.univ.biUnion (fun z => (X z).arena)) = 0 := by
      unfold finiteRegionCharge
      rw [Finset.sum_biUnion (fun _ _ _ _ he => hApart he)]
      exact Finset.sum_eq_zero (fun z _ => hAQ z)
    have hAllSub : Finset.univ.biUnion (fun z => (X z).arena) ⊆ ambient.finsetCells \ parked := by
      intro u hu
      obtain ⟨z, _, h⟩ := Finset.mem_biUnion.mp hu
      exact hCombined z h
    unfold outside
    rw [finiteRegionCharge_sdiff_of_subset _ _ _ hAllSub, finiteRegionCharge_sdiff_of_subset _ _ _ hParkSub,
      hAll, hParkCharge, sub_self, sub_zero]
  obtain ⟨hPre, hPreSub, hPreDisj⟩ := makePrefill S start H level len anchor sign f rad ambient.finsetCells
    hCarDisj hFitCar hLen (fun t ht hlen hlo hhi => by
      let e : I := ⟨(t, false), mem_tags.mpr ⟨ht, hlen, hlo, hhi⟩⟩
      let z : Z := ⟨level t, Finset.mem_image.mpr ⟨e.val, e.property, rfl⟩⟩
      have hw := hAperture t ht 0
      have hz := (hCuts z).1
      change start + (max lower D : ℕ) ≤ level t at hz
      exact ⟨by omega, by have hD' : (D : ℤ) ≤ max lower D := Int.ofNat_le.mpr (le_max_right _ _); omega⟩)
  have hPreDisj' : Disjoint (physicalBandPrefill S i start H level len C)
      (physicalBandPunctures S i start H level len footprint) := by
    have h : physicalBandPunctures S i start H level len (fun t => (A t).footprint.finsetCells) =
        physicalBandPunctures S i start H level len footprint := by
      apply Finset.biUnion_congr rfl
      intro t ht
      change extrudedRegion i (level t) (len t) (A t).footprint.finsetCells ∩
        extrudedRegion i start H (A t).footprint.finsetCells =
        extrudedRegion i (level t) (len t) (F t).finsetCells ∩ extrudedRegion i start H (F t).finsetCells
      rw [hF t ht]
    exact h ▸ hPreDisj
  refine ⟨L, B, X, piece, hOutside, hCombined, hApart, ?_, ?_⟩
  · intro z
    obtain ⟨count, hc, boxes, hEq⟩ := (X z).exists_arena_boxEnumeration
      (fun t => Classical.choice (hChart z t))
    refine ⟨count, hc.trans ?_, boxes, hEq⟩
    have h := hCount z
    simp [PrivateCohortComb.Room, PrivateCohortComb.Link]
    omega
  · intro hEx
    exact assemble_compiledPhysicalBand_four M i S start H level len footprint C ambient.finsetCells hFsub T hT
      scale margin upper K k (fun R hr => (hM R hr i).trans hMH) L B X hExact hCombined hApart hPre hPreSub hPreDisj' hEx piece

end ContinuousRectangleTilings.LiteralCohortTags
