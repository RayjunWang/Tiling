import Theorems.RectangleTilingsStackedCohortFamily
import Theorems.RectangleTilingsCohortCommonExterior

/-! Positive local pieces of a common periodic physical event band. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- One exact converter in a complete event band, retaining its cut,
actual output atom inventory, and all of its final-face exports. -/
structure PositiveCohortBandPiece {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    {g : ℤ} {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
    (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) (X : ProtectedCohortExterior L branch) (cap : V)
    (scale margin upper arrayBound exportBound : ℕ) (start cut : ℤ) (height : ℕ) where
  arrays : PhysicalCohortArrayPattern P M i X.physicalInput (L.roomCore cap) scale margin
    (cut - start).toNat arrayBound
  exports : GroupedArrayTopExports P M i upper exportBound cut (start + (height : ℤ)) (X.inner \ arrays.region)
  positive : FiniteRegionTiling P (extrudedRegion i start height X.arena \
    ((literalPrefixRegion i start cut X.physicalInput ∪
      literalTailRegion i cut (start + (height : ℤ)) arrays.region) ∪ exports.region))

theorem PositiveCohortBandPiece.literalTail_eq_arrayOutputTail
    {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
    {V E I : Type} [Fintype V] [Fintype E] [Fintype I] {g : ℤ}
    {L : ProtectedNetworkLayout V E g} {branch : I → CohortTerminalBranch L}
    {X : ProtectedCohortExterior L branch} {cap : V}
    {scale margin upper arrayBound exportBound : ℕ} {start cut : ℤ} {height : ℕ}
    (piece : PositiveCohortBandPiece P M i X cap scale margin upper arrayBound exportBound start cut height)
    (hCut : start ≤ cut ∧ cut ≤ start + (height : ℤ)) :
    literalTailRegion i cut (start + (height : ℤ)) piece.arrays.region =
      arrayOutputTail Finset.univ i scale start height piece.arrays.array := by
  have hFront : ((cut - start).toNat : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hCut.1)
  have hFrontFit : (cut - start).toNat ≤ height := by
    exact Int.ofNat_le.mp (by rw [hFront]; omega)
  have he : start + ((cut - start).toNat : ℤ) = cut := by omega
  have h := row_literalTail_eq i scale height start piece.arrays.array piece.arrays.height hFrontFit
  change literalTailRegion i (start + ((cut - start).toNat : ℤ)) (start + (height : ℤ)) piece.arrays.region = _ at h
  rw [← congrArg (fun h => literalTailRegion i h (start + (height : ℤ)) piece.arrays.region) he]
  exact h

/-- The union of independently cut cohort tails is the single indexed
inventory used by phase-matched joins. -/
theorem PositiveCohortBandPiece.familyTail_eq_arrayOutputTail
    {P : Finset (Box 4)} {M : ℕ+} {i : Fin 4}
    {C : Type} [Fintype C] (n : C → ℕ) {T : ℕ}
    {L : ∀ c, ProtectedNetworkLayout (PrivateCohortComb.Room (n c)) (PrivateCohortComb.Link (n c)) (T : ℤ)}
    {branch : ∀ c, Fin (n c + 1) → CohortTerminalBranch (L c)}
    (X : ∀ c, ProtectedCohortExterior (L c) (branch c))
    {scale margin upper arrayBound exportBound : ℕ} {start : ℤ} {cut : C → ℤ} {height : ℕ}
    (piece : ∀ c, PositiveCohortBandPiece P M i (X c) (PrivateCohortComb.spine 0)
      scale margin upper arrayBound exportBound start (cut c) height)
    (hCut : ∀ c, start ≤ cut c ∧ cut c ≤ start + (height : ℤ)) :
    (Finset.univ.biUnion fun c => literalTailRegion i (cut c) (start + (height : ℤ)) (piece c).arrays.region) =
      arrayOutputTail (Finset.univ : Finset ((c : C) × Fin (piece c).arrays.count)) i scale start height
        (fun x => (piece x.1).arrays.array x.2) := by
  classical
  simp_rw [fun c => (piece c).literalTail_eq_arrayOutputTail (hCut c)]
  ext u
  simp only [arrayOutputTail, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, t, h⟩
    exact ⟨⟨c, t⟩, h⟩
  · rintro ⟨⟨c, t⟩, h⟩
    exact ⟨c, t, h⟩

/-- For every cohort in the simultaneous chart, choose the actual output
arrays and final-face exports. A common scale and numerical bounds depend
only on the original palette and the maximum number of terminals. -/
theorem TwoAxisCondition.exists_positiveCohortBandPieces_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (N : ℕ) :
    ∃ lower upper scale fat margin room arrayBound exportBound : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < scale ∧ 0 < fat ∧ Nat.ModEq (M : ℕ) scale 1 ∧
      ∀ {C : Type} (n : C → ℕ) (T : ℕ) (hT : 0 < T),
      max lower (max fat room) ≤ T → (∀ c, n c + 1 ≤ N) →
      ∀ (W : ∀ c, PrivateCohortComb (n c))
        (axis : ∀ c, Fin (n c + 1) → Fin 3) (side : ∀ c, Fin (n c + 1) → Bool),
      let L (c : C) := (W c).physicalWithEntrances T hT (axis c) (side c)
      ∀ (branch : ∀ c, Fin (n c + 1) → CohortTerminalBranch (L c))
        (X : ∀ c, ProtectedCohortExterior (L c) (branch c)),
      (∀ c t, Nonempty (CohortInputBoxChart T (branch c t).input (branch c t).window)) →
      (∀ c, Nonempty (CohortCoreCover M lower (X c).lowerCore)) →
      (∀ c, finiteRegionCharge (periodPalette M) (X c).arena = 0) →
      (∀ c, finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) (X c).physicalInput = 0) →
      ∀ (start : ℤ) (cut : C → ℤ) (height : ℕ), (M : ℕ) ∣ height →
      (∀ c, start + (lower : ℤ) ≤ cut c) →
      (∀ c, cut c + (upper : ℤ) ≤ start + (height : ℤ)) →
      Nonempty (∀ c, PositiveCohortBandPiece P M i (X c) (PrivateCohortComb.spine 0)
        scale margin upper arrayBound exportBound start (cut c) height) := by
  let shellBound := 26 * (3 * N) + 8 * (3 * N) + 16 * N
  let coreBound := 7 * (3 * N) + (3 * N) + 4 * N
  obtain ⟨lower, upper, scale, fat, margin, room, K, bound, hL, hU, hSc, hFat, hScale, compile⟩ :=
    hP.exists_uniform_positiveCohort_of_balanced_charts M i hM N shellBound coreBound
  refine ⟨lower, upper, scale, fat, margin, room, K, bound, hL, hU, hSc, hFat, hScale, ?_⟩
  intro C n T hT hHeight hN W axis side L branch X hChart hCore hArena hInput start cut height hH hBefore hAfter
  have roomCount (c : C) : Fintype.card (PrivateCohortComb.Room (n c)) ≤ 3 * N := by
    have h := hN c
    simp [PrivateCohortComb.Room]
    omega
  have linkCount (c : C) : Fintype.card (PrivateCohortComb.Link (n c)) ≤ 3 * N := by
    have h := hN c
    simp [PrivateCohortComb.Link]
    omega
  have termCount (c : C) : Fintype.card (Fin (n c + 1)) ≤ N := by simpa only [Fintype.card_fin] using hN c
  have produce (c : C) :
      Nonempty (PositiveCohortBandPiece P M i (X c) (PrivateCohortComb.spine 0)
        scale margin upper K bound start (cut c) height) := by
    let chart (t : Fin (n c + 1)) := Classical.choice (hChart c t)
    have hS := (X c).slot_card_le (Int.ofNat_lt.mpr hT)
    have hC := (X c).upper_slot_card_le chart
    have hS' : Fintype.card (X c).Slot ≤ shellBound := hS.trans
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 (roomCount c))
        (Nat.mul_le_mul_left 8 (linkCount c))) (Nat.mul_le_mul_left 16 (termCount c)))
    have hC' : Fintype.card ((X c).UpperSlot chart) ≤ coreBound := hC.trans
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 (roomCount c)) (linkCount c))
        (Nat.mul_le_mul_left 4 (termCount c)))
    have hRoom : ∀ j, (room : ℤ) ≤ ((L c).roomCore (PrivateCohortComb.spine 0)).upper j -
        ((L c).roomCore (PrivateCohortComb.spine 0)).lower j := by
      intro j
      change (room : ℤ) ≤
        (RectilinearNetworkSkeleton.placedGridCore T ((W c).roomSite (PrivateCohortComb.spine 0))).upper j -
          (RectilinearNetworkSkeleton.placedGridCore T ((W c).roomSite (PrivateCohortComb.spine 0))).lower j
      have h := Int.ofNat_le.mpr ((le_max_right fat room).trans ((le_max_right lower _).trans hHeight))
      simp only [RectilinearNetworkSkeleton.placedGridCore]
      omega
    obtain ⟨a, r, fill⟩ := compile (X c) chart (termCount c) hS' hC'
      (Int.ofNat_le.mpr ((le_max_left fat room).trans ((le_max_right lower _).trans hHeight)))
      (PrivateCohortComb.spine 0) (PrivateCohortComb.spine 0)
      ((W c).physicalWithEntrances_connected T hT (axis c) (side c)) hRoom start (cut c) height
      (hBefore c) (hAfter c) hH (Classical.choice (hCore c)) (hInput c) (hArena c)
    exact ⟨⟨a, r, fill⟩⟩
  exact ⟨fun c => Classical.choice (produce c)⟩

/-- Tile one literal band on the original ambient after constructing its
common projected exterior. All stationary columns and the independently
chosen input prefixes, output tails, and ports are the exact omissions. -/
theorem PositiveCohortBandPiece.assemble {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    {C : Type} [Fintype C] (n : C → ℕ) (T : ℕ) (hT : 0 < T)
    {L : ∀ c, ProtectedNetworkLayout (PrivateCohortComb.Room (n c)) (PrivateCohortComb.Link (n c)) (T : ℤ)}
    {branch : ∀ c, Fin (n c + 1) → CohortTerminalBranch (L c)}
    (X : ∀ c, ProtectedCohortExterior (L c) (branch c))
    (scale margin upper arrayBound exportBound : ℕ) (start : ℤ) (cut : C → ℤ) (height : ℕ)
    (piece : ∀ c, PositiveCohortBandPiece P M i (X c) (PrivateCohortComb.spine 0)
      scale margin upper arrayBound exportBound start (cut c) height)
    (ambient parked : Finset (Site 3))
    (hIn : ∀ c, (X c).arena ⊆ ambient \ parked)
    (hApart : Pairwise fun c d => Disjoint (X c).arena (X d).arena)
    (hCut : ∀ c, start ≤ cut c ∧ cut c ≤ start + (height : ℤ))
    (hRepeat : ∀ R ∈ P, (R i : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P i)
      ((ambient \ parked) \ Finset.univ.biUnion (fun c => (X c).arena))) :
    let omitted (c : C) := (literalPrefixRegion i start (cut c) (X c).physicalInput ∪
      literalTailRegion i (cut c) (start + (height : ℤ)) (piece c).arrays.region) ∪ (piece c).exports.region
    FiniteRegionTiling P (extrudedRegion i start height ambient \
      (extrudedRegion i start height parked ∪ Finset.univ.biUnion omitted)) := by
  intro omitted
  have hT' : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
  have hInner (c : C) : (X c).inner ⊆ (X c).arena := by
    rw [← ((X c).partition hT').2]
    exact Finset.subset_union_right
  have hInput (c : C) : (X c).physicalInput ⊆ (X c).arena := by
    have h := hInner c
    rw [(X c).inner_eq_physicalInput_union_lowerCore] at h
    exact Finset.subset_union_left.trans h
  have hOut (c : C) : (piece c).arrays.region ⊆ (X c).arena := by
    have h : (L c).innerNetwork ⊆ (X c).inner := by
      rw [(X c).inner_eq_physicalInput_union_lowerCore]
      exact Finset.subset_union_left.trans Finset.subset_union_right
    exact (piece c).arrays.region_subset_room.trans
      (((L c).roomCore_subset_innerNetwork _).trans (h.trans (hInner c)))
  have hPort (c : C) : (piece c).exports.region ⊆ extrudedRegion i start height (X c).arena := by
    intro u hu
    have h := (mem_extrudedRegion _ _ _ _ u).mp ((piece c).exports.contained hu)
    have hRight : ((start + (height : ℤ) - cut c).toNat : ℤ) = start + (height : ℤ) - cut c :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hCut c).2)
    change cut c ≤ u i ∧ u i < cut c + ((start + (height : ℤ) - cut c).toNat : ℤ) ∧
      i.removeNth u ∈ (X c).inner \ (piece c).arrays.region at h
    rw [hRight] at h
    exact (mem_extrudedRegion _ _ _ _ u).mpr
      ⟨(hCut c).1.trans h.1, by omega, hInner c (Finset.mem_sdiff.mp h.2.2).1⟩
  have h := literalCohortConverters_assemble i start height Finset.univ (ambient \ parked)
    (fun c => (X c).arena) (fun c => (X c).physicalInput) (fun c => (piece c).arrays.region) cut
    (fun c => (piece c).exports.region)
    (fun c _ => hIn c) (fun _ _ _ _ he => hApart he) (fun c _ => hInput c) (fun c _ => hOut c)
    (fun c _ => hCut c) (fun c _ => hPort c) hRepeat hExterior (fun c _ => (piece c).positive)
  change FiniteRegionTiling P (extrudedRegion i start height (ambient \ parked) \ Finset.univ.biUnion omitted) at h
  rw [extrudedRegion_sdiff_set] at h
  convert h using 1
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- All compiled output tails and side ports avoid the exact input and
stationary omissions, including when two literal cuts are consecutive. -/
theorem PositiveCohortBandPiece.output_disjoint_prefixes_and_stationary
    {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    {C : Type} [Fintype C] (n : C → ℕ) (T : ℕ) (hT : 0 < T)
    {L : ∀ c, ProtectedNetworkLayout (PrivateCohortComb.Room (n c)) (PrivateCohortComb.Link (n c)) (T : ℤ)}
    {branch : ∀ c, Fin (n c + 1) → CohortTerminalBranch (L c)}
    (X : ∀ c, ProtectedCohortExterior (L c) (branch c))
    (scale margin upper arrayBound exportBound : ℕ) (start : ℤ) (cut : C → ℤ) (height : ℕ)
    (piece : ∀ c, PositiveCohortBandPiece P M i (X c) (PrivateCohortComb.spine 0)
      scale margin upper arrayBound exportBound start (cut c) height)
    (parked : Finset (Site 3))
    (hPark : ∀ c, Disjoint (X c).arena parked)
    (hApart : Pairwise fun c d => Disjoint (X c).arena (X d).arena)
    (hCut : ∀ c, start ≤ cut c) :
    let prefixes := Finset.univ.biUnion (fun c => literalPrefixRegion i start (cut c) (X c).physicalInput)
    let outputs := Finset.univ.biUnion fun c =>
      literalTailRegion i (cut c) (start + (height : ℤ)) (piece c).arrays.region ∪ (piece c).exports.region
    Disjoint (prefixes ∪ extrudedRegion i start height parked) outputs := by
  intro prefixes outputs
  have hInner (c : C) : (X c).inner ⊆ (X c).arena := by
    rw [← ((X c).partition (Int.ofNat_lt.mpr hT)).2]
    exact Finset.subset_union_right
  have hInput (c : C) : (X c).physicalInput ⊆ (X c).arena := by
    have h := hInner c
    rw [(X c).inner_eq_physicalInput_union_lowerCore] at h
    exact Finset.subset_union_left.trans h
  have hArray (c : C) : (piece c).arrays.region ⊆ (X c).arena := by
    have h : (L c).innerNetwork ⊆ (X c).inner := by
      rw [(X c).inner_eq_physicalInput_union_lowerCore]
      exact Finset.subset_union_left.trans Finset.subset_union_right
    exact (piece c).arrays.region_subset_room.trans
      (((L c).roomCore_subset_innerNetwork _).trans (h.trans (hInner c)))
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨c, _, hOut⟩ := Finset.mem_biUnion.mp hv
  have hLoc : cut c ≤ u i ∧ i.removeNth u ∈ (X c).arena := by
    rcases Finset.mem_union.mp hOut with hA | hE
    · have h := (mem_extrudedRegion _ _ _ _ u).mp hA
      exact ⟨h.1, hArray c h.2.2⟩
    · have h := (mem_extrudedRegion _ _ _ _ u).mp ((piece c).exports.contained hE)
      exact ⟨h.1, hInner c (Finset.mem_sdiff.mp h.2.2).1⟩
  rcases Finset.mem_union.mp hu with hP | hS
  · obtain ⟨d, _, hp⟩ := Finset.mem_biUnion.mp hP
    have h := (mem_extrudedRegion _ _ _ _ u).mp hp
    by_cases hcd : c = d
    · subst d
      have he : ((cut c - start).toNat : ℤ) = cut c - start := Int.toNat_of_nonneg (sub_nonneg.mpr (hCut c))
      have hBefore := h.2.1
      change u i < start + ((cut c - start).toNat : ℤ) at hBefore
      rw [he] at hBefore
      omega
    · exact Finset.disjoint_left.mp (hApart hcd) hLoc.2 (hInput d h.2.2)
  · exact Finset.disjoint_left.mp (hPark c) hLoc.2 ((mem_extrudedRegion _ _ _ _ u).mp hS).2.2

end ContinuousRectangleTilings
