import Theorems.RectangleTilingsActualNativeFirstSlice

/-! Charge of the actual cohort at each literal internal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

/-- The difference of two consecutive native slices is the exact
cohort charge at the intervening cut. Starting complements contribute
the negatives of their raw footprints because their carriers are neutral. -/
theorem cohortPrefixBase_charge_zero_of_adjacentSlices {Q : Finset (Box 3)} {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F carrier : ι → Finset (Site 3)) (z : Cut S level len start top)
    (hF : ∀ p ∈ S, F p ⊆ carrier p)
    (hC : ∀ p ∈ S, finiteRegionCharge Q (carrier p) = 0)
    (hPair : (S : Set ι).PairwiseDisjoint carrier)
    (hBalance : finiteRegionCharge Q ((activeProjectedPorts S level len (z.val - 1)).biUnion F) =
      finiteRegionCharge Q ((activeProjectedPorts S level len z.val).biUnion F)) :
    finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0 := by
  classical
  let before := activeProjectedPorts S level len (z.val - 1)
  let after := activeProjectedPorts S level len z.val
  let common := before ∩ after
  let finish := S.filter fun p => level p + (len p : ℤ) = z.val ∧ 0 < len p
  let begin := S.filter fun p => level p = z.val ∧ 0 < len p
  let charge (p : ι) := finiteRegionCharge Q (F p)
  have hB : before \ common = finish := by
    ext p
    simp only [before, after, common, finish, activeProjectedPorts, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : p ∈ S <;> simp [h] <;> omega
  have hA : after \ common = begin := by
    ext p
    simp only [before, after, common, begin, activeProjectedPorts, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : p ∈ S <;> simp [h] <;> omega
  have hStrict := cut_inside S level len start top z
  have hBefore : finiteRegionCharge Q (before.biUnion F) = ∑ p ∈ before, charge p := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  have hAfter : finiteRegionCharge Q (after.biUnion F) = ∑ p ∈ after, charge p := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  have hSums : (∑ p ∈ finish, charge p) = ∑ p ∈ begin, charge p := by
    rw [← hB, ← hA]
    apply add_right_cancel (b := ∑ p ∈ common, charge p)
    rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, ← hBefore, ← hAfter]
    exact hBalance
  let part (t : Slot S level len start top) := if t.val.2 then F t.val.1 else carrier t.val.1 \ F t.val.1
  let owners := groups S level len start top z
  have hEnd (p : ι) (hp : p ∈ finish) : (p, true) ∈ tags S level len start top := by
    obtain ⟨hp', he, hn⟩ := Finset.mem_filter.mp hp
    exact mem_tags.mpr ⟨hp', hn, by simp [height, he, hStrict.1], by simp [height, he, hStrict.2]⟩
  have hBegin (p : ι) (hp : p ∈ begin) : (p, false) ∈ tags S level len start top := by
    obtain ⟨hp', he, hn⟩ := Finset.mem_filter.mp hp
    exact mem_tags.mpr ⟨hp', hn, by simp [height, he, hStrict.1], by simp [height, he, hStrict.2]⟩
  have hEndGroup : Finset.image (fun t : Slot S level len start top => t.val.1)
      (owners.filter (fun t => t.val.2 = true)) = finish := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, finish]
    constructor
    · intro h
      obtain ⟨⟨⟨u, b⟩, hu⟩, ⟨hU, hB⟩, rfl⟩ := h
      simp only at hB
      subst b
      exact ⟨(mem_tags.mp hu).1, (mem_groups S level len start top).mp hU, (mem_tags.mp hu).2.1⟩
    · rintro ⟨hp, he, hn⟩
      let t : Slot S level len start top := ⟨(p, true), hEnd p (Finset.mem_filter.mpr ⟨hp, he, hn⟩)⟩
      exact ⟨t, ⟨(mem_groups S level len start top).mpr he, rfl⟩, rfl⟩
  have hBeginGroup : Finset.image (fun t : Slot S level len start top => t.val.1)
      (owners.filter (fun t => t.val.2 = false)) = begin := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, begin]
    constructor
    · intro h
      obtain ⟨⟨⟨u, b⟩, hu⟩, ⟨hU, hB⟩, rfl⟩ := h
      simp only at hB
      subst b
      exact ⟨(mem_tags.mp hu).1, (mem_groups S level len start top).mp hU, (mem_tags.mp hu).2.1⟩
    · rintro ⟨hp, he, hn⟩
      let t : Slot S level len start top := ⟨(p, false), hBegin p (Finset.mem_filter.mpr ⟨hp, he, hn⟩)⟩
      exact ⟨t, ⟨(mem_groups S level len start top).mpr he, rfl⟩, rfl⟩
  have hFin : (finish : Set ι).PairwiseDisjoint F := by
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  let G (p : ι) := carrier p \ F p
  have hGin : (begin : Set ι).PairwiseDisjoint G := by
    intro p hp r hr hne
    exact (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 hne).mono
      Finset.sdiff_subset Finset.sdiff_subset
  have hInput : cohortPrefixBase S level len start top F carrier z = finish.biUnion F ∪ begin.biUnion G := by
    ext x
    simp only [cohortPrefixBase, Finset.mem_biUnion, Finset.mem_union, ← hEndGroup, ← hBeginGroup,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, hx⟩
      cases he : t.val.2
      · exact Or.inr ⟨t.val.1, ⟨t, ⟨ht, he⟩, rfl⟩, by simpa [G, he] using hx⟩
      · exact Or.inl ⟨t.val.1, ⟨t, ⟨ht, he⟩, rfl⟩, by simpa [he] using hx⟩
    · rintro (⟨_, ⟨t, ⟨ht, he⟩, rfl⟩, hx⟩ | ⟨_, ⟨t, ⟨ht, he⟩, rfl⟩, hx⟩)
      · exact ⟨t, ht, by simpa [he] using hx⟩
      · exact ⟨t, ht, by simpa [G, he] using hx⟩
  have hDis : Disjoint (finish.biUnion F) (begin.biUnion G) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hy
    by_cases he : p = r
    · subst r
      exact (Finset.mem_sdiff.mp hxr).2 hxp
    · exact Finset.disjoint_left.mp (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 he)
        (hF p (Finset.mem_filter.mp hp).1 hxp) (Finset.mem_sdiff.mp hxr).1
  have hEndQ : finiteRegionCharge Q (finish.biUnion F) = ∑ p ∈ finish, charge p := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hFin
  have hBeginQ : finiteRegionCharge Q (begin.biUnion G) = ∑ p ∈ begin, -charge p := by
    calc
      _ = ∑ p ∈ begin, finiteRegionCharge Q (G p) := by unfold finiteRegionCharge; exact Finset.sum_biUnion hGin
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        rw [show G p = carrier p \ F p from rfl, finiteRegionCharge_sdiff_of_subset _ _ _ (hF p hp'), hC p hp', zero_sub]
  rw [hInput, finiteRegionCharge_union _ _ _ hDis, hEndQ, hBeginQ, Finset.sum_neg_distrib, hSums, add_neg_cancel]

/-- Every individual cohort of the actual scheduled band has zero
projected charge. Both adjacent slices are compared with the whole
original punctured domain, with its omitted long runs accounted for. -/
theorem actualCohortPrefixBase_charge_zero {P : Finset (Box 4)} {ι : Type}
    (hP : TwoAxisCondition P) (M g0 B0 G : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4)
    (kind : ι → DirectionalHoleKind movie) (band : EventInterval)
    (hBand : A.lower movie ≤ band.lower ∧ band.upper ≤ A.upper movie)
    (hGeom : ∀ i ∈ I, DirectionalHoleAdmissible A (B i) movie M g0 B0 G (kind i))
    (hPair : (I : Set ι).PairwiseDisjoint fun i => (B i).finsetCells)
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun i => (B i).finsetCells)) = 0)
    (carrier : ι → Finset (Site 3)) :
    let S := regularPhysicalMovieBandInventory I B movie kind band
    let level (i : ι) := (B i).lower movie
    let len (i : ι) := ((B i).upper movie - (B i).lower movie).toNat
    let F (i : ι) := (projectedLatticeBox (B i) movie).finsetCells
    (∀ p ∈ S, F p ⊆ carrier p) →
    (∀ p ∈ S, finiteRegionCharge (deleteAxisPalette P movie) (carrier p) = 0) →
    (S : Set ι).PairwiseDisjoint carrier →
    ∀ z : Cut S level len band.lower band.upper,
      finiteRegionCharge (deleteAxisPalette P movie)
        (cohortPrefixBase S level len band.lower band.upper F carrier z) = 0 := by
  intro S level len F hF hC hApart z
  have hz := cut_inside S level len band.lower band.upper z
  have adjacent (t : ℤ) (ht : band.lower ≤ t ∧ t < band.upper) :
      finiteRegionCharge (deleteAxisPalette P movie) ((activeProjectedPorts S level len t).biUnion F) =
        finiteRegionCharge (deleteAxisPalette P movie) (projectedLatticeBox A movie).finsetCells := by
    have h := actualNativeSlice_charge_eq_ambient hP M g0 B0 G hM A I B movie kind band t
      ⟨hBand.1.trans ht.1, ht.2.trans_le hBand.2⟩ ht hGeom hPair hZero
    change finiteRegionCharge (deleteAxisPalette P movie)
      (projectedRegionSlice movie t (S.biUnion fun p => extrudedRegion movie (level p) (len p) (F p))) = _ at h
    rwa [projectedRegionSlice_extrudedRegion_biUnion] at h
  apply cohortPrefixBase_charge_zero_of_adjacentSlices S level len band.lower band.upper F carrier z hF hC hApart
  exact (adjacent (z.val - 1) ⟨by omega, by omega⟩).trans (adjacent z.val ⟨hz.1.le, hz.2⟩).symm

end ContinuousRectangleTilings.LiteralCohortTags
