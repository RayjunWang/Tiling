import Theorems.RectangleTilingsCohortCapPattern

/-! Disjoint literal cohorts share one common transport interval. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

private theorem literalPrefix_subset_full (i : Fin 4) (start cut : ℤ) (height : ℕ)
    {A B : Finset (Site 3)} (hAB : A ⊆ B) (hstart : start ≤ cut) (hcut : cut ≤ start + (height : ℤ)) :
    literalPrefixRegion i start cut A ⊆ extrudedRegion i start height B := by
  have hfront : ((cut - start).toNat : ℤ) = cut - start := Int.toNat_of_nonneg (sub_nonneg.mpr hstart)
  intro u hu
  have h := (mem_extrudedRegion _ _ _ _ u).mp hu
  rw [hfront] at h
  exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨h.1, by omega, hAB h.2.2⟩

private theorem literalTail_subset_full (i : Fin 4) (start cut : ℤ) (height : ℕ)
    {A B : Finset (Site 3)} (hAB : A ⊆ B) (hstart : start ≤ cut) (hcut : cut ≤ start + (height : ℤ)) :
    literalTailRegion i cut (start + (height : ℤ)) A ⊆ extrudedRegion i start height B := by
  have hrear : ((start + (height : ℤ) - cut).toNat : ℤ) = start + (height : ℤ) - cut :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hcut)
  intro u hu
  have h := (mem_extrudedRegion _ _ _ _ u).mp hu
  rw [hrear] at h
  exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hstart.trans h.1, by omega, hAB h.2.2⟩

/-- Different event cuts require no intervening height buffers here.
The whole-height projected background and each cohort converter use
the exact same transport interval and disjoint base projections. -/
theorem literalCohortConverters_assemble {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (start : ℤ) (height : ℕ) (S : Finset ι) (base : Finset (Site 3))
    (arena input output : ι → Finset (Site 3)) (cut : ι → ℤ) (exports : ι → Finset (Site 4))
    (hArena : ∀ t ∈ S, arena t ⊆ base)
    (hApart : (S : Set ι).PairwiseDisjoint arena)
    (hInput : ∀ t ∈ S, input t ⊆ arena t) (hOutput : ∀ t ∈ S, output t ⊆ arena t)
    (hCut : ∀ t ∈ S, start ≤ cut t ∧ cut t ≤ start + (height : ℤ))
    (hExports : ∀ t ∈ S, exports t ⊆ extrudedRegion i start height (arena t))
    (hRepeat : ∀ R ∈ P, (R i : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P i) (base \ S.biUnion arena)) :
    let omitted (t : ι) := (literalPrefixRegion i start (cut t) (input t) ∪
        literalTailRegion i (cut t) (start + (height : ℤ)) (output t)) ∪ exports t
    (∀ t ∈ S, FiniteRegionTiling P (extrudedRegion i start height (arena t) \ omitted t)) →
      FiniteRegionTiling P (extrudedRegion i start height base \ S.biUnion omitted) := by
  intro omitted hFill
  let full (t : ι) := extrudedRegion i start height (arena t)
  let total := extrudedRegion i start height (S.biUnion arena)
  let outside := extrudedRegion i start height (base \ S.biUnion arena)
  let removed := S.biUnion omitted
  have hSub (t : ι) (ht : t ∈ S) : omitted t ⊆ full t :=
    Finset.union_subset (Finset.union_subset
      (literalPrefix_subset_full i start (cut t) height (hInput t ht) (hCut t ht).1 (hCut t ht).2)
      (literalTail_subset_full i start (cut t) height (hOutput t ht) (hCut t ht).1 (hCut t ht).2))
      (hExports t ht)
  have hDisj : (S : Set ι).PairwiseDisjoint full :=
    fun t ht s hs hts => extrudedRegion_disjoint i start height (hApart ht hs hts)
  have hTotal : S.biUnion full = total := (extrudedRegion_biUnion i start height S arena).symm
  have hRemoved : removed ⊆ total := by
    rw [← hTotal]
    intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨t, ht, hSub t ht hu⟩
  have hUnion : S.biUnion (fun t => full t \ omitted t) = total \ removed := by
    rw [← hTotal]
    ext u
    simp only [removed, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hu, hNot⟩
      refine ⟨⟨t, ht, hu⟩, ?_⟩
      rintro ⟨s, hs, hr⟩
      by_cases he : t = s
      · subst s
        exact hNot hr
      · exact Finset.disjoint_left.mp (hDisj ht hs he) hu (hSub s hs hr)
    · rintro ⟨⟨t, ht, hu⟩, hn⟩
      exact ⟨t, ht, hu, fun ho => hn ⟨t, ht, ho⟩⟩
  have hTogether : FiniteRegionTiling P (total \ removed) := by
    rw [← hUnion]
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs he
      exact (hDisj ht hs he).mono Finset.sdiff_subset Finset.sdiff_subset
    · exact hFill
  have hSep : Disjoint outside total := extrudedRegion_disjoint i start height Finset.sdiff_disjoint
  have hOuter : FiniteRegionTiling P outside := hExterior.extruded i start height hRepeat
  have hCover : outside ∪ total = extrudedRegion i start height base := by
    change extrudedRegion i start height (base \ S.biUnion arena) ∪
      extrudedRegion i start height (S.biUnion arena) = extrudedRegion i start height base
    have hA : S.biUnion arena ⊆ base := by
      intro u hu
      obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
      exact hArena t ht hu
    ext u
    simp only [Finset.mem_union, mem_extrudedRegion, Finset.mem_sdiff]
    constructor
    · rintro (⟨hL, hR, hb, _⟩ | ⟨hL, hR, hU⟩)
      · exact ⟨hL, hR, hb⟩
      · exact ⟨hL, hR, hA hU⟩
    · rintro ⟨hL, hR, hb⟩
      by_cases hU : Fin.removeNth i u ∈ S.biUnion arena
      · exact Or.inr ⟨hL, hR, hU⟩
      · exact Or.inl ⟨hL, hR, hb, hU⟩
  have he : outside ∪ (total \ removed) = (outside ∪ total) \ removed := by
    ext u
    have hNot : u ∈ outside → u ∉ removed :=
      fun ho hr => Finset.disjoint_left.mp hSep ho (hRemoved hr)
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hJoin := hOuter.union hTogether (hSep.mono_right Finset.sdiff_subset)
  rw [he, hCover] at hJoin
  exact hJoin

/-- Add back the genuine carrier-prefill region of the input overlay.
The original physical holes and declared outputs remain omitted. -/
theorem literalCohortConverter_assemble_absorption {d : ℕ} {P : Finset (Box d)}
    {stage physical prefill output : Finset (Site d)}
    (hp : prefill ⊆ stage) (hSep : Disjoint prefill (physical ∪ output))
    (hPrefab : FiniteRegionTiling P prefill)
    (hStage : FiniteRegionTiling P (stage \ ((physical ∪ prefill) ∪ output))) :
    FiniteRegionTiling P (stage \ (physical ∪ output)) := by
  have hD : Disjoint (stage \ ((physical ∪ prefill) ∪ output)) prefill := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have he : (stage \ ((physical ∪ prefill) ∪ output)) ∪ prefill = stage \ (physical ∪ output) := by
    ext u
    have h₁ := @hp u
    have h₂ : u ∈ prefill → u ∉ physical ∪ output := fun h hr =>
      Finset.disjoint_left.mp hSep h hr
    simp only [Finset.mem_union, Finset.mem_sdiff] at h₂ ⊢
    tauto
  simpa only [he] using hStage.union hPrefab hD

end ContinuousRectangleTilings

