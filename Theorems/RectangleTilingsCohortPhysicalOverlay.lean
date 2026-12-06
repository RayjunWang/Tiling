import Theorems.RectangleTilingsLiteralCohortTags

/-! Reconstruct the original punctures from the literal F/G event cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

/-- A single physical footprint contributes either an ending prefix or a
stationary column, and also a starting complement when it starts inside
the band. The carrier below that starting cut is the exact added prefill. -/
theorem literalPhysicalBand_port_overlay (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ℤ) (len : ℕ) (F C : Finset (Site 3)) (hF : F ⊆ C) :
    let top := start + (H : ℤ)
    let last := level + (len : ℤ)
    let starting := 0 < len ∧ start < level ∧ level < top
    let ending := 0 < len ∧ start < last ∧ last < top
    let parked := 0 < len ∧ level < top ∧ top ≤ last
    let physical := extrudedRegion i level len F ∩ extrudedRegion i start H F
    let prefill := if starting then literalPrefixRegion i start level C else ∅
    let G := if starting then literalPrefixRegion i start level (C \ F) else ∅
    let E := if ending then literalPrefixRegion i start last F else ∅
    let S := if parked then extrudedRegion i start H F else ∅
    Disjoint physical prefill ∧ physical ∪ prefill = (G ∪ E) ∪ S := by
  intro top last starting ending parked physical prefill G E S
  have hPrefix (t : ℤ) (u : Site 4) (h : start ≤ t) (B : Finset (Site 3)) :
      u ∈ literalPrefixRegion i start t B ↔ start ≤ u i ∧ u i < t ∧ i.removeNth u ∈ B := by
    unfold literalPrefixRegion
    rw [mem_extrudedRegion, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    have he : start + (t - start) = t := by omega
    rw [he]
  constructor
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    by_cases h : starting
    · have hStart : start ≤ level := h.2.1.le
      rw [show prefill = literalPrefixRegion i start level C by simp [prefill, h],
        hPrefix level u hStart C] at hv
      have he := (mem_extrudedRegion _ _ _ _ u).mp (Finset.mem_inter.mp hu).1
      omega
    · simp [prefill, h] at hv
  · ext u
    let p := i.removeNth u
    have hP : u ∈ physical ↔
        (level ≤ u i ∧ u i < last) ∧ (start ≤ u i ∧ u i < top) ∧ p ∈ F := by
      simp only [physical, Finset.mem_inter, mem_extrudedRegion, p, top, last]
      tauto
    have hPre : u ∈ prefill ↔ starting ∧ start ≤ u i ∧ u i < level ∧ p ∈ C := by
      by_cases h : starting
      · simp [prefill, h, hPrefix level u h.2.1.le, p]
      · simp [prefill, h]
    have hG : u ∈ G ↔ starting ∧ start ≤ u i ∧ u i < level ∧ p ∈ C ∧ p ∉ F := by
      by_cases h : starting
      · simp [G, h, hPrefix level u h.2.1.le, p, Finset.mem_sdiff]
      · simp [G, h]
    have hE : u ∈ E ↔ ending ∧ start ≤ u i ∧ u i < last ∧ p ∈ F := by
      by_cases h : ending
      · simp [E, h, hPrefix last u h.2.1.le, p]
      · simp [E, h]
    have hS : u ∈ S ↔ parked ∧ start ≤ u i ∧ u i < top ∧ p ∈ F := by
      by_cases h : parked
      · simp [S, h, mem_extrudedRegion, top, p]
      · simp [S, h]
    simp only [Finset.mem_union, hP, hPre, hG, hE, hS]
    by_cases hMem : p ∈ F
    · have hC : p ∈ C := hF hMem
      simp only [hMem, hC, and_true, not_true_eq_false, and_false, false_or]
      unfold starting ending parked top last
      omega
    · simp [hMem]

namespace LiteralCohortTags

variable {ι : Type}

def physicalBandPunctures (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3)) : Finset (Site 4) :=
  S.biUnion fun t => extrudedRegion i (level t) (len t) (F t) ∩ extrudedRegion i start H (F t)

def physicalBandPrefill (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (C : ι → Finset (Site 3)) : Finset (Site 4) :=
  (S.filter fun t => 0 < len t ∧ start < level t ∧ level t < start + (H : ℤ)).biUnion
    fun t => literalPrefixRegion i start (level t) (C t)

def parkedBandPorts (S : Finset ι) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) : Finset ι :=
  S.filter fun t => 0 < len t ∧ level t < start + (H : ℤ) ∧ start + (H : ℤ) ≤ level t + (len t : ℤ)

def cohortPrefixBase (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F C : ι → Finset (Site 3)) (z : Cut S level len start top) : Finset (Site 3) :=
  (groups S level len start top z).biUnion fun t =>
    if t.val.2 then F t.val.1 else C t.val.1 \ F t.val.1

/-- A compiled cohort's reindexing does not change its exact physical
prefix base. The starting branch retained the literal carrier difference. -/
theorem cohortPrefixBase_eq_reindexed
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F C : ι → Finset (Site 3)) (z : Cut S level len start top)
    {m : ℕ} (order : Fin m ≃ ↥(groups S level len start top z)) (U : Fin m → Finset (Site 3))
    (h : ∀ t, U t = if (order t).val.val.2 then F (order t).val.val.1
      else C (order t).val.val.1 \ F (order t).val.val.1) :
    (Finset.univ.biUnion U) = cohortPrefixBase S level len start top F C z := by
  classical
  ext p
  simp only [cohortPrefixBase, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(order t).val, (order t).property, h t ▸ ht⟩
  · rintro ⟨t, ht, hp⟩
    obtain ⟨j, hj⟩ := order.surjective ⟨t, ht⟩
    exact ⟨j, by rw [h j, hj]; exact hp⟩

theorem no_endingTag_of_parkedBandPort (S : Finset ι) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) {t : ι} (ht : t ∈ parkedBandPorts S start H level len)
    (e : Slot S level len start (start + (H : ℤ)))
    (he : port S level len start (start + (H : ℤ)) e = t) :
    axis S level len start (start + (H : ℤ)) e ≠ 0 := by
  have hTop := (Finset.mem_filter.mp ht).2.2.2
  have h := (mem_tags.mp e.property).2.2.2
  unfold port at he
  unfold axis
  cases hs : e.val.2
  · exact (by decide : (1 : Fin 3) ≠ 0)
  · have hh : level e.val.1 + (len e.val.1 : ℤ) < start + (H : ℤ) := by simpa [height, hs] using h
    rw [he] at hh
    exact (not_lt_of_ge hTop hh).elim

/-- The parked footprints are exactly the literal last slice of the band's
physical holes. Their charge is the ambient base charge by slice balance. -/
theorem parkedBandPorts_charge_eq_ambient {P : Finset (Box 4)} (i : Fin 4)
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (F : ι → Finset (Site 3))
    (originalStart : ℤ) (originalHeight : ℕ) (base : Finset (Site 3))
    (start : ℤ) (H : ℕ)
    (hLower : originalStart < start + (H : ℤ)) (hUpper : start + (H : ℤ) ≤ originalStart + (originalHeight : ℤ))
    (hFit : S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t)) ⊆
      extrudedRegion i originalStart originalHeight base)
    (hZero : finiteRegionCharge P (extrudedRegion i originalStart originalHeight base \
      S.biUnion (fun t => extrudedRegion i (level t) (len t) (F t))) = 0) :
    let parked := (parkedBandPorts S start H level len).biUnion F
    parked ⊆ base ∧ finiteRegionCharge (deleteAxisPalette P i) parked = finiteRegionCharge (deleteAxisPalette P i) base := by
  classical
  intro parked
  let z := start + (H : ℤ) - 1
  let U := extrudedRegion i originalStart originalHeight base
  let V := S.biUnion fun t => extrudedRegion i (level t) (len t) (F t)
  have hz : originalStart ≤ z ∧ z < originalStart + (originalHeight : ℤ) := by dsimp [z]; omega
  have hTags : activeProjectedPorts S level len z = parkedBandPorts S start H level len := by
    ext t
    simp only [activeProjectedPorts, parkedBandPorts, Finset.mem_filter]
    exact and_congr_right fun _ => by dsimp [z]; omega
  have hU : projectedRegionSlice i z U = base := by
    ext v
    exact (mem_projectedRegionSlice_extrudedRegion i originalStart z originalHeight base v).trans (and_iff_right hz)
  have hV : projectedRegionSlice i z V = parked := by
    unfold V parked
    rw [projectedRegionSlice_extrudedRegion_biUnion, hTags]
  have hSub : parked ⊆ base := by
    rw [← hU, ← hV]
    intro v hv
    exact (mem_projectedRegionSlice i z U v).mpr (hFit ((mem_projectedRegionSlice i z V v).mp hv))
  have h := finiteRegionCharge_projectedSlice_eq_zero P i z (U \ V) hZero
  rw [projectedRegionSlice_sdiff, hU, hV, finiteRegionCharge_sdiff_of_subset _ _ _ hSub, sub_eq_zero] at h
  exact ⟨hSub, h.symm⟩

/-- The exact aggregate physical ledger. All physical punctures are
clipped to the band first, including the ports crossing either boundary. -/
theorem physicalBand_punctures_prefill_eq_cohortPrefixes_parked
    (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F C : ι → Finset (Site 3)) (hF : ∀ t ∈ S, F t ⊆ C t) :
    let top := start + (H : ℤ)
    let prefixes := (Finset.univ : Finset (Cut S level len start top)).biUnion fun z =>
      literalPrefixRegion i start z.val (cohortPrefixBase S level len start top F C z)
    physicalBandPunctures S i start H level len F ∪ physicalBandPrefill S i start H level len C =
      prefixes ∪ extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F) := by
  classical
  intro top prefixes
  let G (t : ι) := if 0 < len t ∧ start < level t ∧ level t < top then
    literalPrefixRegion i start (level t) (C t \ F t) else ∅
  let E (t : ι) := if 0 < len t ∧ start < level t + (len t : ℤ) ∧ level t + (len t : ℤ) < top then
    literalPrefixRegion i start (level t + (len t : ℤ)) (F t) else ∅
  let P (t : ι) := if 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ) then
    extrudedRegion i start H (F t) else ∅
  let before (t : ι) := if 0 < len t ∧ start < level t ∧ level t < top then
    literalPrefixRegion i start (level t) (C t) else ∅
  let physical (t : ι) := extrudedRegion i (level t) (len t) (F t) ∩ extrudedRegion i start H (F t)
  have split_before : physicalBandPrefill S i start H level len C = S.biUnion before := by
    ext u
    simp only [physicalBandPrefill, before, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, h⟩, hu⟩
      change 0 < len t ∧ start < level t ∧ level t < top at h
      exact ⟨t, ht, by simpa only [if_pos h] using hu⟩
    · rintro ⟨t, ht, hu⟩
      by_cases h : 0 < len t ∧ start < level t ∧ level t < top
      · exact ⟨t, ⟨ht, h⟩, by simpa only [if_pos h] using hu⟩
      · simp only [if_neg h, Finset.notMem_empty] at hu
  have split_park : extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F) = S.biUnion P := by
    rw [extrudedRegion_biUnion]
    ext u
    simp only [parkedBandPorts, P, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, h⟩, hu⟩
      change 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ) at h
      exact ⟨t, ht, by simpa only [if_pos h] using hu⟩
    · rintro ⟨t, ht, hu⟩
      by_cases h : 0 < len t ∧ level t < top ∧ top ≤ level t + (len t : ℤ)
      · exact ⟨t, ⟨ht, h⟩, by simpa only [if_pos h] using hu⟩
      · simp only [if_neg h, Finset.notMem_empty] at hu
  have split_prefix : prefixes = S.biUnion (fun t => G t ∪ E t) := by
    ext u
    simp only [prefixes, literalPrefixRegion, cohortPrefixBase, extrudedRegion_biUnion,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨z, t, ht, hu⟩
      have h := mem_tags.mp t.property
      have hz := (mem_groups S level len start top).mp ht
      rw [← hz] at hu
      rcases t with ⟨⟨v, kind⟩, hkind⟩
      refine ⟨v, h.1, ?_⟩
      cases he : kind with
      | false =>
        left
        have hs : 0 < len v ∧ start < level v ∧ level v < top := by simpa [height, he] using h.2
        simpa [G, hs, height, he] using hu
      | true =>
        right
        have hs : 0 < len v ∧ start < level v + (len v : ℤ) ∧ level v + (len v : ℤ) < top := by
          simpa [height, he] using h.2
        simpa [E, hs, height, he] using hu
    · rintro ⟨v, hv, hu⟩
      rcases hu with hG | hE
      · by_cases he : 0 < len v ∧ start < level v ∧ level v < top
        · let t : Slot S level len start top := ⟨(v, false), mem_tags.mpr ⟨hv, by simpa [height] using he⟩⟩
          let z : Cut S level len start top := ⟨level v, Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
          exact ⟨z, t, (mem_groups S level len start top).mpr rfl, by simpa [G, he, z, t] using hG⟩
        · simp [G, he] at hG
      · by_cases he : 0 < len v ∧ start < level v + (len v : ℤ) ∧ level v + (len v : ℤ) < top
        · let t : Slot S level len start top := ⟨(v, true), mem_tags.mpr ⟨hv, by simpa [height] using he⟩⟩
          let z : Cut S level len start top := ⟨level v + (len v : ℤ),
            Finset.mem_image.mpr ⟨t.val, t.property, rfl⟩⟩
          exact ⟨z, t, (mem_groups S level len start top).mpr rfl, by simpa [E, he, z, t] using hE⟩
        · simp [E, he] at hE
  have hPort (t : ι) (ht : t ∈ S) : physical t ∪ before t = (G t ∪ E t) ∪ P t :=
    (literalPhysicalBand_port_overlay i start H (level t) (len t) (F t) (C t) (hF t ht)).2
  rw [split_before, split_prefix, split_park]
  change S.biUnion physical ∪ S.biUnion before = _
  rw [← Finset.biUnion_union, ← Finset.biUnion_union]
  exact Finset.biUnion_congr rfl hPort

/-- Positively fill the actual starting carriers below their original
physical cuts. Carrier and stage margins precede the endpoint positions. -/
theorem exists_positivePhysicalBandPrefill_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (i : Fin 4) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {ι : Type} (S : Finset ι) (start : ℤ) (H : ℕ)
      (level : ι → ℤ) (len : ι → ℕ) (anchor : ι → Site 3) (reverse : ι → Fin 3 → Bool)
      (f L : ι → Fin 3 → ℕ) (ambient : Finset (Site 3)),
      let A := fun t => openCornerArenas (anchor t) (reverse t) (f t) (L t)
      let F := fun t => (A t).footprint.finsetCells
      let C := fun t => (A t).carrier.finsetCells
      (S : Set ι).PairwiseDisjoint C →
      (∀ t ∈ S, C t ⊆ ambient) →
      (∀ t ∈ S, ∀ j, f t j ≤ L t j ∧ (M : ℕ) ∣ L t j) →
      (∀ t ∈ S, 0 < len t → start < level t → level t < start + (H : ℤ) →
        D ≤ f t 0 ∧ start + (D : ℤ) ≤ level t) →
      let R := physicalBandPrefill S i start H level len C
      FiniteRegionTiling P R ∧ R ⊆ extrudedRegion i start H ambient ∧
        Disjoint R (physicalBandPunctures S i start H level len F) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_openCornerOverlay_threshold_four
  refine ⟨D, hD, ?_⟩
  intro ι S start H level len anchor reverse f L ambient A F C hDisj hA hL hWide R
  let starts := S.filter fun t => 0 < len t ∧ start < level t ∧ level t < start + (H : ℤ)
  have hStart (t : ι) (ht : t ∈ starts) := (Finset.mem_filter.mp ht).2
  have hMember (t : ι) (ht : t ∈ starts) : t ∈ S := (Finset.mem_filter.mp ht).1
  have hFront (t : ι) (ht : t ∈ starts) :
      (((level t - start).toNat : ℕ) : ℤ) = level t - start :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hStart t ht).2.1.le)
  have hTile (t : ι) (ht : t ∈ starts) : FiniteRegionTiling P (literalPrefixRegion i start (level t) (C t)) := by
    obtain ⟨hWidth, hLen⟩ := hWide t (hMember t ht) (hStart t ht).1 (hStart t ht).2.1 (hStart t ht).2.2
    have hD' : D ≤ (level t - start).toNat := by
      apply Int.ofNat_le.mp
      rw [hFront t ht]
      omega
    exact (fill M hM i (anchor t) (reverse t) (f t) (L t) start (level t - start).toNat (len t)
      (fun j => (hL t (hMember t ht) j).1) (fun j => (hL t (hMember t ht) j).2) hWidth (Or.inr hD')).1
  have hOn (t : ι) {u : Site 4} (hu : u ∈ literalPrefixRegion i start (level t) (C t)) :
      i.removeNth u ∈ C t := ((mem_extrudedRegion _ _ _ _ u).mp hu).2.2
  have hInFoot (t : ι) (ht : t ∈ S) : F t ⊆ C t :=
    (openCornerArenas_partitions (anchor t) (reverse t) (f t) (L t) (fun j => (hL t ht j).1)).footprint_inCarrier
  refine ⟨?_, ?_, ?_⟩
  · change FiniteRegionTiling P (starts.biUnion fun t => literalPrefixRegion i start (level t) (C t))
    apply FiniteRegionTiling.biUnion
    · intro t ht s hs he
      apply Finset.disjoint_left.mpr
      intro u hu hv
      exact Finset.disjoint_left.mp (hDisj (hMember t ht) (hMember s hs) he) (hOn t hu) (hOn s hv)
    · exact hTile
  · intro u hu
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    have hh := (mem_extrudedRegion i start (level t - start).toNat (C t) u).mp hu
    rw [hFront t ht] at hh
    exact (mem_extrudedRegion _ _ _ _ u).mpr ⟨hh.1, by have h := (hStart t ht).2.2; omega,
      hA t (hMember t ht) hh.2.2⟩
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
    have hv' := (mem_extrudedRegion _ _ _ _ u).mp (Finset.mem_inter.mp hv).1
    by_cases he : t = s
    · subst s
      have h := (mem_extrudedRegion i start (level t - start).toNat (C t) u).mp hu
      rw [hFront t ht] at h
      omega
    · exact Finset.disjoint_left.mp (hDisj (hMember t ht) hs he) (hOn t hu) (hInFoot s hs hv'.2.2)

/-- Add the positive starting prefill back into the compiled event band.
The result omits only the original clipped physical punctures and the
literal outputs. -/
theorem physicalBand_remove_only_original_punctures {P : Finset (Box 4)}
    (S : Finset ι) (i : Fin 4) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (F C : ι → Finset (Site 3)) (base : Finset (Site 3)) (output : Finset (Site 4))
    (hF : ∀ t ∈ S, F t ⊆ C t) :
    let top := start + (H : ℤ)
    let prefixes := (Finset.univ : Finset (Cut S level len start top)).biUnion fun z =>
      literalPrefixRegion i start z.val (cohortPrefixBase S level len start top F C z)
    let parked := extrudedRegion i start H ((parkedBandPorts S start H level len).biUnion F)
    let prefill := physicalBandPrefill S i start H level len C
    let physical := physicalBandPunctures S i start H level len F
    let stage := extrudedRegion i start H base
    FiniteRegionTiling P prefill → prefill ⊆ stage → Disjoint prefill physical →
    Disjoint (prefixes ∪ parked) output →
    FiniteRegionTiling P (stage \ ((prefixes ∪ parked) ∪ output)) →
    FiniteRegionTiling P (stage \ (physical ∪ output)) := by
  intro top prefixes parked prefill physical stage hTile hFit hDisj hOut hBand
  have h := physicalBand_punctures_prefill_eq_cohortPrefixes_parked S i start H level len F C hF
  change physical ∪ prefill = prefixes ∪ parked at h
  rw [← h] at hBand hOut
  exact literalCohortConverter_assemble_absorption hFit
    (Finset.disjoint_union_right.mpr ⟨hDisj, hOut.mono_left Finset.subset_union_right⟩) hTile hBand

/-- Whole positive event band with precisely the original punctures.
The actual cohort tails and side exits remain at the literal top for
later cap and processor joins. -/
theorem assemble_compiledPhysicalBand_four {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4)
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (F C : ι → Finset (Site 3)) (base : Finset (Site 3)) (hF : ∀ t ∈ S, F t ⊆ C t)
    (T : ℕ) (hT : 0 < T)
    (scale margin upper arrayBound exportBound : ℕ)
    (hRepeat : ∀ R ∈ P, (R i : ℕ) ∣ H) :
    let top := start + (H : ℤ)
    let Z := Cut S level len start top
    let n := groupExtra S level len start top
    let parked := (parkedBandPorts S start H level len).biUnion F
    let prefill := physicalBandPrefill S i start H level len C
    ∀ (L : ∀ z : Z, ProtectedNetworkLayout (PrivateCohortComb.Room (n z)) (PrivateCohortComb.Link (n z)) (T : ℤ))
      (branch : ∀ z, Fin (n z + 1) → CohortTerminalBranch (L z))
      (X : ∀ z, ProtectedCohortExterior (L z) (branch z)),
    (∀ z, (X z).physicalInput = cohortPrefixBase S level len start top F C z) →
    (∀ z, (X z).arena ⊆ base \ parked) →
    Pairwise (fun z w => Disjoint (X z).arena (X w).arena) →
    FiniteRegionTiling P prefill → prefill ⊆ extrudedRegion i start H base →
    Disjoint prefill (physicalBandPunctures S i start H level len F) →
    FiniteRegionTiling (deleteAxisPalette P i) ((base \ parked) \ Finset.univ.biUnion (fun z => (X z).arena)) →
    ∀ piece : ∀ z : Z, PositiveCohortBandPiece P M i (X z) (PrivateCohortComb.spine 0)
      scale margin upper arrayBound exportBound start z.val H,
    let output := (Finset.univ : Finset Z).biUnion fun z =>
      literalTailRegion i z.val top (piece z).arrays.region ∪ (piece z).exports.region
    FiniteRegionTiling P (extrudedRegion i start H base \
      (physicalBandPunctures S i start H level len F ∪ output)) := by
  intro top Z n parked prefill L branch X hInput hFit hApart hPrefill hPrefillFit hPrefillDisj hExterior piece output
  have hCut (z : Z) : start ≤ z.val ∧ z.val ≤ top :=
    ⟨(cut_inside S level len start top z).1.le, (cut_inside S level len start top z).2.le⟩
  have hO := PositiveCohortBandPiece.output_disjoint_prefixes_and_stationary M i n T hT X
    scale margin upper arrayBound exportBound start (fun z : Z => z.val) H piece parked
    (fun z => Finset.sdiff_disjoint.mono_left (hFit z)) hApart (fun z => (hCut z).1)
  have hBand := PositiveCohortBandPiece.assemble M i n T hT X scale margin upper arrayBound exportBound
    start (fun z : Z => z.val) H piece base parked hFit hApart hCut hRepeat hExterior
  let prefixes := (Finset.univ : Finset Z).biUnion fun z =>
    literalPrefixRegion i start z.val (cohortPrefixBase S level len start top F C z)
  have heq : (Finset.univ : Finset Z).biUnion
      (fun z => literalPrefixRegion i start z.val (X z).physicalInput) = prefixes := by
    apply Finset.biUnion_congr rfl
    intro z _
    rw [hInput]
  rw [heq] at hO
  have hBand' : FiniteRegionTiling P
      (extrudedRegion i start H base \ ((prefixes ∪ extrudedRegion i start H parked) ∪ output)) := by
    convert hBand using 1
    rw [← heq]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, output]
    aesop
  exact physicalBand_remove_only_original_punctures S i start H level len F C base output hF
    hPrefill hPrefillFit hPrefillDisj hO hBand'

end LiteralCohortTags

end ContinuousRectangleTilings
