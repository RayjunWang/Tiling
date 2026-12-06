import Theorems.RectangleTilingsNativeEventProjectedBalance
import Theorems.RectangleTilingsRefinedCertifiedBand

/-! Derive the common exterior charge at the actual first event-band slice. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- All literal prefixes are present at the band's first slice.
Positive carrier prefill has zero slice charge, so the projected
endpoint inventory has exactly the charge of the literal holes there. -/
theorem physicalBand_firstSlice_charge_eq_holes {P : Finset (Box 4)} {ι : Type}
    (S : Finset ι) (movie : Fin 4) (start : ℤ) (H : ℕ) (hH : 0 < H)
    (level : ι → ℤ) (len : ι → ℕ) (F carrier : ι → Finset (Site 3))
    (hF : ∀ t ∈ S, F t ⊆ carrier t)
    (hPrefill : FiniteRegionTiling P (physicalBandPrefill S movie start H level len carrier))
    (hClear : Disjoint (physicalBandPunctures S movie start H level len F)
      (physicalBandPrefill S movie start H level len carrier)) :
    let top := start + (H : ℤ)
    let inputs := (Finset.univ : Finset (Cut S level len start top)).biUnion
      (cohortPrefixBase S level len start top F carrier)
    let parked := (parkedBandPorts S start H level len).biUnion F
    finiteRegionCharge (deleteAxisPalette P movie) (parked ∪ inputs) =
      finiteRegionCharge (deleteAxisPalette P movie)
        (projectedRegionSlice movie start (S.biUnion fun t => extrudedRegion movie (level t) (len t) (F t))) := by
  classical
  intro top inputs parked
  let slice := projectedRegionSlice movie start
  let prefill := physicalBandPrefill S movie start H level len carrier
  let physical := physicalBandPunctures S movie start H level len F
  let holes := S.biUnion fun t => extrudedRegion movie (level t) (len t) (F t)
  let prefixes := (Finset.univ : Finset (Cut S level len start top)).biUnion
    (fun t => literalPrefixRegion movie start t.val (cohortPrefixBase S level len start top F carrier t))
  have hz : start ≤ start ∧ start < start + (H : ℤ) := ⟨le_rfl, by exact lt_add_of_pos_right _ (by exact_mod_cast hH)⟩
  have union (U V : Finset (Site 4)) : slice (U ∪ V) = slice U ∪ slice V := by
    ext x
    simp only [slice, mem_projectedRegionSlice, Finset.mem_union]
  have hs (U : Finset (Site 4)) (x : Site 3) : x ∈ slice U ↔
      Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie start x ∈ U := mem_projectedRegionSlice _ _ _ _
  have hPhys : slice physical = slice holes := by
    ext x
    simp only [hs, physical, physicalBandPunctures, holes, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨t, ht, hp, _⟩
      exact ⟨t, ht, hp⟩
    · rintro ⟨t, ht, hp⟩
      have hx := (mem_projectedRegionSlice_extrudedRegion movie (level t) start (len t) (F t) x).mp
        ((hs _ x).mpr hp)
      exact ⟨t, ht, hp, (hs _ x).mp ((mem_projectedRegionSlice_extrudedRegion movie start start H (F t) x).mpr
        ⟨hz, hx.2⟩)⟩
  have hPre : slice prefixes = inputs := by
    change projectedRegionSlice movie start
      (Finset.univ.biUnion fun t : Cut S level len start top =>
        extrudedRegion movie start ((t.val - start).toNat) (cohortPrefixBase S level len start top F carrier t)) = inputs
    rw [projectedRegionSlice_extrudedRegion_biUnion]
    congr 1
    ext t
    simp only [activeProjectedPorts, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
    have hi := (cut_inside S level len start top t).1
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hi.le)]
    simpa using hi
  have hPark : slice (extrudedRegion movie start H parked) = parked := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie start start H parked x).trans (and_iff_right hz)
  have hDis : Disjoint (slice physical) (slice prefill) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hClear ((hs _ x).mp hx) ((hs _ x).mp hy)
  have hSlicePrefill : finiteRegionCharge (deleteAxisPalette P movie) (slice prefill) = 0 :=
    finiteRegionCharge_projectedSlice_eq_zero P movie start prefill hPrefill.charge_eq_zero
  have hLedger : physical ∪ prefill = prefixes ∪ extrudedRegion movie start H parked :=
    physicalBand_punctures_prefill_eq_cohortPrefixes_parked S movie start H level len F carrier hF
  have hProjected := congrArg slice hLedger
  rw [union, union, hPre, hPark] at hProjected
  rw [Finset.union_comm parked inputs, ← hProjected, finiteRegionCharge_union _ _ _ hDis,
    hSlicePrefill, add_zero, hPhys]

/-- Slice balance for the whole original hole inventory. The region
of omitted sites may include portals outside the current event band. -/
theorem physicalResidual_firstSlice_charge_balance {P : Finset (Box 4)}
    (movie : Fin 4) (start : ℤ) (base : Finset (Site 3)) (origin : ℤ) (total : ℕ)
    (holes : Finset (Site 4)) (hStart : origin ≤ start ∧ start < origin + (total : ℤ))
    (hFit : holes ⊆ extrudedRegion movie origin total base)
    (hNeutral : finiteRegionCharge P (extrudedRegion movie origin total base \ holes) = 0) :
    finiteRegionCharge (deleteAxisPalette P movie) (projectedRegionSlice movie start holes) =
      finiteRegionCharge (deleteAxisPalette P movie) base := by
  let ambient := extrudedRegion movie origin total base
  have hAmbient : projectedRegionSlice movie start ambient = base := by
    ext x
    exact (mem_projectedRegionSlice_extrudedRegion movie origin start total base x).trans (and_iff_right hStart)
  have hSub : projectedRegionSlice movie start holes ⊆ base := by
    rw [← hAmbient]
    exact fun x hx => (mem_projectedRegionSlice _ _ _ _).mpr (hFit ((mem_projectedRegionSlice _ _ _ _).mp hx))
  have h := finiteRegionCharge_projectedSlice_eq_zero P movie start (ambient \ holes) hNeutral
  rw [projectedRegionSlice_sdiff, hAmbient, finiteRegionCharge_sdiff_of_subset _ _ _ hSub, sub_eq_zero] at h
  exact h.symm

/-- With a neutral original residual, the exact projected event
inventory has the ambient charge. -/
theorem physicalBand_firstSlice_charge_eq_ambient {P : Finset (Box 4)} {ι : Type}
    (S : Finset ι) (movie : Fin 4) (start : ℤ) (H : ℕ) (hH : 0 < H)
    (level : ι → ℤ) (len : ι → ℕ) (F carrier : ι → Finset (Site 3))
    (base : Finset (Site 3)) (origin : ℤ) (total : ℕ)
    (hStart : origin ≤ start ∧ start < origin + (total : ℤ))
    (hF : ∀ t ∈ S, F t ⊆ carrier t)
    (hFit : S.biUnion (fun t => extrudedRegion movie (level t) (len t) (F t)) ⊆
      extrudedRegion movie origin total base)
    (hNeutral : finiteRegionCharge P (extrudedRegion movie origin total base \
      S.biUnion (fun t => extrudedRegion movie (level t) (len t) (F t))) = 0)
    (hPrefill : FiniteRegionTiling P (physicalBandPrefill S movie start H level len carrier))
    (hClear : Disjoint (physicalBandPunctures S movie start H level len F)
      (physicalBandPrefill S movie start H level len carrier)) :
    let top := start + (H : ℤ)
    let inputs := (Finset.univ : Finset (Cut S level len start top)).biUnion
      (cohortPrefixBase S level len start top F carrier)
    let parked := (parkedBandPorts S start H level len).biUnion F
    finiteRegionCharge (deleteAxisPalette P movie) (parked ∪ inputs) =
      finiteRegionCharge (deleteAxisPalette P movie) base :=
  (physicalBand_firstSlice_charge_eq_holes S movie start H hH level len F carrier hF hPrefill hClear).trans
    (physicalResidual_firstSlice_charge_balance movie start base origin total _ hStart hFit hNeutral)

/-- Add actual neutral lower network pieces and stationary array
supports to the first-slice inventory. Their positivity or periodic
covers give the exact common exterior charge after the exclusions. -/
theorem eventExterior_charge_zero {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q)
    {M width : ℕ} (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (base event stationary core : Finset (Site 3))
    (hEvent : finiteRegionCharge Q event = finiteRegionCharge Q base)
    (hSta : FiniteRegionTiling Q stationary) (C : CohortCoreCover M width core)
    (hED : Disjoint event stationary) (hCD : Disjoint (event ∪ stationary) core)
    (hSub : (event ∪ stationary) ∪ core ⊆ base) :
    finiteRegionCharge Q (base \ ((event ∪ stationary) ∪ core)) = 0 := by
  rw [finiteRegionCharge_sdiff_of_subset _ _ _ hSub,
    finiteRegionCharge_union _ _ _ hCD, finiteRegionCharge_union _ _ _ hED,
    hSta.charge_eq_zero, C.projected_charge_zero hQ hM, hEvent, add_zero, add_zero, sub_self]

end ContinuousRectangleTilings.LiteralCohortTags
