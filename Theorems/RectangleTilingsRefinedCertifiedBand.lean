import Theorems.RectangleTilingsCohortPhysicalOverlay

/-! Several disjoint native pieces may share one literal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- The exact four-dimensional lower-prefix ledger of a refined
family of cohorts. In particular direct collars can be separate
positive certificates at the same physical G cut. -/
theorem refinedLiteralPrefixes_eq
    {κ V : Type*} [Fintype κ] [Fintype V] [DecidableEq V]
    (movie : Fin 4) (start : ℤ) (cut : V → ℤ) (owner : κ → V)
    (input : V → Finset (Site 3)) (piece : κ → Finset (Site 3))
    (hRead : ∀ v, ((Finset.univ : Finset κ).filter fun p => owner p = v).biUnion piece = input v) :
    (Finset.univ.biUnion fun p => literalPrefixRegion movie start (cut (owner p)) (piece p)) =
      Finset.univ.biUnion fun v => literalPrefixRegion movie start (cut v) (input v) := by
  classical
  have hSplit (v : V) :
      literalPrefixRegion movie start (cut v) (input v) =
        ((Finset.univ : Finset κ).filter fun p => owner p = v).biUnion
          (fun p => literalPrefixRegion movie start (cut v) (piece p)) := by
    rw [← hRead v]
    exact extrudedRegion_biUnion movie start ((cut v - start).toNat) _ _
  ext x
  simp only [hSplit, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨owner p, p, rfl, hp⟩
  · rintro ⟨v, p, h, hp⟩
    exact ⟨p, by simpa only [h] using hp⟩

/-- A refined family has the same literal punctures and carrier
prefill as the unrefined cut inventory, including the parked array
supports that the next run of the movie retains. -/
theorem refinedPhysicalPunctureLedger_withStationary
    {ι : Type} {κ : Type*} [Fintype κ] (S : Finset ι) (movie : Fin 4) (start : ℤ) (height : ℕ)
    (level : ι → ℤ) (len : ι → ℕ) (F carrier : ι → Finset (Site 3))
    (stationary : Finset (Site 3)) (hF : ∀ p ∈ S, F p ⊆ carrier p) :
    let top := start + (height : ℤ)
    let T := Cut S level len start top
    let parked := (parkedBandPorts S start height level len).biUnion F ∪ stationary
    let physical := physicalBandPunctures S movie start height level len F ∪ extrudedRegion movie start height stationary
    let prefill := physicalBandPrefill S movie start height level len carrier
    let input (t : T) := cohortPrefixBase S level len start top F carrier t
    ∀ (owner : κ → T) (piece : κ → Finset (Site 3)),
      (∀ t, ((Finset.univ : Finset κ).filter fun p => owner p = t).biUnion piece = input t) →
      physical ∪ prefill = extrudedRegion movie start height parked ∪
        (Finset.univ.biUnion fun p => literalPrefixRegion movie start (owner p).val (piece p)) := by
  intro top T parked physical prefill input owner piece hRead
  rw [refinedLiteralPrefixes_eq movie start (fun t : T => t.val) owner input piece hRead]
  have hMain := physicalBand_punctures_prefill_eq_cohortPrefixes_parked S movie start height level len F carrier hF
  let fixed := extrudedRegion movie start height stationary
  have hP : extrudedRegion movie start height parked =
      extrudedRegion movie start height ((parkedBandPorts S start height level len).biUnion F) ∪ fixed := by
    ext x
    simp only [parked, fixed, Finset.mem_union, mem_extrudedRegion]
    tauto
  change (physicalBandPunctures S movie start height level len F ∪ fixed) ∪ prefill = _
  calc
    _ = (physicalBandPunctures S movie start height level len F ∪ prefill) ∪ fixed := by ac_rfl
    _ = _ := by
      rw [hP, hMain]
      ac_rfl

end ContinuousRectangleTilings.LiteralCohortTags
