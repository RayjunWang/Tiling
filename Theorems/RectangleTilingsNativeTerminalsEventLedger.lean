import Theorems.RectangleTilingsActualEventTagModes
import Theorems.RectangleTilingsCohortPhysicalOverlay
import Theorems.RectangleTilingsNativeArmPartition

/-! The finite native-node projection is precisely the literal event inventory. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

/-- Read all literal prefixes directly from the endpoint tags. -/
theorem mem_allCohortPrefixBases {ι : Type} (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ)
    (start top : ℤ) (F carrier : ι → Finset (Site 3)) (x : Site 3) :
    x ∈ (Finset.univ : Finset (Cut S level len start top)).biUnion
      (cohortPrefixBase S level len start top F carrier) ↔
      ∃ t ∈ tags S level len start top, x ∈ if t.2 then F t.1 else carrier t.1 \ F t.1 := by
  classical
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hz
    exact ⟨t.val, t.property, hx⟩
  · rintro ⟨t, ht, hx⟩
    let z : Cut S level len start top := ⟨height level len t, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, (mem_groups S level len start top).mpr rfl, hx⟩⟩

/-- The stopped footprints included in native nodes and all literal F/G
prefix supports form the exact first-slice physical inventory. -/
theorem nativeTerminals_eq_parked_and_prefixes {ι : Type}
    (S : Finset ι) (start : ℤ) (H : ℕ) (level : ι → ℤ) (len : ι → ℕ)
    (anchor : ι → Site 3) (side : ι → Fin 3 → Bool) (f L : ι → Fin 3 → ℕ)
    (hMeet : ∀ p ∈ S, 0 < len p ∧ level p < start + (H : ℤ) ∧ start < level p + (len p : ℤ))
    (hSize : ∀ p ∈ S, ∀ j, f p j ≤ L p j) :
    let top := start + (H : ℤ)
    let A (p : ι) := openCornerArenas (anchor p) (side p) (f p) (L p)
    let F (p : ι) := (A p).footprint.finsetCells
    let carrier (p : ι) := (A p).carrier.finsetCells
    let terminal (p : ι) := (eventMode S level len start top p).nativeTerminals (anchor p) (side p) (f p) (L p)
    S.biUnion terminal = (parkedBandPorts S start H level len).biUnion F ∪
      (Finset.univ : Finset (Cut S level len start top)).biUnion (cohortPrefixBase S level len start top F carrier) := by
  classical
  intro top A F carrier terminal
  have piece (p : ι) (hp : p ∈ S) (x : Site 3) :
      x ∈ terminal p ↔ x ∈ F p ∨
        ((p, false) ∈ tags S level len start top ∧ x ∈ carrier p \ F p) := by
    have hG := (openCornerArenas_partitions (anchor p) (side p) (f p) (L p) (hSize p hp)).gTerminal_eq
    by_cases hr : (p, false) ∈ tags S level len start top <;>
      by_cases he : (p, true) ∈ tags S level len start top <;>
      simp [terminal, eventMode, hr, he, OpenCornerExteriorMode.nativeTerminals, F, A, carrier, hG] <;> tauto
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion (s := S), mem_allCohortPrefixBases]
  constructor
  · rintro ⟨p, hp, ht⟩
    rcases (piece p hp x).mp ht with hx | ⟨hs, hx⟩
    · by_cases he : (p, true) ∈ tags S level len start top
      · exact Or.inr ⟨(p, true), he, hx⟩
      · have hg := hMeet p hp
        have hTop : top ≤ level p + (len p : ℤ) := by
          by_contra hn
          exact he (mem_tags.mpr ⟨hp, hg.1, hg.2.2, lt_of_not_ge hn⟩)
        exact Or.inl (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hg.1, hg.2.1, hTop⟩, hx⟩)
    · exact Or.inr ⟨(p, false), hs, hx⟩
  · rintro (hPark | ⟨⟨p, ending⟩, hTag, hx⟩)
    · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hPark
      have hpS := (Finset.mem_filter.mp hp).1
      exact ⟨p, hpS, (piece p hpS x).mpr (Or.inl hx)⟩
    · have hpS := (mem_tags.mp hTag).1
      refine ⟨p, hpS, (piece p hpS x).mpr ?_⟩
      cases ending
      · exact Or.inr ⟨hTag, hx⟩
      · exact Or.inl hx

end ContinuousRectangleTilings.LiteralCohortTags
