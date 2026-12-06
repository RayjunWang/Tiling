import Theorems.RectangleTilingsPositiveHeldRoomAtlas

/-! Keep the original cohort rooms when the actual stored inventory is normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

open scoped Classical

variable {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}

/-- Restrict the literal inventory to selected carrier keys without changing
any carrier anchor or its current individual boundary height. -/
def restrictKeys (A : ArrayBoundary P movie scale) (keys : Finset (ArrayCarrier P)) :
    ArrayBoundary P movie scale where
  carriers := A.carriers ∩ keys
  height := A.height
  disjoint := fun _ hp _ hq hne => A.disjoint (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hne

theorem restrictKeys_atom (A : ArrayBoundary P movie scale) (keys : Finset (ArrayCarrier P))
    (p : ArrayCarrier P) : (A.restrictKeys keys).atom p = A.atom p := rfl

/-- Every currently stored footprint belongs to its retained original local
room. It may occur in several templates; the literal finite union counts
each site once and does not change the inventory. -/
theorem footprintSupport_restrictKeys_biUnion {σ : Type} [Fintype σ]
    (A : ArrayBoundary P movie scale) (template : σ → ArrayBoundary P movie scale)
    (hCover : A.carriers ⊆ Finset.univ.biUnion (fun p => (template p).carriers)) :
    A.footprintSupport =
      Finset.univ.biUnion (fun p => (A.restrictKeys (template p).carriers).footprintSupport) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp (hCover hp)
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_inter.mpr ⟨hp, hq⟩, hx⟩⟩
  · intro hx
    obtain ⟨q, _, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_inter.mp hp).1, hx⟩

end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

namespace ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

/-- Construct the genuine positive stationary room atlas for the actual
prefix (including a periodic representative), using retained original local
cohort rooms. Their mesh cuts are preserved; entire shared endpoint
compartments need not have the native event mesh. -/
theorem exists_positiveHeldRoomAtlas_of_actual_prefix
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap depth : ℕ,
      ∀ {σ : Type} [Fintype σ] (B : HalfOpenLatticeBox 3) (phase : Site 3)
        (mesh fat actualGap : ℕ) (room : σ → HalfOpenLatticeBox 3)
        (template : σ → ArrayBoundary P movie scale) (held : ArrayBoundary P movie scale)
        (long : σ → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → gap ≤ actualGap → depth ≤ mesh →
      held.carriers ⊆ Finset.univ.biUnion (fun p => (template p).carriers) →
      (∀ p, (template p).carriers.card ≤ bound) →
      (∀ p q, q ∈ (template p).carriers → ∀ j,
        (room p).lower j + (actualGap : ℤ) ≤ (arrayFootprint movie ((template p).atom q) scale).lower j ∧
        (arrayFootprint movie ((template p).atom q) scale).upper j + (actualGap : ℤ) ≤ (room p).upper j) →
      (∀ p, ((template p).carriers : Set (ArrayCarrier P)).Pairwise fun q r =>
        (arrayFootprint movie ((template p).atom q) scale).SeparatedBy
          (arrayFootprint movie ((template p).atom r) scale) (actualGap : ℤ)) →
      (∀ p j, (room p).upper j - (room p).lower j = (mesh : ℤ)) →
      (∀ p j, (room p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧
        (room p).upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
      (∀ p j, B.lower j + (max fat 1 : ℕ) ≤ (room p).lower j ∧
        (room p).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      (Pairwise fun p q => (room p).SeparatedBy (room q) 1) →
      ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (mesh + 2)
          (fun p => (held.restrictKeys (template p).carriers).footprintSupport) long,
        atlas.box = room ∧ held.footprintSupport = Finset.univ.biUnion
          (fun p => (held.restrictKeys (template p).carriers).footprintSupport) := by
  obtain ⟨D, hD, build⟩ := exists_positiveHeldRoomAtlas_three hP movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, hMin, build⟩ := build M hM hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, depth, build⟩ := build scale hScale bound
  refine ⟨gap, depth, ?_⟩
  intro σ _ B phase mesh fat actualGap room template held long hMesh hFat hPeriod hGap hDepth
    hCover hCount hClear hPair hWidth hGrid hInset hApart
  let actual (p : σ) := held.restrictKeys (template p).carriers
  obtain ⟨atlas, hBox⟩ := build B phase mesh fat actualGap room actual long hMesh hFat hPeriod hGap hDepth
    (fun p => (Finset.card_le_card Finset.inter_subset_right).trans (hCount p))
    (fun p q hq j => hClear p q (Finset.mem_inter.mp hq).2 j)
    (fun p _ hq _ hr hne => hPair p (Finset.mem_inter.mp hq).2 (Finset.mem_inter.mp hr).2 hne)
    hWidth hGrid hInset hApart
  exact ⟨atlas, hBox, held.footprintSupport_restrictKeys_biUnion template hCover⟩

end ContinuousRectangleTilings.LiteralCohortTags
