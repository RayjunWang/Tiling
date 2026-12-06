import Theorems.RectangleTilingsActualCohortArrayCompartment
import Theorems.RectangleTilingsActualEventCountBudget
import Theorems.RectangleTilingsScheduledOrdinaryCutPadding

/-! Allocate one protected shelf for all array rooms in a scheduled ordinary event. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton

theorem scheduled_ordinary_compartment_budgets
    {ι σ : Type} [Fintype σ] (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ)
    (maxPorts stationaryBound rawWidth stationaryWidth : ℕ)
    (hS : S.card ≤ maxPorts) (hStationary : Fintype.card σ ≤ stationaryBound) :
    Fintype.card (Cut S level len start finish) ≤ 2 * maxPorts ∧
      (Fintype.card ↥S + Fintype.card σ) * max rawWidth stationaryWidth +
        Fintype.card (Slot S level len start finish) ≤
        (maxPorts + stationaryBound) * max rawWidth stationaryWidth + 2 * maxPorts := by
  obtain ⟨_, _, hSlot, hCut⟩ := cohort_room_link_budgets S level len start finish maxPorts hS
  have hN : Fintype.card ↥S + Fintype.card σ ≤ maxPorts + stationaryBound := by
    simpa only [Fintype.card_coe] using Nat.add_le_add hS hStationary
  exact ⟨hCut, Nat.add_le_add (Nat.mul_le_mul_right _ hN) hSlot⟩

/-- All literal cuts of a band can use one protected periodic shelf. The required
width depends on the original hole count and short widths of the obstacle
registry. The actual event still chooses distinct rooms within the shelf. -/
theorem exists_scheduledOrdinaryEventCompartment
    {ι σ O : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start finish : ℤ)
    (B : HalfOpenLatticeBox 3) (obstacles : Finset O) (box : O → HalfOpenLatticeBox 3)
    (mesh : ℕ+) (fat margin maxPorts stationaryBound rawWidth stationaryWidth obstacleWidth gap : ℕ)
    (hS : S.card ≤ maxPorts) (hStationary : Fintype.card σ ≤ stationaryBound)
    (hFat : fat ≤ mesh)
    (hPos : ∀ p ∈ obstacles, ∀ j, (box p).lower j ≤ (box p).upper j)
    (hShort : ∀ p ∈ obstacles, ∃ j, (box p).upper j - (box p).lower j ≤ (obstacleWidth : ℤ)) :
    let labels := (maxPorts + stationaryBound) * max rawWidth stationaryWidth + 2 * maxPorts
    let rim := 5 * (mesh : ℕ)
    let width := (2 * (margin + 1) + 4 * (2 * maxPorts + labels + 3)) * (mesh : ℕ)
    (∀ j, (((obstacles.card + 1) * ((width + obstacleWidth + 2 * gap + 1) * (mesh : ℕ)) : ℕ) : ℤ) +
      2 * (rim : ℤ) ≤ B.upper j - B.lower j) →
    ∃ R : HalfOpenLatticeBox 3,
      R.IsNestedIn B ∧
      (∀ j, B.lower j + ((fat : ℤ) + gridPitch mesh) ≤ R.lower j ∧
        R.upper j + ((fat : ℤ) + gridPitch mesh) ≤ B.upper j) ∧
      (∀ j, 2 * (margin : ℤ) +
        ((Fintype.card (Cut S level len start finish) : ℤ) +
          ((Fintype.card ↥S + Fintype.card σ) * max rawWidth stationaryWidth +
            Fintype.card (Slot S level len start finish) : ℕ) + 3) * gridPitch mesh ≤
        R.upper j - R.lower j) ∧
      (∀ j, R.lower j ≡ B.lower j [ZMOD (mesh : ℤ)] ∧ R.upper j ≡ B.lower j [ZMOD (mesh : ℤ)]) ∧
      (∀ p ∈ obstacles, R.SeparatedBy (box p) (gap : ℤ)) := by
  intro labels rim width hWide
  obtain ⟨R, hR, hInside, hWidth, hPhase, hSeparate⟩ :=
    exists_actualCohortArrayCompartment B obstacles box mesh fat margin labels (2 * maxPorts) obstacleWidth gap
      hFat hPos hShort hWide
  obtain ⟨hCuts, hLabels⟩ := scheduled_ordinary_compartment_budgets (σ := σ) S level len start finish
    maxPorts stationaryBound rawWidth stationaryWidth hS hStationary
  refine ⟨R, hR, ?_, ?_, hPhase, hSeparate⟩
  · intro j
    simpa only [add_assoc] using hInside j
  · intro j
    have hGrid : 0 ≤ gridPitch mesh := by simp [gridPitch]
    refine le_trans (add_le_add_right ?_ _) (hWidth j)
    apply mul_le_mul_of_nonneg_right _ hGrid
    have hC := Int.ofNat_le.mpr hCuts
    have hL := Int.ofNat_le.mpr hLabels
    dsimp only [labels]
    push_cast at hL ⊢
    omega

end ContinuousRectangleTilings.LiteralCohortTags
