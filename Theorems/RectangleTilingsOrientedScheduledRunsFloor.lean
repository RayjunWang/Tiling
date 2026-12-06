import Theorems.RectangleTilingsOrientedScheduledRuns
import Theorems.RectangleTilingsDirectionalRunWrapperFloor
import Theorems.RectangleTilingsReflectedRunWrapperFloor

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      ∃ R : OrientedScheduledRunPacket P A B movie normal M bottom top
          (bound + 2 * basePadding + (M : ℕ)) a K band forward,
        (∀ p j, j ≠ normal → (R.port p).upper j - (R.port p).lower j ≤ (extra : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p j, j ≠ normal → j ≠ movie →
          (gapFloor : ℤ) ≤ (R.port p).lower j - A.lower j ∧
          (gapFloor : ℤ) ≤ A.upper j - (R.port p).upper j) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (R.port p).upper j - (R.port q).lower j ≤ (padding : ℤ)) := by
  obtain ⟨D₁, hD₁, up⟩ := hP.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  obtain ⟨D₂, _, down⟩ := hP.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hThreshold floor => ?_⟩
  obtain ⟨g₁, a₁, K₁, hg₁, hFloor₁, ha₁, up⟩ := up M hM ((le_max_left _ _).trans hThreshold) floor
  obtain ⟨g₂, a₂, K₂, hg₂, hFloor₂, ha₂, down⟩ := down M hM ((le_max_right _ _).trans hThreshold) floor
  let minimum := max g₁ g₂
  let a := min a₁ a₂
  let K := max K₁ K₂
  let extra := 2 * (max a₁ a₂ * (M : ℕ))
  have boundExtra (d : ℕ) (hd : d ≤ max a₁ a₂) : 2 * ((d * (M : ℕ) : ℕ) : ℤ) ≤ (extra : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (M : ℕ) hd)
  have h₁ : g₁ ≤ minimum := le_max_left _ _
  have h₂ : g₂ ≤ minimum := le_max_right _ _
  have hA₁ : (a : ℤ) ≤ a₁ := Int.ofNat_le.mpr (min_le_left _ _)
  have hA₂ : (a : ℤ) ≤ a₂ := Int.ofNat_le.mpr (min_le_right _ _)
  refine ⟨minimum, a, K, extra, hg₁.trans_le h₁, hFloor₁.trans h₁,
    le_min (hFloor₁.trans ha₁) (hFloor₂.trans ha₂), lt_min (hg₁.trans_le ha₁) (hg₂.trans_le ha₂), fun gapFloor => ?_⟩
  obtain ⟨pad₁, up⟩ := up gapFloor
  obtain ⟨pad₂, down⟩ := down gapFloor
  let padding := max pad₁ pad₂
  have hp₁ : pad₁ ≤ padding := le_max_left _ _
  have hp₂ : pad₂ ≤ padding := le_max_right _ _
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band hStart hEnd hLo hHi forward hAllowed
  let start := directionalRunWindowLower A B movie band
  let finish := directionalRunWindowUpper A B movie band
  obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry A B movie normal hne M minimum
    bound clearance bottom top padding band hGeom (hWide movie hne.symm) ⟨hStart, hEnd⟩ hLo hHi
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
  change runBandLower A movie bottom band ≤ start ∧ finish ≤ runBandUpper A movie top band at hBand
  have hOrd (j : Fin 4) (hj : j ≠ normal) (_ : j ≠ movie) := hWide j hj
  cases forward
  · change B.lower movie ≠ A.lower movie at hAllowed
    have hFront : start + (pad₂ : ℤ) ≤ B.lower movie := by
      have hh := hLo
      rw [if_neg hAllowed] at hh
      change start + (pad₂ : ℤ) ≤ _
      have hs : start = band.lower := if_neg hAllowed
      rw [hs]
      have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂
      omega
    have hBack : finish = B.upper movie ∨ B.upper movie + (pad₂ : ℤ) ≤ finish := by
      by_cases ht : B.upper movie = A.upper movie
      · exact Or.inl ((show finish = A.upper movie from if_pos ht).trans ht.symm)
      · rw [if_neg ht] at hWindow
        exact Or.inr (by have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂; omega)
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPortBound, hProtected, hWall, hSpread,
      hPair, hApart, hSub, hPositive⟩ :=
      down basePadding margin bound clearance (hp₂.trans hPad) hClear A B
        (hGeom.weaken h₂ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_right _ _), ?_, hPair, hApart, hSub, hPositive⟩, ?_, hProtected, hWall, ?_⟩
    · intro p
      obtain ⟨hl, hu, ht, hw⟩ := hPort p
      exact ⟨hl, hu, by simpa only [Bool.false_eq_true, if_false, hWL] using ht,
        fun j hj => hA₂.trans (hw j hj)⟩
    · intro p j hj
      have he := boundExtra a₂ (le_max_right _ _)
      exact (hPortBound p j hj).trans he
    · intro p q j hn hm
      exact (hSpread p q j hn hm).trans (Int.ofNat_le.mpr hp₂)
  · change B.upper movie ≠ A.upper movie at hAllowed
    rw [if_neg hAllowed] at hWindow
    have hFront : start = B.lower movie ∨ start + (pad₁ : ℤ) ≤ B.lower movie :=
      hWindow.1.imp id (fun h => by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega)
    have hBack : B.upper movie + (pad₁ : ℤ) ≤ finish :=
      by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPortBound, hProtected, hWall, hSpread,
      hPair, hApart, hSub, hPositive⟩ :=
      up basePadding margin bound clearance (hp₁.trans hPad) hClear A B
        (hGeom.weaken h₁ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_left _ _), ?_, hPair, hApart, hSub, hPositive⟩, ?_, hProtected, hWall, ?_⟩
    · intro p
      obtain ⟨hl, hu, ht, hw⟩ := hPort p
      exact ⟨hl, hu, by simpa only [if_true, hWU] using ht, fun j hj => hA₁.trans (hw j hj)⟩
    · intro p j hj
      have he := boundExtra a₁ (le_max_left _ _)
      exact (hPortBound p j hj).trans he
    · intro p q j hn hm
      exact (hSpread p q j hn hm).trans (Int.ofNat_le.mpr hp₁)

theorem TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      ∃ R : OrientedScheduledRunPacket P A B movie normal M bottom top
          (bound + 2 * basePadding + (M : ℕ)) a K band forward,
        (∀ p j, j ≠ normal → (R.port p).upper j - (R.port p).lower j ≤ (extra : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (R.port p).upper j - (R.port q).lower j ≤ (padding : ℤ)) := by
  obtain ⟨D, hD, make⟩ := hP.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, extra, hMin, hFloor, hA, ha, make⟩ := make M hM hDM floor
  refine ⟨minimum, a, K, extra, hMin, hFloor, hA, ha, fun gapFloor => ?_⟩
  obtain ⟨padding, make⟩ := make gapFloor
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band
    hStart hEnd hLo hHi forward hAllowed
  obtain ⟨R, hSize, hPair, _, hSpread⟩ := make basePadding margin bound clearance hPad hClear
    A B hGeom hWide bottom top band hStart hEnd hLo hHi forward hAllowed
  exact ⟨R, hSize, hPair, hSpread⟩

theorem TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum padding a K : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (OrientedScheduledRunPacket P A B movie normal M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a K band forward) := by
  obtain ⟨D, hD, make⟩ := hP.exists_oriented_scheduledRunPacket_four_withFloor_and_bound movie normal hne
  refine ⟨D, hD, fun M hM hDM floor => ?_⟩
  obtain ⟨minimum, a, K, _, hMin, hFloor, hA, ha, make⟩ := make M hM hDM floor
  obtain ⟨padding, make⟩ := make floor
  refine ⟨minimum, padding, a, K, hMin, hFloor, hA, ha, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band hStart hEnd hLo hHi forward hAllowed
  obtain ⟨R, _⟩ := make basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band
    hStart hEnd hLo hHi forward hAllowed
  exact ⟨R⟩

end ContinuousRectangleTilings
