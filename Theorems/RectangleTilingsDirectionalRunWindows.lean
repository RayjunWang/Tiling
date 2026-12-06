import Theorems.RectangleTilingsDirectionalMovieSchedule
import Theorems.RectangleTilingsReflectedRunWrapper

/-! Exact movie windows for long runs and the cap that they touch. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings

def directionalRunWindowLower (ambient hole : HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) : ℤ :=
  if hole.lower movie = ambient.lower movie then ambient.lower movie else band.lower

def directionalRunWindowUpper (ambient hole : HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) : ℤ :=
  if hole.upper movie = ambient.upper movie then ambient.upper movie else band.upper

/-- A run can touch either cap. Extend its assigned band to that
literal outer face. A bounded movie width prevents touching both caps. -/
theorem directionalRunWindow_geometry (ambient hole : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (hne : normal ≠ movie) (M minimum bound G bottom top padding : ℕ) (band : EventInterval)
    (hPhysical : DirectionalHoleAdmissible ambient hole movie M minimum bound G (.baseRun normal hne))
    (hWide : (bound : ℤ) < ambient.upper movie - ambient.lower movie)
    (hBand : ambient.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ ambient.upper movie - (top : ℤ))
    (hLow : if hole.lower movie = ambient.lower movie then band.lower = ambient.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ hole.lower movie)
    (hUp : if hole.upper movie = ambient.upper movie then band.upper = ambient.upper movie - (top : ℤ)
      else hole.upper movie + (padding : ℤ) ≤ band.upper) :
    let start := directionalRunWindowLower ambient hole movie band
    let finish := directionalRunWindowUpper ambient hole movie band
    ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧
    start ≤ band.lower ∧ band.upper ≤ finish ∧ finish - start ≤ ((band.width + bottom + top : ℕ) : ℤ) ∧
    (if hole.upper movie = ambient.upper movie then
      start + (padding : ℤ) ≤ hole.lower movie ∧ finish = hole.upper movie
    else
      (start = hole.lower movie ∨ start + (padding : ℤ) ≤ hole.lower movie) ∧
      hole.upper movie + (padding : ℤ) ≤ finish) := by
  intro start finish
  have hBound := hPhysical.side_condition.2 movie (Ne.symm hne)
  have hW := band.width_cast
  have hL (h : hole.lower movie = ambient.lower movie) : start = ambient.lower movie :=
    if_pos h
  have hL' (h : hole.lower movie ≠ ambient.lower movie) : start = band.lower :=
    if_neg h
  have hU (h : hole.upper movie = ambient.upper movie) : finish = ambient.upper movie :=
    if_pos h
  have hU' (h : hole.upper movie ≠ ambient.upper movie) : finish = band.upper :=
    if_neg h
  have hLoSpan₀ (h : hole.lower movie = ambient.lower movie) :
      ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
        band.lower - start = (bottom : ℤ) := by
    rw [if_pos h] at hLow
    rw [hL h]
    omega
  have hLoSpan₁ (h : hole.lower movie ≠ ambient.lower movie) :
      ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
        band.lower - start = 0 := by
    rw [if_neg h] at hLow
    rw [hL' h]
    have hb := hBand.1
    omega
  have hUpSpan₀ (h : hole.upper movie = ambient.upper movie) :
      hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
        finish - band.upper = (top : ℤ) := by
    rw [if_pos h] at hUp
    rw [hU h]
    omega
  have hUpSpan₁ (h : hole.upper movie ≠ ambient.upper movie) :
      hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
        finish - band.upper = 0 := by
    rw [if_neg h] at hUp
    rw [hU' h]
    have hb := hBand.2
    omega
  have hStart : ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
      band.lower - start ≤ (bottom : ℤ) := by
    by_cases h : hole.lower movie = ambient.lower movie
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLoSpan₀ h
      exact ⟨h₁, h₂, h₃, h₄.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLoSpan₁ h
      exact ⟨h₁, h₂, h₃, h₄.trans_le (Int.natCast_nonneg _)⟩
  have hFinish : hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
      finish - band.upper ≤ (top : ℤ) := by
    by_cases h : hole.upper movie = ambient.upper movie
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hUpSpan₀ h
      exact ⟨h₁, h₂, h₃, h₄.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hUpSpan₁ h
      exact ⟨h₁, h₂, h₃, h₄.trans_le (Int.natCast_nonneg _)⟩
  refine ⟨hStart.1, hStart.2.1, hFinish.1, hFinish.2.1, hStart.2.2.1, hFinish.2.2.1, ?_, ?_⟩
  · have hl := hStart.2.2.2
    have hu := hFinish.2.2.2
    push_cast
    omega
  · by_cases h : hole.upper movie = ambient.upper movie
    · have hnot : hole.lower movie ≠ ambient.lower movie := by intro he; omega
      rw [if_neg hnot] at hLow
      rw [if_pos h, hL' hnot, hU h]
      exact ⟨hLow, h.symm⟩
    · rw [if_neg h, hU' h]
      rw [if_neg h] at hUp
      refine ⟨?_, hUp⟩
      by_cases he : hole.lower movie = ambient.lower movie
      · exact Or.inl ((hL he).trans he.symm)
      · rw [if_neg he] at hLow
        rw [hL' he]
        exact Or.inr hLow

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings

/-- A scheduled run is filled in its literal window, including the
original cap cells if it reaches either exterior face. The same
quantitative bounds work for both inward and forward emission. -/
theorem TwoAxisCondition.exists_scheduled_directionalRunWrapper_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      threshold ≤ (M : ℕ) → ∃ minimum padding a K : ℕ, 0 < minimum ∧ 0 < a ∧
      ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
      ∀ (ambient hole : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible ambient hole movie (M : ℕ) minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < ambient.upper j - ambient.lower j) →
      ∀ (bottom top : ℕ) (band : EventInterval),
      ambient.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ ambient.upper movie - (top : ℤ) →
      (if hole.lower movie = ambient.lower movie then band.lower = ambient.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ hole.lower movie) →
      (if hole.upper movie = ambient.upper movie then band.upper = ambient.upper movie - (top : ℤ)
        else hole.upper movie + (padding : ℤ) ≤ band.upper) →
      ∃ (wrapper : HalfOpenLatticeBox 4) (r : ℕ) (ports : Fin r → HalfOpenLatticeBox 4),
        let start := directionalRunWindowLower ambient hole movie band
        let finish := directionalRunWindowUpper ambient hole movie band
        let reserved := (Finset.univ : Finset (Fin r)).biUnion (fun p => (ports p).finsetCells)
        wrapper.IsNestedIn ambient ∧ hole.IsNestedIn wrapper ∧
        wrapper.lower movie = start ∧ wrapper.upper movie = finish ∧
        wrapper.lower normal = hole.lower normal ∧ wrapper.upper normal = hole.upper normal ∧
        (∀ j ≠ movie, (M : ℤ) ∣ wrapper.upper j - wrapper.lower j) ∧
        (∀ j ≠ movie, j ≠ normal → wrapper.upper j - wrapper.lower j ≤
          ((bound + 2 * basePadding + (M : ℕ) : ℕ) : ℤ)) ∧
        r ≤ K ∧
        (∀ p, (ports p).lower normal = hole.lower normal ∧ (ports p).upper normal = hole.upper normal ∧
          (if hole.upper movie = ambient.upper movie then (ports p).lower movie = start
            else (ports p).upper movie = finish) ∧ ∀ j ≠ normal, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
        Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
        Disjoint hole.finsetCells reserved ∧ hole.finsetCells ∪ reserved ⊆ wrapper.finsetCells ∧
        FiniteRegionTiling P (wrapper.finsetCells \ (hole.finsetCells ∪ reserved)) := by
  obtain ⟨D₁, hD₁, up⟩ := hP.exists_upper_directionalRunWrapper_four movie normal hne
  obtain ⟨D₂, _, down⟩ := hP.exists_lower_directionalRunWrapper_four movie normal hne
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hLarge => ?_⟩
  obtain ⟨g₁, pad₁, a₁, K₁, hg₁, ha₁, up⟩ := up M hM ((le_max_left _ _).trans hLarge)
  obtain ⟨g₂, pad₂, a₂, K₂, hg₂, ha₂, down⟩ := down M hM ((le_max_right _ _).trans hLarge)
  let minimum := max g₁ g₂
  let padding := max pad₁ pad₂
  let a := min a₁ a₂
  let K := max K₁ K₂
  have h₁ : g₁ ≤ minimum := le_max_left _ _
  have h₂ : g₂ ≤ minimum := le_max_right _ _
  have hp₁ : pad₁ ≤ padding := le_max_left _ _
  have hp₂ : pad₂ ≤ padding := le_max_right _ _
  have hA₁ : (a : ℤ) ≤ (a₁ : ℤ) := Int.ofNat_le.mpr (min_le_left _ _)
  have hA₂ : (a : ℤ) ≤ (a₂ : ℤ) := Int.ofNat_le.mpr (min_le_right _ _)
  refine ⟨minimum, padding, a, K, hg₁.trans_le h₁, lt_min (hg₁.trans_le ha₁) (hg₂.trans_le ha₂), ?_⟩
  intro basePadding margin bound clearance hPad hClear ambient hole hGeom hWide bottom top band hStart hEnd hLo hHi
  let start := directionalRunWindowLower ambient hole movie band
  let finish := directionalRunWindowUpper ambient hole movie band
  obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry ambient hole movie normal hne M minimum
    bound clearance bottom top padding band hGeom (hWide movie hne.symm) ⟨hStart, hEnd⟩ hLo hHi
  have hOrd (j : Fin 4) (hj : j ≠ normal) (_ : j ≠ movie) := hWide j hj
  by_cases hTouch : hole.upper movie = ambient.upper movie
  · rw [if_pos hTouch] at hWindow
    have hS : start + (pad₂ : ℤ) ≤ hole.lower movie :=
      (add_le_add_right (Int.ofNat_le.mpr hp₂) start).trans hWindow.1
    obtain ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR, hPort, hPair, hD, hIn, hTile⟩ :=
      down basePadding margin bound clearance (hp₂.trans hPad) hClear ambient hole
        (hGeom.weaken h₂ le_rfl le_rfl) hOrd start finish hL hS (Or.inl hWindow.2) hU
    refine ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR.trans (le_max_right _ _),
      ?_, hPair, hD, hIn, hTile⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, if_pos hTouch ▸ ht, fun j hj => hA₂.trans (hw j hj)⟩
  · rw [if_neg hTouch] at hWindow
    have hp : (pad₁ : ℤ) ≤ (padding : ℤ) := Int.ofNat_le.mpr hp₁
    have hS : start = hole.lower movie ∨ start + (pad₁ : ℤ) ≤ hole.lower movie :=
      hWindow.1.imp id (fun h => (add_le_add_right hp start).trans h)
    have hE : hole.upper movie + (pad₁ : ℤ) ≤ finish := (add_le_add_right hp (hole.upper movie)).trans hWindow.2
    obtain ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR, hPort, hPair, hD, hIn, hTile⟩ :=
      up basePadding margin bound clearance (hp₁.trans hPad) hClear ambient hole
        (hGeom.weaken h₁ le_rfl le_rfl) hOrd start finish hL hS hE hU
    refine ⟨W, r, ports, hA, hH, hWL, hWU, hNL, hNU, hPer, hSize, hR.trans (le_max_left _ _),
      ?_, hPair, hD, hIn, hTile⟩
    intro p
    obtain ⟨hl, hu, ht, hw⟩ := hPort p
    exact ⟨hl, hu, if_neg hTouch ▸ ht, fun j hj => hA₁.trans (hw j hj)⟩

end ContinuousRectangleTilings
