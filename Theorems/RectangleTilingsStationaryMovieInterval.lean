import Theorems.RectangleTilingsFreePeriodicInterval
import Theorems.RectangleTilingsDirectionalCapSlices

/-! Literal stationary physical columns in the periodic intervals between events. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

/-- A positive movie interval avoiding every assigned event band has
no active base run. All remaining physical footprints are stationary. -/
theorem active_iff_of_clearMovieInterval {ι : Type*} {κ : Type*}
    (I : Finset ι) (isRun : ι → Bool) (A : ι → EventInterval)
    (clusters : Finset κ) (band : κ → EventInterval)
    (outerStart outerFinish start finish lo hi : ℤ) (padding : ℕ)
    (hInside : outerStart ≤ start ∧ start ≤ lo ∧ lo < hi ∧ hi ≤ finish ∧ finish ≤ outerFinish)
    (hClear : ∀ C ∈ clusters, (band C).upper ≤ lo ∨ hi ≤ (band C).lower)
    (hRuns : ∀ p ∈ I, isRun p = true → ∃ C ∈ clusters,
      (if (A p).lower = outerStart then (band C).lower = start else (band C).lower + (padding : ℤ) ≤ (A p).lower) ∧
      (if (A p).upper = outerFinish then (band C).upper = finish else (A p).upper + (padding : ℤ) ≤ (band C).upper))
    (hEnds : ∀ p ∈ I, isRun p = false →
      ((A p).lower ≠ outerStart → ∃ C ∈ clusters, (band C).lower ≤ (A p).lower ∧ (A p).lower ≤ (band C).upper) ∧
      ((A p).upper ≠ outerFinish → ∃ C ∈ clusters, (band C).lower ≤ (A p).upper ∧ (A p).upper ≤ (band C).upper))
    (p : ι) (hp : p ∈ I) (z : ℤ) (hz : lo ≤ z ∧ z < hi) :
    ((A p).lower ≤ z ∧ z < (A p).upper) ↔
      isRun p = false ∧ (A p).lower ≤ lo ∧ lo < (A p).upper := by
  have hPad : (0 : ℤ) ≤ padding := Int.natCast_nonneg _
  cases hR : isRun p
  · have hEndpoints := hEnds p hp hR
    have hLo : (A p).lower ≤ lo ∨ hi ≤ (A p).lower := by
      by_cases h : (A p).lower = outerStart
      · exact Or.inl (h.trans_le (hInside.1.trans hInside.2.1))
      · obtain ⟨C, hC, hLower, hUpper⟩ := hEndpoints.1 h
        exact (hClear C hC).imp (hUpper.trans ·) (·.trans hLower)
    have hHi : (A p).upper ≤ lo ∨ hi ≤ (A p).upper := by
      by_cases h : (A p).upper = outerFinish
      · exact Or.inr (hInside.2.2.2.1.trans (hInside.2.2.2.2.trans_eq h.symm))
      · obtain ⟨C, hC, hLower, hUpper⟩ := hEndpoints.2 h
        exact (hClear C hC).imp (hUpper.trans ·) (·.trans hLower)
    simp only [and_self_left, true_and]
    omega
  · obtain ⟨C, hC, hLo, hHi⟩ := hRuns p hp hR
    have hRemain : (A p).upper ≤ lo ∨ hi ≤ (A p).lower := by
      rcases hClear C hC with h | h
      · split_ifs at hHi with he
        · right
          have h₁ := hInside.2.2.1
          have h₂ := hInside.2.2.2.1
          omega
        · left
          omega
      · split_ifs at hLo with he
        · left
          have h₁ := hInside.2.1
          have h₂ := hInside.2.2.1
          omega
        · right
          omega
    have hNo : ¬ ((A p).lower ≤ z ∧ z < (A p).upper) := by omega
    simp [hNo]

def HalfOpenLatticeBox.movieInterval (B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (h : B.lower movie ≤ B.upper movie) : EventInterval :=
  ⟨B.lower movie, B.upper movie, h⟩

private theorem mem_box_of_slice {B : HalfOpenLatticeBox 4} (movie : Fin 4) (v : Site 4) :
    v ∈ B.finsetCells ↔
      (B.lower movie ≤ v movie ∧ v movie < B.upper movie) ∧
      Fin.removeNth movie v ∈ (projectedLatticeBox B movie).finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · exact fun h => ⟨h movie, fun j => h (movie.succAbove j)⟩
  · rintro ⟨h₀, h⟩ j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · exact h₀
    · exact h k

/-- Read the complete punctured subset in a stationary interval, and
derive its exact projected neutrality from the full physical region. -/
theorem stationaryMovieInterval_exact {P : Finset (Box 4)} {ι : Type*}
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (lo : ℤ) (length : ℕ) (J : Finset ι) (hJ : J ⊆ I)
    (hLen : 0 < length) (hSpan : ambient.lower movie ≤ lo ∧ lo + (length : ℤ) ≤ ambient.upper movie)
    (hFixed : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
      (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J))
    (hZero : finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0) :
    let base := (projectedLatticeBox ambient movie).finsetCells
    let physical := J.biUnion (fun p => (projectedLatticeBox (B p) movie).finsetCells)
    let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
    extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base ∧
      projectedRegionSlice movie lo whole = base \ physical ∧
      finiteRegionCharge (deleteAxisPalette P movie) (base \ physical) = 0 := by
  intro base physical whole
  have hRegion : extrudedRegion movie lo length (base \ physical) = whole ∩ extrudedRegion movie lo length base := by
    ext v
    simp only [whole, base, physical, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, mem_extrudedRegion,
      mem_box_of_slice movie]
    constructor
    · rintro ⟨hl, hu, hb, hn⟩
      refine ⟨⟨⟨⟨hSpan.1.trans hl, hu.trans_le hSpan.2⟩, hb⟩, ?_⟩, hl, hu, hb⟩
      · rintro ⟨p, hp, hT, hf⟩
        exact hn ⟨p, (hFixed p hp _ hl hu).mp hT, hf⟩
    · rintro ⟨⟨_, hn⟩, hl, hu, hb⟩
      refine ⟨hl, hu, hb, ?_⟩
      rintro ⟨p, hp, hf⟩
      exact hn ⟨p, hJ hp, (hFixed p (hJ hp) _ hl hu).mpr hp, hf⟩
  have hSlice : projectedRegionSlice movie lo whole = base \ physical := by
    ext v
    let u : Site 4 := Fin.insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hUeq : u movie = lo := Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℤ) movie lo v
    have hVeq : Fin.removeNth movie u = v := Fin.removeNth_insertNth (α := fun _ : Fin 4 => ℤ) movie lo v
    have hLength : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLen)
    rw [mem_projectedRegionSlice]
    change u ∈ whole ↔ v ∈ base \ physical
    have hBase (hv : u ∈ whole) : u ∈ extrudedRegion movie lo length base := by
      have hu : u ∈ ambient.finsetCells := Finset.mem_sdiff.mp hv |>.1
      rw [mem_extrudedRegion, hUeq, hVeq]
      exact ⟨le_rfl, hLength, hVeq ▸ ((mem_box_of_slice movie u).mp hu).2⟩
    have he : u ∈ extrudedRegion movie lo length (base \ physical) ↔ v ∈ base \ physical := by
      rw [mem_extrudedRegion, hUeq, hVeq]
      simp only [le_refl, hLength, true_and]
    rw [← he, hRegion, Finset.mem_inter]
    exact ⟨fun hu => ⟨hu, hBase hu⟩, And.left⟩
  exact ⟨hRegion, hSlice, hSlice ▸ finiteRegionCharge_projectedSlice_eq_zero P movie lo whole hZero⟩

end ContinuousRectangleTilings
