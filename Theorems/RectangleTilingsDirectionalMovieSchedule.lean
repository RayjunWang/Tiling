import Theorems.RectangleTilingsDirectionalStationarySlab
import Theorems.RectangleTilingsDirectionalBandFootprints

/-! Instantiate the periodic event schedule directly on admissible directional holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

theorem eventClusterWorkBound_mono (initial padding M : ℕ) {work : ℕ → ℕ} (hWork : Monotone work) :
    Monotone (eventClusterWorkBound initial padding M work) := by
  intro n n' hn
  have h := eventClusterHullBound_mono initial padding M work hn
  have hw := hWork h
  unfold eventClusterWorkBound
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h hw) _) _

/-- All endpoints are the literal endpoints of the physical holes.
The physical minimum provides the cap buffers before the hole count
and bounded widths determine a band budget. -/
theorem exists_directionalMovieSchedule_with_clearance {ι : Type*} [DecidableEq ι]
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (g₀ bound clearance bottom top padding collar count : ℕ) (work : ℕ → ℕ)
    (hCollar : (M : ℕ) ∣ collar)
    (hWork : Monotone work) (hCount : I.card ≤ count)
    (hMin : max bottom top + padding ≤ g₀)
    (hSize : ((bottom + top + 2 * padding : ℕ) : ℤ) ≤ ambient.upper movie - ambient.lower movie)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ bound clearance (kind p))
    (hPhase : (M : ℤ) ∣ (ambient.upper movie - ambient.lower movie) - ((bottom + top : ℕ) : ℤ)) :
    let start := ambient.lower movie + (bottom : ℤ)
    let finish := ambient.upper movie - (top : ℤ)
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ 3 * count ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper + 2 * (collar : ℤ) < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound (padding + collar) (M : ℕ) work (3 * count) ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (B p).lower movie = ambient.lower movie then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = ambient.upper movie then (band C).upper = finish
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, (kind p).isBaseRun = false →
        (((B p).lower movie ≠ ambient.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧ (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
        (((B p).upper movie ≠ ambient.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧ (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) := by
  intro start finish
  let A (p : ι) := if hp : p ∈ I then (B p).movieInterval movie ((hGeom p hp).nested movie).2.1
    else EventInterval.point (ambient.lower movie)
  have hLo (p : ι) (hp : p ∈ I) : (A p).lower = (B p).lower movie := by
    simp only [A, dif_pos hp, HalfOpenLatticeBox.movieInterval]
  have hHi (p : ι) (hp : p ∈ I) : (A p).upper = (B p).upper movie := by
    simp only [A, dif_pos hp, HalfOpenLatticeBox.movieInterval]
  have hb : (bottom : ℤ) + (padding : ℤ) ≤ (g₀ : ℤ) := by
    have h : bottom + padding ≤ g₀ := (Nat.add_le_add_right (le_max_left _ _) _).trans hMin
    exact_mod_cast h
  have ht : (top : ℤ) + (padding : ℤ) ≤ (g₀ : ℤ) := by
    have h : top + padding ≤ g₀ := (Nat.add_le_add_right (le_max_right _ _) _).trans hMin
    exact_mod_cast h
  have hInside : ambient.lower movie ≤ start ∧
      start + 2 * (padding : ℤ) ≤ finish ∧ finish ≤ ambient.upper movie := by
    dsimp only [start, finish]
    push_cast at hSize
    omega
  have hPhase' : finish ≡ start [ZMOD (M : ℤ)] := by
    have h : (M : ℤ) ∣ finish - start := by
      dsimp only [finish, start]
      push_cast at hPhase
      convert hPhase using 1
      ring
    exact (Int.modEq_iff_dvd.mpr h).symm
  have hPhysical (p : ι) (hp : p ∈ I) :
      ambient.lower movie ≤ (A p).lower ∧ (A p).upper ≤ ambient.upper movie := by
    rw [hLo p hp, hHi p hp]
    exact ⟨((hGeom p hp).nested movie).1, ((hGeom p hp).nested movie).2.2⟩
  have hEndGap (p : ι) (hp : p ∈ I) :
      ((B p).lower movie = ambient.lower movie ∨ (g₀ : ℤ) ≤ (B p).lower movie - ambient.lower movie) ∧
      ((B p).upper movie = ambient.upper movie ∨ (g₀ : ℤ) ≤ ambient.upper movie - (B p).upper movie) := by
    have h := (hGeom p hp).boundary_gaps movie
    simpa only [DirectionalHoleKind.requiredGap.eq_def, if_pos rfl, if_true] using h
  have hGap (p : ι) (hp : p ∈ I) :
      ((A p).lower = ambient.lower movie ∨ start + (padding : ℤ) ≤ (A p).lower) ∧
      ((A p).upper = ambient.upper movie ∨ (A p).upper + (padding : ℤ) ≤ finish) := by
    rw [hLo p hp, hHi p hp]
    have h := hEndGap p hp
    dsimp only [start, finish]
    exact ⟨h.1.imp id (fun h => by omega), h.2.imp id (fun h => by omega)⟩
  have hReach (p : ι) (hp : p ∈ I) :
      start + (padding : ℤ) ≤ (A p).upper ∧ (A p).lower + (padding : ℤ) ≤ finish := by
    rw [hLo p hp, hHi p hp]
    have hF := hEndGap p hp
    have hW := (hGeom p hp).minimum_width movie
    dsimp only [start, finish]
    rcases hF.1 with h | h <;> rcases hF.2 with hh | hh <;> omega
  have hRun (p : ι) (hp : p ∈ I) (hr : (kind p).isBaseRun = true) : (A p).width ≤ bound := by
    apply Int.ofNat_le.mp
    rw [(A p).width_cast, hLo p hp, hHi p hp]
    have h := (hGeom p hp).side_condition
    cases hk : kind p with
    | bounded => simp [hk, DirectionalHoleKind.isBaseRun] at hr
    | movieLong => simp [hk, DirectionalHoleKind.isBaseRun] at hr
    | baseRun axis hne =>
      rw [hk] at h
      exact h.2 movie (Ne.symm hne)
  obtain ⟨events, clusters, ordered, band, hPart, hEvents, hCl, hDistinct, hList, hOrder, hBands, hRuns, hEnds⟩ :=
    exists_physicalMovieEventSchedule_with_clearance I (fun p => (kind p).isBaseRun) A (ambient.lower movie)
      (ambient.upper movie) start finish M bound padding collar M.pos hCollar work hWork hPhase' hInside
      hPhysical hGap hReach hRun
  have hE : events.card ≤ 3 * count := hEvents.trans (Nat.mul_le_mul_left _ hCount)
  refine ⟨events, clusters, ordered, band, hPart, hCl.trans hE, hDistinct, hList, hOrder, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hBands C hc
    exact ⟨h₁, h₂, h₃, h₄, h₅.trans (eventClusterWorkBound_mono bound (padding + collar) M hWork hE), h₆⟩
  · intro p hp h
    simpa only [hLo p hp, hHi p hp] using hRuns p hp h
  · intro p hp h
    simpa only [hLo p hp, hHi p hp] using hEnds p hp h

theorem exists_directionalMovieSchedule {ι : Type*} [DecidableEq ι]
    (ambient : HalfOpenLatticeBox 4) (I : Finset ι) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (g₀ bound clearance bottom top padding count : ℕ) (work : ℕ → ℕ)
    (hWork : Monotone work) (hCount : I.card ≤ count)
    (hMin : max bottom top + padding ≤ g₀)
    (hSize : ((bottom + top + 2 * padding : ℕ) : ℤ) ≤ ambient.upper movie - ambient.lower movie)
    (hGeom : ∀ p ∈ I, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ bound clearance (kind p))
    (hPhase : (M : ℤ) ∣ (ambient.upper movie - ambient.lower movie) - ((bottom + top : ℕ) : ℤ)) :
    let start := ambient.lower movie + (bottom : ℤ)
    let finish := ambient.upper movie - (top : ℤ)
    ∃ (events : Finset (PhysicalMovieEvent ι)) (clusters : Finset (Finset (PhysicalMovieEvent ι)))
      (ordered : List (Finset (PhysicalMovieEvent ι))) (band : Finset (PhysicalMovieEvent ι) → EventInterval),
      IsEventPartition events clusters ∧ clusters.card ≤ 3 * count ∧
      ordered.Nodup ∧ ordered.toFinset = clusters ∧
      ordered.Pairwise (fun C D => (band C).upper < (band D).lower) ∧
      (∀ C ∈ clusters, start ≤ (band C).lower ∧ (band C).upper ≤ finish ∧
        (band C).lower ≡ start [ZMOD (M : ℤ)] ∧ (band C).upper ≡ start [ZMOD (M : ℤ)] ∧
        (band C).width ≤ eventClusterWorkBound bound padding (M : ℕ) work (3 * count) ∧
        2 * padding ≤ (band C).width) ∧
      (∀ p ∈ I, (kind p).isBaseRun = true → ∃ C ∈ clusters, Sum.inr p ∈ C ∧
        (if (B p).lower movie = ambient.lower movie then (band C).lower = start
          else (band C).lower + (padding : ℤ) ≤ (B p).lower movie) ∧
        (if (B p).upper movie = ambient.upper movie then (band C).upper = finish
          else (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) ∧
      (∀ p ∈ I, (kind p).isBaseRun = false →
        (((B p).lower movie ≠ ambient.lower movie) → ∃ C ∈ clusters, Sum.inl (p, false) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).lower movie ∧ (B p).lower movie + (padding : ℤ) ≤ (band C).upper) ∧
        (((B p).upper movie ≠ ambient.upper movie) → ∃ C ∈ clusters, Sum.inl (p, true) ∈ C ∧
          (band C).lower + (padding : ℤ) ≤ (B p).upper movie ∧ (B p).upper movie + (padding : ℤ) ≤ (band C).upper)) := by
  intro start finish
  obtain ⟨events, clusters, ordered, band, hPart, hCount, hNodup, hList, hOrder, hBand, hRuns, hEnds⟩ :=
    exists_directionalMovieSchedule_with_clearance ambient I B movie M kind g₀ bound clearance bottom top
      padding 0 count work (dvd_zero _) hWork hCount hMin hSize hGeom hPhase
  refine ⟨events, clusters, ordered, band, hPart, hCount, hNodup, hList, ?_, ?_, hRuns, hEnds⟩
  · apply hOrder.imp
    intro C D h
    simpa using h
  · simpa only [Nat.add_zero] using hBand

end ContinuousRectangleTilings
