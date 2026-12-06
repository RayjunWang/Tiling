import Theorems.RectangleTilingsParkedClipLayout
import Theorems.RectangleTilingsDirectionalStationarySlab

/-! One simultaneous lane choice is reused by every chronological
batch. No previously parked lane is moved when a later batch is born. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleAdmissible.projected_thin {A B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g0 B0 G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible A B movie M g0 B0 G kind) :
    ∃ normal : Fin 3, ∀ j ≠ normal,
      (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B0 : ℤ) := by
  cases kind with
  | bounded => exact ⟨0, fun j _ => h.side_condition (movie.succAbove j)⟩
  | movieLong => exact ⟨0, fun j _ => h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)⟩
  | baseRun axis hNe =>
    obtain ⟨n, hn⟩ := Fin.exists_succAbove_eq hNe
    refine ⟨n, fun j hj => h.side_condition.2 (movie.succAbove j) ?_⟩
    intro he
    exact hj (Fin.succAbove_right_injective (he.trans hn.symm))

structure FixedRunParking {ι κ : Type} (M : ℕ+) (movie : Fin 4)
    (ambient : HalfOpenLatticeBox 3) (I : Finset ι) (source : ι → PeriodicMovieClip M movie)
    (J : Finset κ) (obstacle : κ → HalfOpenLatticeBox 3) (gap margin : ℕ) where
  shift : ι → Site 3
  shift_periodic : ∀ p ∈ I, ∀ j, (M : ℤ) ∣ shift p j
  normal_fixed : ∀ p ∈ I, shift p (source p).normal = 0
  nested : ∀ p ∈ I, ((source p).translateFootprint (shift p)).footprint.IsNestedIn ambient
  transverse_margin : ∀ p ∈ I, ∀ j ≠ (source p).normal,
    ambient.lower j + (margin : ℤ) ≤ ((source p).translateFootprint (shift p)).footprint.lower j ∧
      ((source p).translateFootprint (shift p)).footprint.upper j + (margin : ℤ) ≤ ambient.upper j
  clears_obstacles : ∀ p ∈ I, ∀ q ∈ J,
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy (obstacle q) (gap : ℤ)
  clears_sources : ∀ p ∈ I, ∀ q ∈ I,
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy (source q).footprint (gap : ℤ)
  separated : (I : Set ι).Pairwise fun p q =>
    ((source p).translateFootprint (shift p)).footprint.SeparatedBy
      ((source q).translateFootprint (shift q)).footprint (gap : ℤ)

theorem exists_uniform_fixedRunParking (M : ℕ+) (movie : Fin 4)
    (sourceCount obstacleCount sourceWidth obstacleWidth gap margin : ℕ) :
    ∃ L : ℕ, 0 < L ∧
      ∀ {ι κ : Type} (ambient : HalfOpenLatticeBox 3) (I : Finset ι)
        (source : ι → PeriodicMovieClip M movie) (J : Finset κ)
        (obstacle : κ → HalfOpenLatticeBox 3),
      I.card ≤ sourceCount → J.card ≤ obstacleCount →
      (∀ p ∈ I, (source p).footprint.IsNestedIn ambient) →
      (∀ p ∈ I, ∀ j ≠ (source p).normal,
        (source p).footprint.upper j - (source p).footprint.lower j ≤ (sourceWidth : ℤ)) →
      (∀ q ∈ J, ∃ n : Fin 3, ∀ j ≠ n,
        (obstacle q).upper j - (obstacle q).lower j ≤ (obstacleWidth : ℤ)) →
      (∀ j, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
      Nonempty (FixedRunParking M movie ambient I source J obstacle gap margin) := by
  let pitch := sourceWidth + (M : ℕ) + max obstacleWidth sourceWidth + 2 * gap
  let L := (obstacleCount + sourceCount + sourceCount + 1) * pitch + 2 * margin + 1
  refine ⟨L, by dsimp only [L]; omega, ?_⟩
  intro ι κ ambient I source J obstacle hI hJ hInside hWidth hSmall hAmbient
  have hRoom (j : Fin 3) :
      ((((J.card + I.card + I.card + 1) *
          (sourceWidth + (M : ℕ) + max obstacleWidth sourceWidth + 2 * gap) + 2 * margin : ℕ)) : ℤ) ≤
        ambient.upper j - ambient.lower j := by
    have hc : J.card + I.card + I.card + 1 ≤ obstacleCount + sourceCount + sourceCount + 1 := by omega
    have hh := Nat.add_le_add_right (Nat.mul_le_mul_right pitch hc) (2 * margin)
    have hBudget : (J.card + I.card + I.card + 1) * pitch + 2 * margin ≤ L := by dsimp only [L]; omega
    exact (Int.ofNat_le.mpr hBudget).trans (hAmbient j)
  obtain ⟨δ, hData, hPair⟩ := PeriodicMovieClip.exists_parkedClips_away_from_all_source_lanes
    ambient I source J obstacle obstacleWidth sourceWidth gap margin hInside hWidth hSmall hRoom
  refine ⟨⟨δ, (fun p hp => (hData p hp).1), (fun p hp => (hData p hp).2.1),
    (fun p hp => (hData p hp).2.2.1), (fun p hp => (hData p hp).2.2.2.2.2.1),
    (fun p hp => (hData p hp).2.2.2.2.2.2.1),
    (fun p hp => (hData p hp).2.2.2.2.2.2.2), hPair⟩⟩

namespace FixedRunParking

variable {ι κ : Type} {M : ℕ+} {movie : Fin 4} {ambient : HalfOpenLatticeBox 3}
    {I : Finset ι} {source : ι → PeriodicMovieClip M movie} {J : Finset κ}
    {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ}

def parked (R : FixedRunParking M movie ambient I source J obstacle gap margin) (p : ι) :
    PeriodicMovieClip M movie := (source p).translateFootprint (R.shift p)

def processedKeys (I : Finset ι) (birth : ι → ℕ) (n : ℕ) : Finset ι := I.filter fun p => birth p < n

def state (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (birth : ι → ℕ) (n : ℕ) (p : ι) : PeriodicMovieClip M movie :=
  if birth p < n then R.parked p else source p

theorem state_preserved (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (birth : ι → ℕ) {n m : ℕ} (hnm : n ≤ m) (p : ι) (hp : p ∈ processedKeys I birth n) :
    R.state birth m p = R.state birth n p := by
  have hb := (Finset.mem_filter.mp hp).2
  simp only [state, if_pos hb, if_pos (hb.trans_le hnm)]

theorem normalSupport (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (hp : p ∈ I) :
    (R.parked p).normalStart = (source p).normalStart ∧
      (R.parked p).normalLength = (source p).normalLength :=
  ⟨(source p).translateFootprint_normalStart _ (R.normal_fixed p hp),
    (source p).translateFootprint_normalLength _⟩

theorem parked_width (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (p : ι) (j : Fin 3) :
    (R.parked p).footprint.upper j - (R.parked p).footprint.lower j =
      (source p).footprint.upper j - (source p).footprint.lower j := by
  change R.shift p j + (source p).footprint.upper j - (R.shift p j + (source p).footprint.lower j) = _
  ring

theorem prefix_ready (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (birth : ι → ℕ) (n : ℕ) :
    (∀ p ∈ processedKeys I birth n, (R.parked p).footprint.IsNestedIn ambient) ∧
      (∀ p ∈ processedKeys I birth n, ∀ q ∈ J, (R.parked p).footprint.SeparatedBy (obstacle q) (gap : ℤ)) ∧
      (∀ p ∈ processedKeys I birth n, ∀ q ∈ I, (R.parked p).footprint.SeparatedBy (source q).footprint (gap : ℤ)) ∧
      ((processedKeys I birth n : Set ι).Pairwise fun p q =>
        (R.parked p).footprint.SeparatedBy (R.parked q).footprint (gap : ℤ)) := by
  refine ⟨fun p hp => R.nested p (Finset.mem_filter.mp hp).1,
    fun p hp => R.clears_obstacles p (Finset.mem_filter.mp hp).1,
    fun p hp => R.clears_sources p (Finset.mem_filter.mp hp).1, ?_⟩
  intro p hp q hq hpq
  exact R.separated (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq

theorem newBatch_disjoint_prefix (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (birth : ι → ℕ) (n : ℕ) :
    Disjoint ((I.filter fun p => birth p = n).biUnion fun p => (R.parked p).footprint.finsetCells)
      ((processedKeys I birth n).biUnion fun p => (R.parked p).footprint.finsetCells) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨hp, hpn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqn⟩ := Finset.mem_filter.mp hq
  have hpq : p ≠ q := by intro he; subst q; omega
  exact Finset.disjoint_left.mp ((R.separated hp hq hpq).disjoint_finsetCells (Int.natCast_nonneg gap)) hx hy

end FixedRunParking
end ContinuousRectangleTilings
