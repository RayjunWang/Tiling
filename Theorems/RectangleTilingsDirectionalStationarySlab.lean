import Theorems.RectangleTilingsStationaryMovieInterval

/-! Uniformly fill literal event-free slabs of an actual directional problem. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

def DirectionalHoleKind.isBaseRun {movie : Fin 4} : DirectionalHoleKind movie → Bool
  | .baseRun _ _ => true
  | _ => false

theorem DirectionalHoleAdmissible.projected_width_bound {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (hKind : kind.isBaseRun = false) (j : Fin 3) :
    (projectedLatticeBox B movie).upper j - (projectedLatticeBox B movie).lower j ≤ (B₀ : ℤ) := by
  cases kind with
  | bounded => exact h.side_condition (movie.succAbove j)
  | movieLong => exact h.side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
  | baseRun => cases hKind

theorem DirectionalHoleKind.base_gap_of_not_run {movie : Fin 4} (kind : DirectionalHoleKind movie)
    (hKind : kind.isBaseRun = false) (g₀ G : ℕ) (j : Fin 3) :
    kind.requiredGap g₀ G (movie.succAbove j) = G := by
  rw [DirectionalHoleKind.requiredGap.eq_def, if_neg (Fin.succAbove_ne _ _)]
  cases kind <;> first | rfl | cases hKind

/-- The literal half-open periodic gap is tileable when its active
inventory consists of stationary bounded footprints. Its start and
height are arbitrary, and its charge comes from the full physical box. -/
theorem TwoAxisCondition.exists_uniform_stationaryDirectionalSlab_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ g₀ : ℕ, 0 < g₀ ∧ ∀ countBound B₀ : ℕ,
      ∃ G L : ℕ, g₀ ≤ G ∧ 0 < L ∧
      ∀ {ι : Type} [DecidableEq ι] (ambient : HalfOpenLatticeBox 4)
        (I J : Finset ι) (B : ι → HalfOpenLatticeBox 4) (kind : ι → DirectionalHoleKind movie),
      I.card ≤ countBound → J ⊆ I →
      (∀ j ≠ movie, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
      (∀ p ∈ I, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ B₀ G (kind p)) →
      ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
      ∀ (lo : ℤ) (length : ℕ), 0 < length → (M : ℕ) ∣ length →
      ambient.lower movie ≤ lo → lo + (length : ℤ) ≤ ambient.upper movie →
      (∀ p ∈ J, (kind p).isBaseRun = false) →
      (∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
        (((B p).lower movie ≤ z ∧ z < (B p).upper movie) ↔ p ∈ J)) →
      FiniteRegionTiling P
        ((ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) ∩
          extrudedRegion movie lo length (projectedLatticeBox ambient movie).finsetCells) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_periodic_boundedPhysicalColumns_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨g₀, hg, fill⟩ := fill M hM hDM
  refine ⟨g₀, hg, fun countBound B₀ => ?_⟩
  obtain ⟨margin, gap, room, fill⟩ := fill countBound B₀
  let G := max g₀ (max margin gap)
  let L := max 1 room
  have hGm : margin ≤ G := (le_max_left margin gap).trans (le_max_right _ _)
  have hGg : gap ≤ G := (le_max_right margin gap).trans (le_max_right _ _)
  refine ⟨G, L, le_max_left _ _, (by dsimp only [L]; omega), ?_⟩
  intro ι inst ambient I J B kind hCount hJ hWide hAdmiss hSep hZero lo length hLength hPeriod
    hLo hHi hKind hFixed
  let A := projectedLatticeBox ambient movie
  let Q (p : ι) := projectedLatticeBox (B p) movie
  have hRoom (j : Fin 3) : (room : ℤ) ≤ A.upper j - A.lower j :=
    (Int.ofNat_le.mpr (le_max_right 1 room)).trans (hWide (movie.succAbove j) (Fin.succAbove_ne _ _))
  have hOrd : A.lower 0 ≤ A.upper 0 := sub_nonneg.mp ((Int.natCast_nonneg room).trans (hRoom 0))
  have hL : lo < lo + (length : ℤ) := lt_add_of_pos_right _ (by exact_mod_cast hLength)
  have hActive (p : ι) (hp : p ∈ J) : (B p).lower movie ≤ lo ∧ lo < (B p).upper movie :=
    (hFixed p (hJ hp) lo le_rfl hL).mpr hp
  have hGeom : Geometry g₀ B₀ margin (gap : ℤ) (A.lower 0) (depth A) (footprint A) J Q := by
    apply geometry_of_ambient A hOrd g₀ B₀ margin gap J Q
    · exact fun p hp j => (hAdmiss p (hJ hp)).nested (movie.succAbove j)
    · exact fun p hp j => (hAdmiss p (hJ hp)).minimum_width (movie.succAbove j)
    · exact fun p hp j => (hAdmiss p (hJ hp)).projected_width_bound (hKind p hp) j
    · intro p hp j
      have hh := ((hAdmiss p (hJ hp)).boundary_gaps (movie.succAbove j)).1
      rw [(kind p).base_gap_of_not_run (hKind p hp) g₀ G j] at hh
      exact hh.imp id (fun he => (Int.ofNat_le.mpr hGm).trans he)
    · intro p hp j
      have hh := ((hAdmiss p (hJ hp)).boundary_gaps (movie.succAbove j)).2
      rw [(kind p).base_gap_of_not_run (hKind p hp) g₀ G j] at hh
      exact hh.imp id (fun he => (Int.ofNat_le.mpr hGm).trans he)
    · intro p hp q hq hpq
      obtain ⟨j, hj⟩ := (hSep (hJ hp) (hJ hq) hpq).lower_gap (Int.ofNat_le.mpr hGg)
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · have hp' := hActive p hp
        have hq' := hActive q hq
        rcases hj with h | h <;> omega
      · exact ⟨j, hj⟩
  have hBase : tailPrismCells (A.lower 0) (depth A) (footprint A).finsetCells = A.finsetCells := by
    rw [tailPrismCells_box, prism_eq A hOrd]
  have hD₃ : room ≤ depth A := Int.ofNat_le.mp (by rw [depth_cast A hOrd]; exact hRoom 0)
  obtain ⟨hRegion, hSlice, _⟩ := stationaryMovieInterval_exact ambient I B movie lo length J hJ
    hLength ⟨hLo, hHi⟩ hFixed hZero
  let blocked := J.biUnion fun p => (Q p).finsetCells
  let whole := ambient.finsetCells \ I.biUnion (fun p => (B p).finsetCells)
  have hWitness : projectedRegionSlice movie lo whole =
      tailPrismCells (A.lower 0) (depth A) (footprint A).finsetCells \ blocked := by
    rw [hBase]
    exact hSlice
  have hTile := fill (footprint A) J Q (A.lower 0) (depth A) lo length
    (fun j => hRoom j.succ) hD₃ ((Finset.card_le_card hJ).trans hCount) hGeom hPeriod whole lo hZero hWitness
  rw [hBase] at hTile
  have hHoles : (J.biUnion fun p => (extrudedBox movie lo length (Q p)).finsetCells) =
      extrudedRegion movie lo length blocked := by
    rw [extrudedRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro p _
    exact (extrudedRegion_box _ _ _ _).symm
  rw [hHoles, ← extrudedRegion_sdiff_set] at hTile
  change FiniteRegionTiling P (whole ∩ extrudedRegion movie lo length A.finsetCells)
  rw [← hRegion]
  exact hTile

end ContinuousRectangleTilings
