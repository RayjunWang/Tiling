import Theorems.RectangleTilingsPeriodicPhysicalColumns
import Theorems.RectangleTilingsDirectionalFillerInterface

/-! The directional theorem for persistent movie columns in a periodic slab. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open BoundedHoleSchedule

theorem extrudedBox_projected_eq_of_normal_endpoints (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (start : ℤ) (height : ℕ) (hLo : B.lower i = start) (hUp : B.upper i = start + (height : ℤ)) :
    extrudedBox i start height (projectedLatticeBox B i) = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · simpa using hLo.symm
  · simp [projectedLatticeBox, Fin.removeNth]
  · simpa using hUp.symm
  · simp [projectedLatticeBox, Fin.removeNth]

theorem TwoAxisCondition.exists_movieSpanningDirectionalFiller_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ g₀ : ℕ, 0 < g₀ ∧ ∀ K B₀ : ℕ,
      ∃ G L : ℕ, g₀ ≤ G ∧ 0 < L ∧
      ∀ (ambient : HalfOpenLatticeBox 4) (holes : Finset (Fin K)) (B : Fin K → HalfOpenLatticeBox 4),
      (∀ j, (L : ℤ) ≤ ambient.upper j - ambient.lower j) →
      ((M : ℕ) : ℤ) ∣ ambient.upper movie - ambient.lower movie →
      (∀ p ∈ holes, DirectionalHoleAdmissible ambient (B p) movie (M : ℕ) g₀ B₀ G .movieLong) →
      (∀ p ∈ holes, (B p).lower movie = ambient.lower movie ∧ (B p).upper movie = ambient.upper movie) →
      ((holes : Set (Fin K)).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
      finiteRegionCharge P (ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)) = 0 →
      FiniteRegionTiling P (ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_periodic_boundedPhysicalColumns_four movie
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨g₀, hg, fill⟩ := fill M hM hDM
  refine ⟨g₀, hg, fun K B₀ => ?_⟩
  obtain ⟨margin, separation, room, fill⟩ := fill K B₀
  let G := max g₀ (max margin separation)
  let L := max 1 room
  have hLm : room ≤ L := le_max_right _ _
  have hGm : margin ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hGs : separation ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨G, L, le_max_left _ _, (by omega), ?_⟩
  intro ambient holes B hSize hPeriod hGeom hSpans hSep hCharge
  let A := projectedLatticeBox ambient movie
  let Q (p : Fin K) := projectedLatticeBox (B p) movie
  let start := ambient.lower movie
  let height := (ambient.upper movie - start).toNat
  have hMovieWidth : (0 : ℤ) < ambient.upper movie - start := by
    have hw := hSize movie
    have hl : 1 ≤ L := le_max_left _ _
    change _ < ambient.upper movie - ambient.lower movie
    omega
  have hH : (height : ℤ) = ambient.upper movie - start := Int.toNat_of_nonneg hMovieWidth.le
  have hEnd : ambient.upper movie = start + (height : ℤ) := by omega
  have hHDiv : (M : ℕ) ∣ height := by
    have hh : ((M : ℕ) : ℤ) ∣ (height : ℤ) := hH.symm ▸ hPeriod
    exact_mod_cast hh
  have hSize3 (j : Fin 3) : (room : ℤ) ≤ A.upper j - A.lower j :=
    (Int.ofNat_le.mpr hLm).trans (hSize (movie.succAbove j))
  have hAmbient : extrudedBox movie start height A = ambient :=
    extrudedBox_projected_eq_of_normal_endpoints ambient movie start height rfl hEnd
  have hBox (p : Fin K) (hp : p ∈ holes) : extrudedBox movie start height (Q p) = B p :=
    extrudedBox_projected_eq_of_normal_endpoints (B p) movie start height (hSpans p hp).1
      ((hSpans p hp).2.trans hEnd)
  have hOrder : A.lower 0 ≤ A.upper 0 := sub_nonneg.mp ((Int.natCast_nonneg _).trans (hSize3 0))
  have hProjected : Geometry g₀ B₀ margin (separation : ℤ) (A.lower 0) (depth A) (footprint A) holes Q := by
    apply geometry_of_ambient A hOrder g₀ B₀ margin separation holes Q
    · exact fun p hp j => (hGeom p hp).nested (movie.succAbove j)
    · exact fun p hp j => (hGeom p hp).minimum_width (movie.succAbove j)
    · intro p hp j
      exact (hGeom p hp).side_condition (movie.succAbove j) (Fin.succAbove_ne _ _)
    · intro p hp j
      have hh := ((hGeom p hp).boundary_gaps (movie.succAbove j)).1
      rw [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _)] at hh
      exact hh.imp id (fun he => (Int.ofNat_le.mpr hGm).trans he)
    · intro p hp j
      have hh := ((hGeom p hp).boundary_gaps (movie.succAbove j)).2
      rw [DirectionalHoleKind.requiredGap, if_neg (Fin.succAbove_ne _ _)] at hh
      exact hh.imp id (fun he => (Int.ofNat_le.mpr hGm).trans he)
    · intro p hp q hq hpq
      obtain ⟨j, hj⟩ := (hSep hp hq hpq).lower_gap (Int.ofNat_le.mpr hGs)
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · obtain ⟨hPL, hPU⟩ := hSpans p hp
        obtain ⟨hQL, hQU⟩ := hSpans q hq
        rcases hj with hj | hj <;> omega
      · exact ⟨k, hj⟩
  have hBase : tailPrismCells (A.lower 0) (depth A) (footprint A).finsetCells = A.finsetCells := by
    rw [tailPrismCells_box, prism_eq A hOrder]
  have hHoles : holes.biUnion (fun p => (extrudedBox movie start height (Q p)).finsetCells) =
      holes.biUnion (fun p => (B p).finsetCells) := by
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [hBox p hp]
  let V := ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells)
  let F := A.finsetCells \ holes.biUnion (fun p => (Q p).finsetCells)
  have hRegion : V = extrudedRegion movie start height F := by
    change ambient.finsetCells \ holes.biUnion (fun p => (B p).finsetCells) =
      extrudedRegion movie start height (A.finsetCells \ holes.biUnion (fun p => (Q p).finsetCells))
    rw [extrudedRegion_sdiff_set, extrudedRegion_box, hAmbient, extrudedRegion_biUnion, ← hHoles]
    apply congrArg (fun U => ambient.finsetCells \ U)
    apply Finset.biUnion_congr rfl
    intro p _
    exact (extrudedRegion_box _ _ _ _).symm
  have hSlice : projectedRegionSlice movie start V = F := by
    rw [hRegion]
    ext u
    rw [mem_projectedRegionSlice_extrudedRegion]
    have hp : start < start + (height : ℤ) := by omega
    simp only [le_refl, hp, and_self, true_and]
  have hRoom : room ≤ depth A := Int.ofNat_le.mp (by rw [depth_cast A hOrder]; exact hSize3 0)
  have hCount : holes.card ≤ K := by simpa using Finset.card_le_univ holes
  have hTile := fill (footprint A) holes Q (A.lower 0) (depth A) start height
    (fun j => hSize3 j.succ) hRoom hCount hProjected hHDiv V start hCharge
    (by simpa only [hBase] using hSlice)
  rwa [hBase, extrudedRegion_box, hAmbient, hHoles] at hTile

end ContinuousRectangleTilings
