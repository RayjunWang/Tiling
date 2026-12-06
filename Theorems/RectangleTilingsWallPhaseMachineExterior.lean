import Theorems.RectangleTilingsWallPhaseStationaryFill
import Theorems.RectangleTilingsSharedMovieEndpointGrid
import Theorems.RectangleTilingsCollectorContinuingNeutral

/-! Positively extend a machine with its original parked run lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

/-- Construct the projected tiling of a machine birth/death exterior
around actual stationary bounded physical holes and actual parked
periodic lanes. The selected machine and every parked footprint are
held literally; all temporary wall-phase collars are restored. -/
theorem TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four_periodBound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ minimum ≤ (M : ℕ) ∧
    ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι κ : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (lanes : V → PeriodicMovieClip M movie)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outerMargin guard : ℕ)
      (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
      (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let parked := Finset.univ.biUnion fun q => (lanes q).footprint.finsetCells
    Fintype.card V ≤ laneCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outerMargin →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard →
    (∀ p, ∃ q ∈ J, obs q = (lanes p).footprint) →
    (∀ p ∈ I, ∃ q ∈ J, obs q = old p) →
    (∀ p, (lanes p).footprint.IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (lanes p).footprint.upper j - (lanes p).footprint.lower j) →
    (∀ p j, ((lanes p).footprint.lower j = B.lower j ∨ (minimum : ℤ) ≤ (lanes p).footprint.lower j - B.lower j) ∧
      ((lanes p).footprint.upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (lanes p).footprint.upper j)) →
    (∀ p j, j ≠ (lanes p).normal → (lanes p).footprint.upper j - (lanes p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p, ∃ helper : Fin 3, helper ≠ (lanes p).normal ∧
      ((lanes p).footprint.lower helper = B.lower helper ∨
        4 * (mesh : ℤ) ≤ (lanes p).footprint.lower helper - B.lower helper) ∧
      ((lanes p).footprint.upper helper = B.upper helper ∨
        4 * (mesh : ℤ) ≤ B.upper helper - (lanes p).footprint.upper helper)) →
    (Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint (2 * (grow : ℤ) + 1)) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (lanes q).footprint (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    (physical ∪ parked) ⊆ B.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (B.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) := by
  let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
  obtain ⟨D, hD, init⟩ := (hP.deleteAxisPalette movie).exists_positiveWallPhaseStationaryFill_three_periodBound
  refine ⟨D, hD, fun M hM hMD => ?_⟩
  have hSides (R : Box 3) (hR : R ∈ Q) (j : Fin 3) : (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  obtain ⟨minimum, hMinimum, hMinimumPeriod, init⟩ := init M hSides hMD
  refine ⟨minimum, hMinimum, hMinimumPeriod, fun laneCount oldCount oldBound => ?_⟩
  obtain ⟨fat, clearance, hFat, hClear, fill⟩ := init (laneCount + 1) oldCount oldBound
  refine ⟨fat, clearance, hFat, hClear, ?_⟩
  intro V ι κ _ B lanes I old J obs events side width depth margin outerMargin guard G
    phase mesh reach bound grow physical parked hCount hOldCount hMesh hMP hReach hF hCapacity hWalls
    hWide hRoom hMinW hMinD hMargin hBoundW hBoundD hGuardPair hGuardOld hObsLane hObsOld hLaneNest
    hLaneSize hLaneWall hLaneShort hLaneHelp hPair hOldNest hOldSize hOldWall hOldPair hOldLane hZero
  let room := G.machine
  let raw : V ⊕ Unit → HalfOpenLatticeBox 3 := Sum.elim (fun p => (lanes p).footprint) (fun _ => room)
  have hMSize (j : Fin 3) : (minimum : ℤ) ≤ room.upper j - room.lower j ∧
      room.upper j - room.lower j ≤ (bound : ℤ) := by
    by_cases hj : j = 2
    · subst j
      rw [G.depthSize]
      exact ⟨Int.ofNat_le.mpr hMinD, Int.ofNat_le.mpr hBoundD⟩
    · have hu := G.lateralSize j hj
      change room.upper j = room.lower j + _ at hu
      rw [hu, add_sub_cancel_left, ← Nat.cast_mul]
      exact ⟨Int.ofNat_le.mpr (hMinW.trans (Nat.le_mul_of_pos_left width (Nat.succ_pos _))),
        Int.ofNat_le.mpr hBoundW⟩
  have hWallGap : (minimum : ℤ) ≤ (outerMargin : ℤ) :=
    Int.ofNat_le.mpr (((le_max_left _ _).trans hMesh).trans (by omega))
  have hActualWall (j : Fin 3) : (outerMargin : ℤ) ≤ room.lower j - B.lower j ∧
      (outerMargin : ℤ) ≤ B.upper j - room.upper j := by
    have h := G.wall j
    change _ ≤ room.lower j ∧ room.upper j + _ ≤ _ at h
    omega
  have hMR (p : V) : room.SeparatedBy (lanes p).footprint (guard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hObsLane p
    simpa only [room, he] using G.originalAvoid q hq
  have hMO (p : ι) (hp : p ∈ I) : room.SeparatedBy (old p) (guard : ℤ) := by
    obtain ⟨q, hq, he⟩ := hObsOld p hp
    simpa only [room, he] using G.originalAvoid q hq
  have hRawNest (p : V ⊕ Unit) : (raw p).IsNestedIn B := by
    cases p with
    | inl p => exact hLaneNest p
    | inr p => exact G.nested
  have hRawSize (p : V ⊕ Unit) (j : Fin 3) : (minimum : ℤ) ≤ (raw p).upper j - (raw p).lower j := by
    cases p with
    | inl p => exact hLaneSize p j
    | inr p => exact (hMSize j).1
  have hRawWall (p : V ⊕ Unit) (j : Fin 3) :
      ((raw p).lower j = B.lower j ∨ (minimum : ℤ) ≤ (raw p).lower j - B.lower j) ∧
      ((raw p).upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (raw p).upper j) := by
    cases p with
    | inl p => exact hLaneWall p j
    | inr p => exact ⟨Or.inr (hWallGap.trans (hActualWall j).1), Or.inr (hWallGap.trans (hActualWall j).2)⟩
  have hRawAxes (p : V ⊕ Unit) : ∃ own helper : Fin 3, helper ≠ own ∧
      (∀ j ≠ own, (raw p).upper j - (raw p).lower j ≤ (bound : ℤ)) ∧
      ((raw p).lower helper = B.lower helper ∨ 4 * (mesh : ℤ) ≤ (raw p).lower helper - B.lower helper) ∧
      ((raw p).upper helper = B.upper helper ∨ 4 * (mesh : ℤ) ≤ B.upper helper - (raw p).upper helper) := by
    cases p with
    | inl p =>
      obtain ⟨helper, hn, hlo, hhi⟩ := hLaneHelp p
      exact ⟨(lanes p).normal, helper, hn, hLaneShort p, hlo, hhi⟩
    | inr p =>
      have hM : 4 * (mesh : ℤ) ≤ outerMargin := by exact_mod_cast hMargin
      exact ⟨0, 1, by decide, fun j _ => (hMSize j).2,
        Or.inr (hM.trans (hActualWall 1).1), Or.inr (hM.trans (hActualWall 1).2)⟩
  have hRawPair : Pairwise fun p q => (raw p).SeparatedBy (raw q) (2 * (grow : ℤ) + 1) := by
    have hg : 2 * (grow : ℤ) + 1 ≤ guard := by exact_mod_cast hGuardPair
    rintro (p | p) (q | q) hn
    · exact hPair (fun h => hn (congrArg Sum.inl h))
    · obtain ⟨j, hj⟩ := (hMR p).lower_gap hg
      exact ⟨j, hj.symm⟩
    · exact (hMR q).lower_gap hg
    · exact (hn (congrArg Sum.inr (Subsingleton.elim _ _))).elim
  have hRawCharge (p : V ⊕ Unit) : finiteRegionCharge Q (raw p).finsetCells = 0 := by
    cases p with
    | inl p => exact (lanes p).footprint_charge_zero hP hM
    | inr p =>
      exact (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three M hSides room
        (fun j => (G.nested j).2.1) 0 (G.machinePeriodic 0)
  have hOldRaw (p : ι) (hp : p ∈ I) (q : V ⊕ Unit) :
      (old p).SeparatedBy (raw q) (4 * (mesh : ℤ) + (grow : ℤ) + 1) := by
    cases q with
    | inl q => exact hOldLane p hp q
    | inr q =>
      have hg : 4 * (mesh : ℤ) + (grow : ℤ) + 1 ≤ guard := by exact_mod_cast hGuardOld
      obtain ⟨j, hj⟩ := (hMO p hp).lower_gap hg
      exact ⟨j, hj.symm⟩
  have hRawCount : Fintype.card (V ⊕ Unit) ≤ laneCount + 1 := by simpa using hCount
  have hRead : (Finset.univ.biUnion fun p => (raw p).finsetCells) = parked ∪ room.finsetCells := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, parked]
    constructor
    · rintro ⟨p | p, hp⟩
      · exact Or.inl ⟨p, hp⟩
      · exact Or.inr hp
    · rintro (⟨p, hp⟩ | hp)
      · exact ⟨.inl p, hp⟩
      · exact ⟨.inr (), hp⟩
  have hDone := fill B raw I old phase mesh reach bound hRawCount hOldCount hMesh hMP hReach
    hF hCapacity hWalls hWide hRawNest hRawSize hRawWall hRawAxes hRoom hRawPair hRawCharge hOldNest
    hOldSize hOldWall hOldPair hOldRaw hZero
  constructor
  · intro u hu
    apply Finset.mem_sdiff.mpr
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      exact ⟨(hOldNest p hp).finsetCells_subset hu,
        fun hv => Finset.disjoint_left.mp ((hMO p hp).disjoint_finsetCells (Int.natCast_nonneg _)) hv hu⟩
    · obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
      exact ⟨(hLaneNest p).finsetCells_subset hu,
        fun hv => Finset.disjoint_left.mp ((hMR p).disjoint_finsetCells (Int.natCast_nonneg _)) hv hu⟩
  · rw [hRead, ← Finset.union_assoc] at hDone
    exact hDone

theorem TwoAxisCondition.exists_uniform_wallPhaseMachineExterior_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ laneCount oldCount oldBound : ℕ,
    ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
    ∀ {V ι κ : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (lanes : V → PeriodicMovieClip M movie)
      (I : Finset ι) (old : ι → HalfOpenLatticeBox 3) (J : Finset κ) (obs : κ → HalfOpenLatticeBox 3)
      (events side width depth margin outerMargin guard : ℕ)
      (G : SharedMovieEndpointGrid M events B J obs side width depth margin outerMargin guard)
      (_phase : Site 3) (mesh reach bound : ℕ),
    let grow := max (4 * mesh) (reach + 2 * mesh)
    let physical := I.biUnion fun p => (old p).finsetCells
    let parked := Finset.univ.biUnion fun q => (lanes q).footprint.finsetCells
    Fintype.card V ≤ laneCount → I.card ≤ oldCount →
    max minimum (max fat clearance) ≤ mesh → (M : ℕ) ∣ mesh → bound + minimum ≤ reach →
    fat ≤ reach → 2 * fat + (M : ℕ) ≤ mesh →
    (∀ j, 2 * (reach : ℤ) + 4 * (mesh : ℤ) + (fat : ℤ) ≤ B.upper j - B.lower j) →
    (∀ j, (oldBound : ℤ) + 8 * (mesh : ℤ) < B.upper j - B.lower j) →
    (∀ j, (bound : ℤ) + 2 * (grow : ℤ) < B.upper j - B.lower j) →
    minimum ≤ width → minimum ≤ depth → 4 * mesh ≤ outerMargin →
    ((M : ℕ) + 1) * width ≤ bound → depth ≤ bound →
    2 * grow + 1 ≤ guard → 4 * mesh + grow + 1 ≤ guard →
    (∀ p, ∃ q ∈ J, obs q = (lanes p).footprint) →
    (∀ p ∈ I, ∃ q ∈ J, obs q = old p) →
    (∀ p, (lanes p).footprint.IsNestedIn B) →
    (∀ p j, (minimum : ℤ) ≤ (lanes p).footprint.upper j - (lanes p).footprint.lower j) →
    (∀ p j, ((lanes p).footprint.lower j = B.lower j ∨ (minimum : ℤ) ≤ (lanes p).footprint.lower j - B.lower j) ∧
      ((lanes p).footprint.upper j = B.upper j ∨ (minimum : ℤ) ≤ B.upper j - (lanes p).footprint.upper j)) →
    (∀ p j, j ≠ (lanes p).normal → (lanes p).footprint.upper j - (lanes p).footprint.lower j ≤ (bound : ℤ)) →
    (∀ p, ∃ helper : Fin 3, helper ≠ (lanes p).normal ∧
      ((lanes p).footprint.lower helper = B.lower helper ∨
        4 * (mesh : ℤ) ≤ (lanes p).footprint.lower helper - B.lower helper) ∧
      ((lanes p).footprint.upper helper = B.upper helper ∨
        4 * (mesh : ℤ) ≤ B.upper helper - (lanes p).footprint.upper helper)) →
    (Pairwise fun p q => (lanes p).footprint.SeparatedBy (lanes q).footprint (2 * (grow : ℤ) + 1)) →
    (∀ p ∈ I, (old p).IsNestedIn B) →
    (∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
      (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
    (∀ p ∈ I, ∀ j, ((old p).lower j = B.lower j ∨ (clearance : ℤ) ≤ (old p).lower j - B.lower j) ∧
      ((old p).upper j = B.upper j ∨ (clearance : ℤ) ≤ B.upper j - (old p).upper j)) →
    ((I : Set ι).Pairwise fun p q => (old p).SeparatedBy (old q) (8 * (mesh : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q, (old p).SeparatedBy (lanes q).footprint (4 * (mesh : ℤ) + (grow : ℤ) + 1)) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (B.finsetCells \ physical) = 0 →
    (physical ∪ parked) ⊆ B.finsetCells \ G.machine.finsetCells ∧
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie)
      (B.finsetCells \ ((physical ∪ parked) ∪ G.machine.finsetCells)) :=
  (hP.exists_uniform_wallPhaseMachineExterior_four_periodBound movie).imp fun _ h =>
    And.intro h.1 (fun M hM hDM =>
      (h.2 M hM hDM).imp fun _ hm => And.intro hm.1 hm.2.2)

end ContinuousRectangleTilings
