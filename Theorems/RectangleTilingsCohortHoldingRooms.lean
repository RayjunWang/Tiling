import Theorems.RectangleTilingsStoredArrayRoomRestore
import Theorems.RectangleTilingsPhysicalCohortConverter

/-! The exact arrays born in one cohort can be held in its actual regular room. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {input : Finset (Site 3)}
  {O : HalfOpenLatticeBox 3} {scale gap front bound : ℕ}

private def holdKey (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) (t : Fin A.count) :
    ArrayCarrier P := ((A.array t).tile, (A.array t).anchor)

/-- Record the literal array keys and their own original birth heights. -/
def holdingBoundary (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    ArrayBoundary P movie scale where
  carriers := Finset.univ.image A.holdKey
  height := fun _ => front
  disjoint := by
    intro p hp q hq hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
    exact (A.separated j k (fun h => hn (congrArg A.holdKey h))).disjoint_finsetCells (Int.natCast_nonneg gap)

theorem holdingBoundary_atom (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound)
    (t : Fin A.count) :
    A.holdingBoundary.atom (A.holdKey t) = A.array t := by
  cases h : A.array t with
  | mk tile anchor height =>
    have hEq := A.height t
    rw [h] at hEq
    change height = front at hEq
    simp [ArrayBoundary.atom, holdingBoundary, holdKey, h, hEq]

theorem holdingBoundary_footprintSupport (A : PhysicalCohortArrayPattern P M movie input O scale gap front bound) :
    A.holdingBoundary.footprintSupport = A.region := by
  classical
  ext x
  simp only [ArrayBoundary.footprintSupport, holdingBoundary, region, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨j, rfl⟩, hj⟩
    exact ⟨j, by simpa only [A.holdingBoundary_atom] using hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨A.holdKey j, ⟨j, rfl⟩, by simpa only [A.holdingBoundary_atom] using hj⟩

/-- Choose the internal holding gap before the regular room width.
Any actual pattern with this clearance has its positive stored-room
complement, even if the outside atlas simply remembers the whole room. -/
theorem _root_.ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCohortHoldingRoom_three
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap room : ℕ,
        ∀ {input : Finset (Site 3)} {O : HalfOpenLatticeBox 3} {front : ℕ}
          (actualGap : ℕ) (A : PhysicalCohortArrayPattern P M movie input O scale actualGap front bound),
        gap ≤ actualGap → (∀ j, (room : ℤ) ≤ O.upper j - O.lower j) →
        (∀ j, (M : ℤ) ∣ O.upper j - O.lower j) →
        FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) (O.finsetCells \ A.region) := by
  obtain ⟨D, hD, fill⟩ := hP.exists_positiveStoredArrayRoom_three movie
  refine ⟨D, hD, fun hM hf hDM => ?_⟩
  obtain ⟨minimum, hMin, fill⟩ := fill hM hf hDM
  refine ⟨minimum, hMin, fun scale hScale bound => ?_⟩
  obtain ⟨gap, room, fill⟩ := fill scale hScale bound
  refine ⟨gap, room, ?_⟩
  intro input O front actualGap A hGap hRoom hPeriod
  rw [← A.holdingBoundary_footprintSupport]
  apply fill O A.holdingBoundary hRoom hPeriod
  · exact Finset.card_image_le.trans (by simpa using A.count_le)
  · intro p hp j
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    rw [A.holdingBoundary_atom]
    have h := A.clearance i j
    have hg := Int.ofNat_le.mpr hGap
    exact ⟨by omega, by omega⟩
  · intro p hp q hq hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    rw [A.holdingBoundary_atom, A.holdingBoundary_atom]
    exact (A.separated i j (fun h => hn (congrArg A.holdKey h))).lower_gap (Int.ofNat_le.mpr hGap)

end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern
